#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <lean/lean.h>
#include <limits.h>
#include <netinet/in.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>
#ifdef __linux__
#include <linux/net_tstamp.h>
#endif

typedef struct { uint8_t *data; size_t len, cap; } buf_t;

#define LEANSWE_STDIO_FLAG_CLOSE_IN 1u
#define LEANSWE_STDIO_FLAG_CLOSE_OUT 2u
#define LEANSWE_STDIO_FLAG_CLOSE_ERR 4u
#define LEANSWE_STDIO_FLAG_BREAK_OUT 8u
#define LEANSWE_STDIO_FLAG_BREAK_ERR 16u
#define LEANSWE_STDIO_FLAG_WRONG_IN 32u
#define LEANSWE_STDIO_FLAG_WRONG_OUT 64u
#define LEANSWE_STDIO_FLAG_WRONG_ERR 128u
#define LEANSWE_STDIO_FLAG_NONBLOCK 256u
#define LEANSWE_STDIO_FLAG_SIGALRM 512u
#define LEANSWE_STDIO_FLAG_BLOCK_SIGPIPE 1024u
#define LEANSWE_STDIO_FLAG_PENDING_SIGPIPE 2048u
#define LEANSWE_STDIO_FLAG_DIR_IN 4096u

static lean_obj_res mk_err(int e) {
  return lean_io_result_mk_error(lean_decode_io_error(e ? e : EIO, NULL));
}
static void close_fd(int *fd) { if (*fd >= 0) { close(*fd); *fd = -1; } }
static int bad_str(b_lean_obj_arg s, const char *c) { return lean_string_size(s) != strlen(c) + 1; }
static void sleep_ns(long ns) { struct timespec ts = { 0, ns }; nanosleep(&ts, NULL); }

static uint32_t exit_code(int st) {
  return WIFEXITED(st) ? (uint32_t)WEXITSTATUS(st)
       : WIFSIGNALED(st) ? (uint32_t)(128 + WTERMSIG(st)) : 255u;
}

static lean_obj_res to_bytes(const buf_t *b) {
  lean_obj_res a = lean_alloc_sarray(1, b->len, b->len);
  if (b->len > 0) memcpy(lean_sarray_cptr(a), b->data, b->len);
  return a;
}

static lean_obj_res mk_run_res(int err, int st, const buf_t *b0, const buf_t *b1) {
  if (err) return mk_err(err);
  lean_obj_res ret = lean_alloc_ctor(0, 2, 0);
  lean_obj_res p2 = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p2, 0, to_bytes(b0));
  lean_ctor_set(p2, 1, to_bytes(b1));
  lean_ctor_set(ret, 0, lean_box_uint32(exit_code(st)));
  lean_ctor_set(ret, 1, p2);
  return lean_io_result_mk_ok(ret);
}

static int buf_append(buf_t *b, const uint8_t *src, size_t n) {
  if (n == 0) return 0;
  if (n > SIZE_MAX - b->len) return ENOMEM;
  if (b->len + n > b->cap) {
    size_t cap = b->cap ? b->cap : 4096;
    while (cap < b->len + n) cap = cap > SIZE_MAX / 2 ? b->len + n : cap * 2;
    uint8_t *p = realloc(b->data, cap);
    if (!p) return ENOMEM;
    b->data = p; b->cap = cap;
  }
  memcpy(b->data + b->len, src, n);
  b->len += n;
  return 0;
}

static int drain_pipe(int *fd, buf_t *b, size_t cut) {
  uint8_t tmp[8192];
  size_t want = (cut > 0 && cut > b->len && cut - b->len < sizeof tmp) ? cut - b->len : sizeof tmp;
  ssize_t got;
  do { got = read(*fd, tmp, want); } while (got < 0 && errno == EINTR);
  if (got < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) return 0;
  if (got <= 0) { int e = got < 0 ? errno : 0; close_fd(fd); return e; }
  int err = buf_append(b, tmp, (size_t)got);
  if (err != 0) return err;
  if (cut > 0 && b->len >= cut) close_fd(fd);
  return 0;
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_stdio_init_sigpipe(uint32_t mode) {
  struct sigaction sa = { 0 };
  sa.sa_handler = SIG_DFL;
  sigemptyset(&sa.sa_mask);
  if (sigaction(SIGPIPE, &sa, NULL) != 0) return mk_err(errno);
  sigset_t s; sigemptyset(&s); sigaddset(&s, SIGPIPE);
  int rc = pthread_sigmask(mode == 0 ? SIG_UNBLOCK : SIG_BLOCK, &s, NULL);
  if (rc != 0) return mk_err(rc);
  if (mode == 1) {
    struct timespec z = { 0, 0 };
    while (sigtimedwait(&s, NULL, &z) < 0 && errno == EINTR) {}
  } else if (mode == 2) {
    rc = pthread_kill(pthread_self(), SIGPIPE);
    if (rc != 0) return mk_err(rc);
  }
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_stdio_sigpipe_state(void) {
  sigset_t cur, pend;
  int rc = pthread_sigmask(SIG_SETMASK, NULL, &cur);
  if (rc != 0) return mk_err(rc);
  if (sigpending(&pend) != 0) return mk_err(errno);
  uint32_t st = (sigismember(&cur, SIGPIPE) == 1 ? 1u : 0u) |
                (sigismember(&pend, SIGPIPE) == 1 ? 2u : 0u);
  return lean_io_result_mk_ok(lean_box_uint32(st));
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_stdio_run(
    b_lean_obj_arg exe_o, b_lean_obj_arg seed_o, b_lean_obj_arg idx_o,
    b_lean_obj_arg in_obj, uint32_t chunk_cap, uint32_t flags, uint32_t cut_out, uint32_t cut_err) {
  const char *exe = lean_string_cstr(exe_o);
  const char *seed_s = lean_string_cstr(seed_o), *idx_s = lean_string_cstr(idx_o);
  if (bad_str(exe_o, exe) || bad_str(seed_o, seed_s) || bad_str(idx_o, idx_s))
    return mk_err(EINVAL);
  int fds[6] = {-1, -1, -1, -1, -1, -1}, err = 0;
  for (int i = 0; i < 3; i++)
    if (pipe(&fds[i * 2]) != 0 || fcntl(fds[i * 2], F_SETFD, FD_CLOEXEC) != 0 ||
        fcntl(fds[i * 2 + 1], F_SETFD, FD_CLOEXEC) != 0) { err = errno; goto fail_pipes; }
  if (flags & LEANSWE_STDIO_FLAG_BREAK_OUT) close_fd(&fds[2]);
  if (flags & LEANSWE_STDIO_FLAG_BREAK_ERR) close_fd(&fds[4]);
  pid_t pid = fork();
  if (pid < 0) { err = errno; goto fail_pipes; }
  if (pid == 0) {
    static const uint32_t close_flags[3] = {
      LEANSWE_STDIO_FLAG_CLOSE_IN, LEANSWE_STDIO_FLAG_CLOSE_OUT, LEANSWE_STDIO_FLAG_CLOSE_ERR
    };
    static const uint32_t wrong_flags[3] = {
      LEANSWE_STDIO_FLAG_WRONG_IN, LEANSWE_STDIO_FLAG_WRONG_OUT, LEANSWE_STDIO_FLAG_WRONG_ERR
    };
    int want[3] = {fds[0], fds[3], fds[5]}, tmp[3];
    for (int i = 0; i < 3; i++)
      if ((tmp[i] = fcntl(want[i], F_DUPFD_CLOEXEC, 3)) < 0) _exit(126);
    for (int i = 0; i < 3; i++) {
      if (flags & close_flags[i]) {
        close(i);
      } else if (flags & wrong_flags[i]) {
        int mode = i == 0 ? O_WRONLY : O_RDONLY, fd;
        do { fd = open("/dev/null", mode); } while (fd < 0 && errno == EINTR);
        if (fd < 0) _exit(126);
        if (fd != i) { if (dup2(fd, i) != i) _exit(126); close(fd); }
      } else if (i == 0 && (flags & LEANSWE_STDIO_FLAG_DIR_IN)) {
        int fd;
        do { fd = open("/tmp", O_RDONLY | O_DIRECTORY); } while (fd < 0 && errno == EINTR);
        if (fd < 0) _exit(126);
        if (fd != 0) { if (dup2(fd, 0) != 0) _exit(126); close(fd); }
      } else {
        if (dup2(tmp[i], i) != i) _exit(126);
        if (flags & LEANSWE_STDIO_FLAG_NONBLOCK) {
          int fl = fcntl(i, F_GETFL, 0);
          if (fl < 0 || fcntl(i, F_SETFL, fl | O_NONBLOCK) != 0) _exit(126);
        }
      }
    }
    char *argv[4] = {(char *)exe, (char *)seed_s, (char *)idx_s, NULL};
    execv(exe, argv);
    _exit(127);
  }
  close(fds[0]); close(fds[3]); close(fds[5]);
  int pfd[3] = {fds[1], fds[2], fds[4]};
  size_t in_len = lean_sarray_size(in_obj), in_off = 0, cuts[2] = {cut_out, cut_err};
  uint32_t drop_in = LEANSWE_STDIO_FLAG_CLOSE_IN | LEANSWE_STDIO_FLAG_WRONG_IN |
                     LEANSWE_STDIO_FLAG_DIR_IN;
  if ((flags & drop_in) || in_len == 0) close_fd(&pfd[0]);
  else if (fcntl(pfd[0], F_SETFL, O_NONBLOCK) != 0) { err = errno; close_fd(&pfd[0]); }
  sigset_t ps, old; sigemptyset(&ps); sigaddset(&ps, SIGPIPE);
  int masked = 0, wb = 0, wp = 0, hit_epipe = 0;
  if (err == 0 && pfd[0] >= 0 && (err = pthread_sigmask(SIG_BLOCK, &ps, &old)) == 0) {
    masked = 1; wb = sigismember(&old, SIGPIPE) == 1;
    if (wb) { sigset_t pe; wp = sigpending(&pe) != 0 || sigismember(&pe, SIGPIPE) == 1; }
  }
  int paced = (flags & (LEANSWE_STDIO_FLAG_NONBLOCK | LEANSWE_STDIO_FLAG_SIGALRM)) != 0;
  int wait_ready = paced && pfd[0] >= 0 && pfd[1] >= 0;
  int slow_in = paced ? 4 : 0;
  int slow_out[2] = { paced ? 4 : 0, paced ? 4 : 0 };
  buf_t ob[2] = {{0}, {0}};
  while (err == 0 && (pfd[0] >= 0 || pfd[1] >= 0 || pfd[2] >= 0)) {
    if (wait_ready && pfd[1] < 0) { close_fd(&pfd[0]); wait_ready = 0; continue; }
    struct pollfd pf[3]; int kd[3]; nfds_t nf = 0;
    for (int k = 0; k < 3; k++) {
      if (k == 0 && wait_ready) continue;
      if (pfd[k] >= 0) { pf[nf] = (struct pollfd){pfd[k], k ? POLLIN : POLLOUT, 0}; kd[nf++] = k; }
    }
    if (poll(pf, nf, -1) < 0) { if (errno != EINTR) err = errno; continue; }
    for (nfds_t i = 0; i < nf && err == 0; i++) {
      short re = pf[i].revents; int k = kd[i];
      if (re & POLLNVAL) { err = EBADF; break; }
      if (k == 0 && (re & (POLLOUT | POLLERR | POLLHUP))) {
        if (re & (POLLERR | POLLHUP)) { close_fd(&pfd[0]); continue; }
        if (slow_in > 0) { slow_in--; sleep_ns(4000000L); }
        size_t w = in_len - in_off;
        if (chunk_cap > 0 && w > chunk_cap) w = chunk_cap;
        if (w > (size_t)SSIZE_MAX) w = (size_t)SSIZE_MAX;
        ssize_t put = write(pfd[0], lean_sarray_cptr(in_obj) + in_off, w);
        if (put < 0) {
          int e = errno;
          if (e == EPIPE) hit_epipe = 1;
          if (e != EINTR && e != EAGAIN && e != EWOULDBLOCK) close_fd(&pfd[0]);
        } else if (put == 0 || (in_off += (size_t)put) == in_len) close_fd(&pfd[0]);
      } else if (k > 0 && (re & (POLLIN | POLLHUP | POLLERR))) {
        if (!wait_ready && slow_out[k - 1] > 0) { slow_out[k - 1]--; sleep_ns(2000000L); }
        err = drain_pipe(&pfd[k], &ob[k - 1], cuts[k - 1]);
        if (wait_ready && k == 1 && ob[0].len > 0) {
          wait_ready = 0;
          sleep_ns(20000000L);
        }
      }
    }
  }
  if (masked && hit_epipe && !wp) {
    struct timespec z = {0, 0};
    while (sigtimedwait(&ps, NULL, &z) < 0 && errno == EINTR) {}
  }
  if (masked && !wb) (void)pthread_sigmask(SIG_UNBLOCK, &ps, NULL);
  for (int k = 0; k < 3; k++) close_fd(&pfd[k]);
  int st = 0;
  while (waitpid(pid, &st, 0) < 0) if (errno != EINTR) { if (!err) err = errno; break; }
  lean_obj_res ret = mk_run_res(err, st, &ob[0], &ob[1]);
  free(ob[0].data); free(ob[1].data);
  return ret;
fail_pipes:
  for (int i = 0; i < 6; i++) close_fd(&fds[i]);
  return mk_err(err);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_stdio_run_fifo(
    b_lean_obj_arg exe_o, b_lean_obj_arg seed_o, uint32_t cut_bytes) {
  const char *exe = lean_string_cstr(exe_o), *seed_s = lean_string_cstr(seed_o);
  if (bad_str(exe_o, exe) || bad_str(seed_o, seed_s)) return mk_err(EINVAL);
  char dir[] = "/tmp/leanswe-fifo-XXXXXX", path[64];
  if (!mkdtemp(dir)) return mk_err(errno);
  snprintf(path, sizeof path, "%s/f", dir);
  int syncp[2] = {-1, -1}, r1 = -1, r2 = -1, err = 0, st = 0, reaped = 0;
  buf_t ob[2] = {{0}, {0}};
  if (mkfifo(path, 0600) != 0 || pipe(syncp) != 0 ||
      fcntl(syncp[0], F_SETFD, FD_CLOEXEC) != 0 || fcntl(syncp[1], F_SETFD, FD_CLOEXEC) != 0) {
    err = errno; goto cleanup;
  }
  do { r1 = open(path, O_RDONLY | O_NONBLOCK | O_CLOEXEC); } while (r1 < 0 && errno == EINTR);
  if (r1 < 0) { err = errno; goto cleanup; }
  pid_t pid = fork();
  if (pid < 0) { err = errno; goto cleanup; }
  if (pid == 0) {
    close(r1); close(syncp[0]);
    int wfd;
    do { wfd = open(path, O_WRONLY); } while (wfd < 0 && errno == EINTR);
    if (wfd < 0) _exit(126);
    if (wfd != STDOUT_FILENO) {
      if (dup2(wfd, STDOUT_FILENO) != STDOUT_FILENO) _exit(126);
      close(wfd);
    }
    char *argv[4] = {(char *)exe, (char *)seed_s, (char *)"fifo", NULL};
    execv(exe, argv);
    _exit(127);
  }
  close_fd(&syncp[1]);
  char dummy;
  while (read(syncp[0], &dummy, 1) < 0 && errno == EINTR) {}
  close_fd(&syncp[0]);
  int paused = 0;
  while (err == 0 && r1 >= 0) {
    struct pollfd pf = { r1, POLLIN, 0 };
    int rc = poll(&pf, 1, 10);
    if (rc < 0) { if (errno != EINTR) err = errno; continue; }
    if (rc == 0) {
      if (waitpid(pid, &st, WNOHANG) == pid) {
        reaped = 1;
        while (err == 0 && r1 >= 0) err = drain_pipe(&r1, &ob[0], cut_bytes);
        break;
      }
      continue;
    }
    if (!paused && (pf.revents & POLLIN)) { paused = 1; sleep_ns(1000000L); }
    err = drain_pipe(&r1, &ob[0], cut_bytes);
  }
  close_fd(&r1);
  if (!reaped && err == 0) {
    do { r2 = open(path, O_RDONLY | O_NONBLOCK | O_CLOEXEC); } while (r2 < 0 && errno == EINTR);
    if (r2 < 0) err = errno;
  }
  while (err == 0 && r2 >= 0) {
    err = drain_pipe(&r2, &ob[1], 0);
    if (err != 0 || r2 < 0) break;
    struct pollfd pf = { r2, POLLIN, 0 };
    int rc = poll(&pf, 1, 10);
    if (rc < 0) { if (errno != EINTR) err = errno; continue; }
    if (rc == 0 && waitpid(pid, &st, WNOHANG) == pid) {
      reaped = 1;
      while (err == 0 && r2 >= 0) err = drain_pipe(&r2, &ob[1], 0);
      break;
    }
  }
  close_fd(&r2);
  while (!reaped && waitpid(pid, &st, 0) < 0) {
    if (errno != EINTR) { if (!err) err = errno; break; }
  }
cleanup:
  close_fd(&r1); close_fd(&r2); close_fd(&syncp[0]); close_fd(&syncp[1]);
  unlink(path); rmdir(dir);
  lean_obj_res ret = mk_run_res(err, st, &ob[0], &ob[1]);
  free(ob[0].data); free(ob[1].data);
  return ret;
}

static int64_t mono_ms(void) {
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0;
  return (int64_t)ts.tv_sec * 1000LL + (int64_t)(ts.tv_nsec / 1000000L);
}

static void sleep_ms(uint32_t ms) {
  struct timespec dl;
  if (clock_gettime(CLOCK_MONOTONIC, &dl) != 0) return;
  dl.tv_sec += (time_t)(ms / 1000u);
  long nsec = dl.tv_nsec + (long)(ms % 1000u) * 1000000L;
  if (nsec >= 1000000000L) { dl.tv_sec += 1; nsec -= 1000000000L; }
  dl.tv_nsec = nsec;
  while (clock_nanosleep(CLOCK_MONOTONIC, TIMER_ABSTIME, &dl, NULL) == EINTR) {}
}

static int set_nonblock(int fd) {
  int fl = fcntl(fd, F_GETFL, 0);
  if (fl < 0 || fcntl(fd, F_SETFL, fl | O_NONBLOCK) != 0) return errno;
  return 0;
}

static uint32_t diff_ceil_ms(struct timespec t0, struct timespec t1) {
  if (t1.tv_sec < t0.tv_sec || (t1.tv_sec == t0.tv_sec && t1.tv_nsec <= t0.tv_nsec)) return 0u;
  uint64_t ds = (uint64_t)t1.tv_sec - (uint64_t)t0.tv_sec;
  long dn = t1.tv_nsec - t0.tv_nsec;
  if (dn < 0) { ds -= 1ULL; dn += 1000000000L; }
  if (ds > (uint64_t)UINT32_MAX / 1000ULL) return UINT32_MAX;
  uint64_t ms = ds * 1000ULL + ((uint64_t)dn + 999999ULL) / 1000000ULL;
  return ms > UINT32_MAX ? UINT32_MAX : (uint32_t)ms;
}

static int measure_stall(
    pid_t pid, uint32_t stall_ms, int *st, int *stalled, int *reaped, uint32_t *cpu_ms) {
  *cpu_ms = 0u;
  clockid_t clk;
  struct timespec t0, t1;
  int have_t0 = 0, have_t1 = 0, clk_err = 0;
  int rc = clock_getcpuclockid(pid, &clk);
  if (rc == 0) {
    if (clock_gettime(clk, &t0) == 0) {
      have_t0 = 1;
    } else {
      int e = errno ? errno : EIO;
      if (e != ESRCH && e != EINVAL) return e;
      clk_err = e;
    }
  } else if (rc == ESRCH) {
    clk_err = rc;
  } else {
    return rc;
  }
  sleep_ms(stall_ms);
  if (have_t0) {
    if (clock_gettime(clk, &t1) == 0) {
      have_t1 = 1;
      *cpu_ms = diff_ceil_ms(t0, t1);
    } else {
      int e = errno ? errno : EIO;
      if (e != ESRCH && e != EINVAL) return e;
      clk_err = e;
    }
  }
  pid_t w;
  do { w = waitpid(pid, st, WNOHANG); } while (w < 0 && errno == EINTR);
  if (w == 0) {
    if (!have_t0 || !have_t1) return clk_err ? clk_err : EIO;
    *stalled = 1;
  } else if (w == pid) {
    *reaped = 1;
  } else {
    return errno ? errno : EIO;
  }
  return 0;
}

static lean_obj_res mk_wait_res(
    int err, int st, int stalled, uint32_t cpu_ms, uint32_t errq, const buf_t *b) {
  if (err) return mk_err(err);
  lean_obj_res p4 = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p4, 0, lean_box_uint32(errq));
  lean_ctor_set(p4, 1, to_bytes(b));
  lean_obj_res p3 = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p3, 0, lean_box_uint32(cpu_ms));
  lean_ctor_set(p3, 1, p4);
  lean_obj_res p2 = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p2, 0, lean_box(stalled ? 1u : 0u));
  lean_ctor_set(p2, 1, p3);
  lean_obj_res ret = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(ret, 0, lean_box_uint32(exit_code(st)));
  lean_ctor_set(ret, 1, p2);
  return lean_io_result_mk_ok(ret);
}

static int wait_ready_byte(int fd, int64_t timeout_ms) {
  int64_t end = mono_ms() + timeout_ms;
  for (;;) {
    int64_t rem = end - mono_ms();
    if (rem <= 0) return ETIMEDOUT;
    struct pollfd pf = { fd, POLLIN, 0 };
    int rc = poll(&pf, 1, (int)(rem > INT_MAX ? INT_MAX : rem));
    if (rc < 0) { if (errno == EINTR) continue; return errno; }
    if (rc == 0) return ETIMEDOUT;
    uint8_t ch = 0;
    ssize_t got;
    do { got = read(fd, &ch, 1); } while (got < 0 && errno == EINTR);
    if (got < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) continue;
    return (got == 1 && ch == (uint8_t)'R') ? 0 : (got < 0 ? errno : EIO);
  }
}

static int drain_skip(int *fd, buf_t *b, size_t *skip, uint8_t fill) {
  uint8_t tmp[8192];
  for (;;) {
    ssize_t got;
    do { got = read(*fd, tmp, sizeof tmp); } while (got < 0 && errno == EINTR);
    if (got < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) return 0;
    if (got <= 0) { int e = got < 0 ? errno : 0; close_fd(fd); return e; }
    size_t n = (size_t)got, off = 0;
    if (*skip > 0) {
      size_t take = n < *skip ? n : *skip;
      for (size_t i = 0; i < take; i++) if (tmp[i] != fill) return EPROTO;
      *skip -= take;
      off = take;
    }
    int err = buf_append(b, tmp + off, n - off);
    if (err != 0) return err;
  }
}

static int prefill_fd(int fd, int is_sock, uint8_t fill_byte, size_t *written) {
  uint8_t fill[4096];
  memset(fill, fill_byte, sizeof fill);
  for (int round = 0; round < 8; round++) {
    size_t added = 0;
    for (;;) {
      ssize_t n = is_sock ? send(fd, fill, sizeof fill, MSG_NOSIGNAL)
                          : write(fd, fill, sizeof fill);
      if (n > 0) { added += (size_t)n; *written += (size_t)n; continue; }
      if (n < 0 && errno == EINTR) continue;
      if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) break;
      return n < 0 ? errno : EIO;
    }
    sleep_ms(10);
    if (added == 0 && round > 0) break;
  }
  return 0;
}

static pid_t spawn_stdio_child(
    const char *exe, const char *seed_s, const char *mode, int in_fd, int out_fd, int err_fd) {
  pid_t pid = fork();
  if (pid != 0) return pid;
  int want[3] = { in_fd, out_fd, err_fd }, tmp[3] = { -1, -1, -1 };
  for (int i = 0; i < 3; i++) {
    if (want[i] < 0) {
      int fd;
      do { fd = open("/dev/null", i == 0 ? O_RDONLY : O_WRONLY); } while (fd < 0 && errno == EINTR);
      if (fd < 0) _exit(126);
      tmp[i] = fcntl(fd, F_DUPFD_CLOEXEC, 3);
      close(fd);
    } else {
      tmp[i] = fcntl(want[i], F_DUPFD_CLOEXEC, 3);
    }
    if (tmp[i] < 0) _exit(126);
  }
  for (int i = 0; i < 3; i++) if (dup2(tmp[i], i) != i) _exit(126);
  char *argv[4] = { (char *)exe, (char *)seed_s, (char *)mode, NULL };
  execv(exe, argv);
  _exit(127);
}

static void reap_child(pid_t pid, int *reaped, int *st, int *err) {
  if (pid <= 0 || *reaped) return;
  if (*err != 0) (void)kill(pid, SIGKILL);
  while (waitpid(pid, st, 0) < 0) {
    if (errno != EINTR) {
      if (errno == ECHILD) *reaped = 1;
      if (*err == 0) *err = errno;
      return;
    }
  }
  *reaped = 1;
}

static int open_raw_pty(int *m_out, int *s_out, char *slave_path, size_t slave_cap) {
  int m = posix_openpt(O_RDWR | O_NOCTTY | O_CLOEXEC), s = -1, err = 0;
  if (m < 0 || grantpt(m) != 0 || unlockpt(m) != 0 ||
      ptsname_r(m, slave_path, slave_cap) != 0) {
    err = errno ? errno : EIO;
    goto fail;
  }
  do { s = open(slave_path, O_RDWR | O_NOCTTY | O_CLOEXEC); } while (s < 0 && errno == EINTR);
  if (s < 0) { err = errno; goto fail; }
  struct termios tio;
  if (tcgetattr(s, &tio) != 0) { err = errno; goto fail; }
  cfmakeraw(&tio);
  if (tcsetattr(s, TCSANOW, &tio) != 0) { err = errno; goto fail; }
  *m_out = m;
  *s_out = s;
  return 0;
fail:
  close_fd(&s);
  close_fd(&m);
  return err;
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_stdio_run_pty(
    b_lean_obj_arg exe_o, b_lean_obj_arg seed_o, uint32_t stall_ms) {
  const char *exe = lean_string_cstr(exe_o), *seed_s = lean_string_cstr(seed_o);
  if (bad_str(exe_o, exe) || bad_str(seed_o, seed_s)) return mk_err(EINVAL);
  int m = -1, s = -1, rdy[2] = { -1, -1 }, err = 0, st = 0, reaped = 0, stalled = 0;
  uint32_t cpu_ms = 0u;
  pid_t pid = -1;
  buf_t ob = { 0 };
  char slave_path[128];
  if ((err = open_raw_pty(&m, &s, slave_path, sizeof slave_path)) != 0) goto cleanup;
  close_fd(&s);
  if ((err = set_nonblock(m)) != 0) goto cleanup;
  size_t skip = 0;
  if ((err = prefill_fd(m, 0, 0x55u, &skip)) != 0) goto cleanup;
  if (pipe(rdy) != 0 || fcntl(rdy[0], F_SETFD, FD_CLOEXEC) != 0 ||
      fcntl(rdy[1], F_SETFD, FD_CLOEXEC) != 0) {
    err = errno; goto cleanup;
  }
  pid = spawn_stdio_child(exe, seed_s, "stall_write", -1, m, rdy[1]);
  if (pid < 0) { err = errno; goto cleanup; }
  close_fd(&rdy[1]);
  err = wait_ready_byte(rdy[0], 5000);
  close_fd(&rdy[0]);
  if (err != 0) goto cleanup;
  if ((err = measure_stall(pid, stall_ms, &st, &stalled, &reaped, &cpu_ms)) != 0) goto cleanup;
  do {
    s = open(slave_path, O_RDONLY | O_NOCTTY | O_NONBLOCK | O_CLOEXEC);
  } while (s < 0 && errno == EINTR);
  if (s < 0) { err = errno; goto cleanup; }
  int64_t deadline = mono_ms() + 5000, quiet_end = -1;
  while (err == 0 && s >= 0) {
    size_t prev_skip = skip, prev_len = ob.len;
    err = drain_skip(&s, &ob, &skip, 0x55u);
    if (err != 0 || s < 0) break;
    if (!reaped) {
      pid_t w;
      do { w = waitpid(pid, &st, WNOHANG); } while (w < 0 && errno == EINTR);
      if (w == pid) {
        reaped = 1;
        err = drain_skip(&s, &ob, &skip, 0x55u);
        if (err != 0 || s < 0) break;
      } else if (w < 0) {
        err = errno; break;
      }
    }
    int64_t now = mono_ms();
    if (reaped) {
      if (exit_code(st) != 0) break;
      if (quiet_end < 0 || skip != prev_skip || ob.len != prev_len) quiet_end = now + 50;
      else if (now >= quiet_end) break;
    }
    int64_t limit = reaped ? deadline + 50 : deadline;
    if (now >= limit || (reaped && quiet_end > limit)) { err = ETIMEDOUT; break; }
    int64_t wait_ms = reaped ? quiet_end - now : (deadline - now > 10 ? 10 : deadline - now);
    struct pollfd pf = { s, POLLIN, 0 };
    if (poll(&pf, 1, (int)(wait_ms > INT_MAX ? INT_MAX : wait_ms)) < 0 && errno != EINTR) {
      err = errno; break;
    }
  }
cleanup:
  reap_child(pid, &reaped, &st, &err);
  close_fd(&rdy[0]); close_fd(&rdy[1]); close_fd(&s); close_fd(&m);
  lean_obj_res ret = mk_wait_res(err, st, stalled, cpu_ms, 0u, &ob);
  free(ob.data);
  return ret;
}

#ifdef __linux__
static int tcp_loopback_pair(int small_buf, int *c_out, int *a_out) {
  int ls = -1, c = -1, a = -1, err = 0, one = 1, sz = 4096;
  ls = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
  if (ls < 0) return errno;
  if (setsockopt(ls, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one) != 0) { err = errno; goto fail; }
  if (small_buf && setsockopt(ls, SOL_SOCKET, SO_RCVBUF, &sz, sizeof sz) != 0) {
    err = errno; goto fail;
  }
  struct sockaddr_in addr;
  memset(&addr, 0, sizeof addr);
  addr.sin_family = AF_INET;
  addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  socklen_t alen = sizeof addr;
  if (bind(ls, (struct sockaddr *)&addr, alen) != 0 || listen(ls, 1) != 0 ||
      getsockname(ls, (struct sockaddr *)&addr, &alen) != 0) {
    err = errno; goto fail;
  }
  c = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
  if (c < 0) { err = errno; goto fail; }
  if (small_buf && setsockopt(c, SOL_SOCKET, SO_SNDBUF, &sz, sizeof sz) != 0) {
    err = errno; goto fail;
  }
  while (connect(c, (struct sockaddr *)&addr, alen) != 0) {
    if (errno != EINTR) { err = errno; goto fail; }
  }
  do { a = accept4(ls, NULL, NULL, SOCK_CLOEXEC); } while (a < 0 && errno == EINTR);
  if (a < 0) { err = errno; goto fail; }
  if (small_buf && setsockopt(a, SOL_SOCKET, SO_RCVBUF, &sz, sizeof sz) != 0) {
    err = errno; goto fail;
  }
  close(ls);
  *c_out = c; *a_out = a;
  return 0;
fail:
  close_fd(&ls); close_fd(&c); close_fd(&a);
  return err;
}
#endif

#if defined(__linux__) && defined(SO_TIMESTAMPING)

static int queue_tx_timestamp(int c, int a, int clear_opt) {
  int ts = SOF_TIMESTAMPING_SOFTWARE | SOF_TIMESTAMPING_TX_SOFTWARE | SOF_TIMESTAMPING_OPT_TSONLY;
  if (setsockopt(c, SOL_SOCKET, SO_TIMESTAMPING, &ts, sizeof ts) != 0) return errno;
  uint8_t tag = 0x54u, got = 0;
  ssize_t n;
  do { n = send(c, &tag, 1, MSG_NOSIGNAL); } while (n < 0 && errno == EINTR);
  if (n != 1) return n < 0 ? errno : EIO;
  do { n = recv(a, &got, 1, 0); } while (n < 0 && errno == EINTR);
  if (n != 1 || got != tag) return n < 0 ? errno : EIO;
  int64_t end = mono_ms() + 1000;
  for (;;) {
    int64_t rem = end - mono_ms();
    if (rem <= 0) return ETIMEDOUT;
    struct pollfd pf = { c, 0, 0 };
    int rc = poll(&pf, 1, (int)(rem > INT_MAX ? INT_MAX : rem));
    if (rc < 0) { if (errno == EINTR) continue; return errno; }
    if (rc > 0 && (pf.revents & POLLERR)) break;
  }
  if (clear_opt) {
    int zero = 0;
    if (setsockopt(c, SOL_SOCKET, SO_TIMESTAMPING, &zero, sizeof zero) != 0) return errno;
  }
  return 0;
}

static uint32_t count_errqueue(int fd) {
  uint32_t cnt = 0;
  for (;;) {
    uint8_t data[64], ctrl[512];
    struct iovec iov = { data, sizeof data };
    struct msghdr msg;
    memset(&msg, 0, sizeof msg);
    msg.msg_iov = &iov;
    msg.msg_iovlen = 1;
    msg.msg_control = ctrl;
    msg.msg_controllen = sizeof ctrl;
    ssize_t n = recvmsg(fd, &msg, MSG_ERRQUEUE | MSG_DONTWAIT);
    if (n < 0) { if (errno == EINTR) continue; break; }
    cnt++;
  }
  return cnt;
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_stdio_run_tcp_errq(
    b_lean_obj_arg exe_o, b_lean_obj_arg seed_o, uint8_t is_write,
    b_lean_obj_arg in_obj, uint32_t stall_ms) {
  const char *exe = lean_string_cstr(exe_o), *seed_s = lean_string_cstr(seed_o);
  if (bad_str(exe_o, exe) || bad_str(seed_o, seed_s)) return mk_err(EINVAL);
  int c = -1, a = -1, rdy[2] = { -1, -1 }, outp[2] = { -1, -1 };
  int err = 0, st = 0, reaped = 0, stalled = 0;
  uint32_t cpu_ms = 0u, errq = 0;
  pid_t pid = -1;
  buf_t ob = { 0 };
  size_t skip = 0;
  if ((err = tcp_loopback_pair(is_write != 0, &c, &a)) != 0) goto cleanup;
  if ((err = queue_tx_timestamp(c, a, is_write != 0)) != 0) goto cleanup;
  if ((err = set_nonblock(c)) != 0) goto cleanup;
  if (is_write && (err = prefill_fd(c, 1, 0x55u, &skip)) != 0) goto cleanup;
  if (pipe(rdy) != 0 || fcntl(rdy[0], F_SETFD, FD_CLOEXEC) != 0 ||
      fcntl(rdy[1], F_SETFD, FD_CLOEXEC) != 0) {
    err = errno; goto cleanup;
  }
  if (!is_write && (pipe(outp) != 0 || fcntl(outp[0], F_SETFD, FD_CLOEXEC) != 0 ||
      fcntl(outp[1], F_SETFD, FD_CLOEXEC) != 0)) {
    err = errno; goto cleanup;
  }
  pid = spawn_stdio_child(exe, seed_s, is_write ? "stall_write" : "stall_read",
      is_write ? -1 : c, is_write ? c : outp[1], rdy[1]);
  if (pid < 0) { err = errno; goto cleanup; }
  close_fd(&rdy[1]);
  close_fd(&outp[1]);
  err = wait_ready_byte(rdy[0], 5000);
  close_fd(&rdy[0]);
  if (err != 0) goto cleanup;
  if ((err = measure_stall(pid, stall_ms, &st, &stalled, &reaped, &cpu_ms)) != 0) goto cleanup;
  if ((err = set_nonblock(a)) != 0) goto cleanup;
  int64_t deadline = mono_ms() + 5000;
  if (is_write) {
    int shut = 0;
    if (reaped) { (void)shutdown(c, SHUT_WR); shut = 1; }
    while (err == 0 && a >= 0) {
      err = drain_skip(&a, &ob, &skip, 0x55u);
      if (err != 0 || a < 0) break;
      if (!reaped) {
        pid_t w;
        do { w = waitpid(pid, &st, WNOHANG); } while (w < 0 && errno == EINTR);
        if (w == pid) { reaped = 1; if (!shut) { (void)shutdown(c, SHUT_WR); shut = 1; } }
        else if (w < 0) { err = errno; break; }
      }
      if (mono_ms() >= deadline) { err = ETIMEDOUT; break; }
      struct pollfd pf = { a, POLLIN, 0 };
      if (poll(&pf, 1, 10) < 0 && errno != EINTR) { err = errno; break; }
    }
  } else {
    if ((err = set_nonblock(outp[0])) != 0) goto cleanup;
    const uint8_t *in_ptr = lean_sarray_cptr(in_obj);
    size_t in_len = lean_sarray_size(in_obj), in_off = 0;
    if (in_len == 0) { (void)shutdown(a, SHUT_WR); close_fd(&a); }
    while (err == 0 && (a >= 0 || outp[0] >= 0)) {
      if (mono_ms() >= deadline) { err = ETIMEDOUT; break; }
      struct pollfd pf[2];
      nfds_t nf = 0;
      if (a >= 0) pf[nf++] = (struct pollfd){ a, POLLOUT, 0 };
      if (outp[0] >= 0) pf[nf++] = (struct pollfd){ outp[0], POLLIN, 0 };
      if (poll(pf, nf, 10) < 0) { if (errno != EINTR) err = errno; continue; }
      for (nfds_t i = 0; i < nf && err == 0; i++) {
        if (pf[i].fd == a && (pf[i].revents & (POLLOUT | POLLERR | POLLHUP))) {
          ssize_t put;
          do {
            put = send(a, in_ptr + in_off, in_len - in_off, MSG_NOSIGNAL);
          } while (put < 0 && errno == EINTR);
          if (put < 0) {
            if (errno != EAGAIN && errno != EWOULDBLOCK) err = errno;
          } else if ((in_off += (size_t)put) == in_len) {
            (void)shutdown(a, SHUT_WR);
            close_fd(&a);
          }
        } else if (pf[i].fd == outp[0] && (pf[i].revents & (POLLIN | POLLERR | POLLHUP))) {
          err = drain_pipe(&outp[0], &ob, 0);
        }
      }
    }
  }
cleanup:
  reap_child(pid, &reaped, &st, &err);
  if (err == 0 && c >= 0) errq = count_errqueue(c);
  close_fd(&rdy[0]); close_fd(&rdy[1]); close_fd(&outp[0]); close_fd(&outp[1]);
  close_fd(&a); close_fd(&c);
  lean_obj_res ret = mk_wait_res(err, st, stalled, cpu_ms, errq, &ob);
  free(ob.data);
  return ret;
}
#else
LEAN_EXPORT lean_obj_res leanswe_fuzz_stdio_run_tcp_errq(
    b_lean_obj_arg exe_o, b_lean_obj_arg seed_o, uint8_t is_write,
    b_lean_obj_arg in_obj, uint32_t stall_ms) {
  (void)exe_o; (void)seed_o; (void)is_write; (void)in_obj; (void)stall_ms;
  return mk_err(ENOTSUP);
}
#endif

LEAN_EXPORT lean_obj_res leanswe_fuzz_stdio_run_reg(
    b_lean_obj_arg exe_o, b_lean_obj_arg seed_o, b_lean_obj_arg in_obj) {
  const char *exe = lean_string_cstr(exe_o), *seed_s = lean_string_cstr(seed_o);
  if (bad_str(exe_o, exe) || bad_str(seed_o, seed_s)) return mk_err(EINVAL);
  char dir[] = "/tmp/leanswe-reg-XXXXXX", p_in[64], p_out[64], p_err[64];
  if (!mkdtemp(dir)) return mk_err(errno);
  snprintf(p_in, sizeof p_in, "%s/in", dir);
  snprintf(p_out, sizeof p_out, "%s/out", dir);
  snprintf(p_err, sizeof p_err, "%s/err", dir);
  int in_fd = -1, out_fd = -1, err_fd = -1, err = 0, st = 0, reaped = 0;
  pid_t pid = -1;
  buf_t ob[2] = { { 0 }, { 0 } };
  do { in_fd = open(p_in, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0600); }
  while (in_fd < 0 && errno == EINTR);
  if (in_fd < 0) { err = errno; goto cleanup; }
  const uint8_t *in_ptr = lean_sarray_cptr(in_obj);
  size_t in_len = lean_sarray_size(in_obj), off = 0;
  while (off < in_len) {
    ssize_t put;
    do { put = write(in_fd, in_ptr + off, in_len - off); } while (put < 0 && errno == EINTR);
    if (put <= 0) { err = put < 0 ? errno : EIO; goto cleanup; }
    off += (size_t)put;
  }
  close_fd(&in_fd);
  do { in_fd = open(p_in, O_RDONLY | O_CLOEXEC); } while (in_fd < 0 && errno == EINTR);
  if (in_fd < 0) { err = errno; goto cleanup; }
  do { out_fd = open(p_out, O_RDWR | O_CREAT | O_TRUNC | O_CLOEXEC, 0600); }
  while (out_fd < 0 && errno == EINTR);
  if (out_fd < 0) { err = errno; goto cleanup; }
  do { err_fd = open(p_err, O_RDWR | O_CREAT | O_TRUNC | O_CLOEXEC, 0600); }
  while (err_fd < 0 && errno == EINTR);
  if (err_fd < 0) { err = errno; goto cleanup; }
  pid = spawn_stdio_child(exe, seed_s, "reg", in_fd, out_fd, err_fd);
  if (pid < 0) { err = errno; goto cleanup; }
  reap_child(pid, &reaped, &st, &err);
  pid = -1;
  if (err == 0 && (lseek(out_fd, 0, SEEK_SET) != 0 || lseek(err_fd, 0, SEEK_SET) != 0))
    err = errno;
  while (err == 0 && out_fd >= 0) err = drain_pipe(&out_fd, &ob[0], 0);
  while (err == 0 && err_fd >= 0) err = drain_pipe(&err_fd, &ob[1], 0);
cleanup:
  reap_child(pid, &reaped, &st, &err);
  close_fd(&in_fd); close_fd(&out_fd); close_fd(&err_fd);
  unlink(p_in); unlink(p_out); unlink(p_err); rmdir(dir);
  lean_obj_res ret = mk_run_res(err, st, &ob[0], &ob[1]);
  free(ob[0].data); free(ob[1].data);
  return ret;
}

#ifdef __linux__
LEAN_EXPORT lean_obj_res leanswe_fuzz_stdio_run_closed_peer(
    b_lean_obj_arg exe_o, b_lean_obj_arg seed_o, uint32_t mode) {
  static const char *const mode_names[4] = {
    "tcp_rst_read", "tcp_rst_write", "pty_master_read_closed_slave", "pty_slave_closed_master"
  };
  const char *exe = lean_string_cstr(exe_o), *seed_s = lean_string_cstr(seed_o);
  if (bad_str(exe_o, exe) || bad_str(seed_o, seed_s) || mode > 3u) return mk_err(EINVAL);
  int c = -1, a = -1, m = -1, s = -1, err = 0, st = 0, reaped = 0;
  pid_t pid = -1;
  if (mode <= 1u) {
    if ((err = tcp_loopback_pair(0, &c, &a)) != 0) goto cleanup;
    struct linger lg = { 1, 0 };
    if (setsockopt(a, SOL_SOCKET, SO_LINGER, &lg, sizeof lg) != 0) { err = errno; goto cleanup; }
    close_fd(&a);
    int64_t end = mono_ms() + 2000;
    for (;;) {
      int64_t rem = end - mono_ms();
      if (rem <= 0) { err = ETIMEDOUT; goto cleanup; }
      struct pollfd pf = { c, 0, 0 };
      int rc = poll(&pf, 1, (int)(rem > INT_MAX ? INT_MAX : rem));
      if (rc < 0) { if (errno == EINTR) continue; err = errno; goto cleanup; }
      if (rc == 0) { err = ETIMEDOUT; goto cleanup; }
      if (pf.revents & POLLNVAL) { err = EBADF; goto cleanup; }
      if (pf.revents & POLLERR) break;
      sleep_ns(1000000L);
    }
    pid = spawn_stdio_child(exe, seed_s, mode_names[mode],
        mode == 0u ? c : -1, mode == 1u ? c : -1, -1);
    if (pid < 0) { err = errno; goto cleanup; }
    close_fd(&c);
  } else {
    char slave_path[128];
    if ((err = open_raw_pty(&m, &s, slave_path, sizeof slave_path)) != 0) goto cleanup;
    if (mode == 2u) {
      close_fd(&s);
      pid = spawn_stdio_child(exe, seed_s, mode_names[mode], m, -1, -1);
      if (pid < 0) { err = errno; goto cleanup; }
      close_fd(&m);
    } else {
      close_fd(&m);
      pid = spawn_stdio_child(exe, seed_s, mode_names[mode], s, s, -1);
      if (pid < 0) { err = errno; goto cleanup; }
      close_fd(&s);
    }
  }
cleanup:
  reap_child(pid, &reaped, &st, &err);
  close_fd(&a); close_fd(&c); close_fd(&s); close_fd(&m);
  return err ? mk_err(err) : lean_io_result_mk_ok(lean_box_uint32(exit_code(st)));
}
#else
LEAN_EXPORT lean_obj_res leanswe_fuzz_stdio_run_closed_peer(
    b_lean_obj_arg exe_o, b_lean_obj_arg seed_o, uint32_t mode) {
  (void)exe_o; (void)seed_o; (void)mode;
  return mk_err(ENOTSUP);
}
#endif
