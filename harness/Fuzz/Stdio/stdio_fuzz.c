#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <fcntl.h>
#include <lean/lean.h>
#include <limits.h>
#include <poll.h>
#include <signal.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

typedef struct { uint8_t *data; size_t len, cap; } buf_t;

static lean_obj_res mk_err(int e) {
  return lean_io_result_mk_error(lean_decode_io_error(e ? e : EIO, NULL));
}
static void close_fd(int *fd) { if (*fd >= 0) { close(*fd); *fd = -1; } }
static int bad_str(b_lean_obj_arg s, const char *c) { return lean_string_size(s) != strlen(c) + 1; }

static lean_obj_res to_bytes(const buf_t *b) {
  lean_obj_res a = lean_alloc_sarray(1, b->len, b->len);
  if (b->len > 0) memcpy(lean_sarray_cptr(a), b->data, b->len);
  return a;
}

static int drain_pipe(int *fd, buf_t *b, size_t cut) {
  uint8_t tmp[8192];
  size_t want = (cut > 0 && cut > b->len && cut - b->len < sizeof tmp) ? cut - b->len : sizeof tmp;
  ssize_t got;
  do { got = read(*fd, tmp, want); } while (got < 0 && errno == EINTR);
  if (got <= 0) { int e = got < 0 ? errno : 0; close_fd(fd); return e; }
  size_t n = (size_t)got;
  if (n > SIZE_MAX - b->len) return ENOMEM;
  if (b->len + n > b->cap) {
    size_t cap = b->cap ? b->cap : 4096;
    while (cap < b->len + n) cap = cap > SIZE_MAX / 2 ? b->len + n : cap * 2;
    uint8_t *p = realloc(b->data, cap);
    if (!p) return ENOMEM;
    b->data = p; b->cap = cap;
  }
  memcpy(b->data + b->len, tmp, n);
  b->len += n;
  if (cut > 0 && b->len >= cut) close_fd(fd);
  return 0;
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_stdio_init_sigpipe(void) {
  struct sigaction sa = {0};
  sa.sa_handler = SIG_DFL;
  sigemptyset(&sa.sa_mask);
  if (sigaction(SIGPIPE, &sa, NULL) != 0) return mk_err(errno);
  sigset_t s; sigemptyset(&s); sigaddset(&s, SIGPIPE);
  int rc = pthread_sigmask(SIG_UNBLOCK, &s, NULL);
  return rc == 0 ? lean_io_result_mk_ok(lean_box(0)) : mk_err(rc);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_stdio_sigpipe_clean(void) {
  sigset_t cur, pend;
  int ok = pthread_sigmask(SIG_SETMASK, NULL, &cur) == 0 && sigismember(&cur, SIGPIPE) == 0 &&
           sigpending(&pend) == 0 && sigismember(&pend, SIGPIPE) == 0;
  return lean_io_result_mk_ok(lean_box(ok ? 1 : 0));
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
  if (flags & 8u) close_fd(&fds[2]);
  if (flags & 16u) close_fd(&fds[4]);
  pid_t pid = fork();
  if (pid < 0) { err = errno; goto fail_pipes; }
  if (pid == 0) {
    int want[3] = {fds[0], fds[3], fds[5]}, tmp[3];
    for (int i = 0; i < 3; i++)
      if ((tmp[i] = fcntl(want[i], F_DUPFD_CLOEXEC, 3)) < 0) _exit(126);
    for (int i = 0; i < 3; i++) {
      if (flags & (1u << i)) {
        close(i);
      } else if (flags & (32u << i)) {
        int mode = i == 0 ? O_WRONLY : O_RDONLY;
        int fd;
        do {
          fd = open("/dev/null", mode);
        } while (fd < 0 && errno == EINTR);
        if (fd < 0) _exit(126);
        if (fd != i) {
          if (dup2(fd, i) != i) _exit(126);
          close(fd);
        }
      } else if (dup2(tmp[i], i) != i) {
        _exit(126);
      }
    }
    char *argv[4] = {(char *)exe, (char *)seed_s, (char *)idx_s, NULL};
    execv(exe, argv);
    _exit(127);
  }
  close(fds[0]); close(fds[3]); close(fds[5]);
  int pfd[3] = {fds[1], fds[2], fds[4]};
  size_t in_len = lean_sarray_size(in_obj), in_off = 0, cuts[2] = {cut_out, cut_err};
  if ((flags & (1u | 32u)) || in_len == 0) close_fd(&pfd[0]);
  else if (fcntl(pfd[0], F_SETFL, O_NONBLOCK) != 0) { err = errno; close_fd(&pfd[0]); }
  sigset_t ps, old; sigemptyset(&ps); sigaddset(&ps, SIGPIPE);
  int masked = 0, wb = 0, wp = 0, hit_epipe = 0;
  if (err == 0 && pfd[0] >= 0 && (err = pthread_sigmask(SIG_BLOCK, &ps, &old)) == 0) {
    masked = 1; wb = sigismember(&old, SIGPIPE) == 1;
    if (wb) { sigset_t pe; wp = sigpending(&pe) != 0 || sigismember(&pe, SIGPIPE) == 1; }
  }
  buf_t ob[2] = {{0}, {0}};
  while (err == 0 && (pfd[0] >= 0 || pfd[1] >= 0 || pfd[2] >= 0)) {
    struct pollfd pf[3]; int kd[3]; nfds_t nf = 0;
    for (int k = 0; k < 3; k++)
      if (pfd[k] >= 0) { pf[nf] = (struct pollfd){pfd[k], k ? POLLIN : POLLOUT, 0}; kd[nf++] = k; }
    if (poll(pf, nf, -1) < 0) { if (errno != EINTR) err = errno; continue; }
    for (nfds_t i = 0; i < nf && err == 0; i++) {
      short re = pf[i].revents; int k = kd[i];
      if (re & POLLNVAL) { err = EBADF; break; }
      if (k == 0 && (re & (POLLOUT | POLLERR | POLLHUP))) {
        if (re & (POLLERR | POLLHUP)) { close_fd(&pfd[0]); continue; }
        size_t w = in_len - in_off;
        if (chunk_cap > 0 && w > chunk_cap) w = chunk_cap;
        if (w > (size_t)SSIZE_MAX) w = (size_t)SSIZE_MAX;
        ssize_t put = write(pfd[0], lean_sarray_cptr(in_obj) + in_off, w);
        if (put < 0) {
          int e = errno;
          if (e == EPIPE) hit_epipe = 1;
          if (e != EINTR && e != EAGAIN && e != EWOULDBLOCK) close_fd(&pfd[0]);
        } else if (put == 0 || (in_off += (size_t)put) == in_len) close_fd(&pfd[0]);
      } else if (k > 0 && (re & (POLLIN | POLLHUP | POLLERR)))
        err = drain_pipe(&pfd[k], &ob[k - 1], cuts[k - 1]);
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
  lean_obj_res ret = err ? mk_err(err) : lean_alloc_ctor(0, 2, 0);
  if (!err) {
    uint32_t code = WIFEXITED(st) ? (uint32_t)WEXITSTATUS(st)
                  : WIFSIGNALED(st) ? (uint32_t)(128 + WTERMSIG(st)) : 255u;
    lean_obj_res p2 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p2, 0, to_bytes(&ob[0])); lean_ctor_set(p2, 1, to_bytes(&ob[1]));
    lean_ctor_set(ret, 0, lean_box_uint32(code)); lean_ctor_set(ret, 1, p2);
    ret = lean_io_result_mk_ok(ret);
  }
  free(ob[0].data); free(ob[1].data);
  return ret;
fail_pipes:
  for (int i = 0; i < 6; i++) close_fd(&fds[i]);
  return mk_err(err);
}
