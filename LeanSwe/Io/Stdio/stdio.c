#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <lean/lean.h>
#include <limits.h>
#include <poll.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#define LEANSWE_STDIO_READ_CAP 65536u
#define LEANSWE_STDIO_WRITE_CHUNK 0x7fff0000u
#define LEANSWE_NSEC_PER_SEC 1000000000L
#define LEANSWE_WAIT_INIT_NS 100000L
#define LEANSWE_WAIT_CAP_NS 16000000L

_Static_assert(sizeof(time_t) == sizeof(int64_t) && (time_t)-1 < 0, "64-bit signed time_t");
_Static_assert((size_t)LEANSWE_STDIO_WRITE_CHUNK <= (size_t)SSIZE_MAX, "chunk fits ssize_t");

static atomic_int g_closed[3];

static lean_obj_res mk_io_err(int err) {
  return lean_io_result_mk_error(lean_decode_io_error(err != 0 ? err : EIO, NULL));
}

static lean_obj_res mk_closed(void) {
  lean_obj_res r = lean_alloc_ctor(0, 1, 0);
  lean_ctor_set(r, 0, lean_box(0));
  return lean_io_result_mk_ok(r);
}

static lean_obj_res mk_ok(lean_obj_res val) {
  lean_obj_res r = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(r, 0, val);
  return lean_io_result_mk_ok(r);
}

static lean_obj_res mark_closed(int fd) {
  atomic_store_explicit(&g_closed[fd], 1, memory_order_release);
  return mk_closed();
}

static int is_closed_chr_eio(int fd) {
  struct stat st;
  if (fstat(fd, &st) != 0 || !S_ISCHR(st.st_mode)) return 0;
  unsigned int ptn = 0;
  if (ioctl(fd, TIOCGPTN, &ptn) == 0) return 1;
  struct pollfd p = { fd, 0, 0 };
  int rc;
  do {
    p.revents = 0;
    rc = poll(&p, 1, 0);
  } while (rc < 0 && errno == EINTR);
  return rc > 0 && (p.revents & POLLHUP) != 0;
}

static int is_closed_err(int fd, int err) {
  switch (err) {
    case EBADF:
    case EISDIR:
    case EPIPE:
    case ECONNRESET:
    case ENOTCONN:
    case ESHUTDOWN:
      return 1;
    case EIO:
      return is_closed_chr_eio(fd);
    default:
      return 0;
  }
}

static int wait_fd(int fd, short events, long *backoff_ns) {
  if (*backoff_ns > 0) {
    struct timespec dl;
    if (clock_gettime(CLOCK_MONOTONIC, &dl) == 0 && dl.tv_sec >= 0 &&
        dl.tv_nsec >= 0 && dl.tv_nsec < LEANSWE_NSEC_PER_SEC) {
      long nsec = dl.tv_nsec + *backoff_ns;
      if (nsec >= LEANSWE_NSEC_PER_SEC) {
        if (dl.tv_sec < (time_t)INT64_MAX) {
          dl.tv_sec += 1;
          dl.tv_nsec = nsec - LEANSWE_NSEC_PER_SEC;
        } else {
          dl.tv_nsec = LEANSWE_NSEC_PER_SEC - 1;
        }
      } else {
        dl.tv_nsec = nsec;
      }
      while (clock_nanosleep(CLOCK_MONOTONIC, TIMER_ABSTIME, &dl, NULL) == EINTR) {}
    }
  }
  struct pollfd pfd = { fd, events, 0 };
  int rc;
  do {
    pfd.revents = 0;
    rc = poll(&pfd, 1, -1);
  } while (rc < 0 && errno == EINTR);
  if (rc < 0) return errno != 0 ? errno : EIO;
  if (rc == 0) return EIO;
  if (pfd.revents & POLLNVAL) return EBADF;
  *backoff_ns = *backoff_ns == 0 ? LEANSWE_WAIT_INIT_NS
    : (*backoff_ns < LEANSWE_WAIT_CAP_NS / 2 ? *backoff_ns * 2 : LEANSWE_WAIT_CAP_NS);
  return 0;
}

LEAN_EXPORT lean_obj_res leanswe_stdio_read_stdin(b_lean_obj_arg max_obj) {
  size_t cap = LEANSWE_STDIO_READ_CAP;
  if (lean_is_scalar(max_obj)) {
    size_t req = lean_unbox(max_obj);
    if (req == 0) return mk_ok(lean_alloc_sarray(1, 0, 0));
    if (req < cap) cap = req;
  }
  if (atomic_load_explicit(&g_closed[STDIN_FILENO], memory_order_acquire)) return mk_closed();
  lean_obj_res buf_obj = lean_alloc_sarray(1, cap, cap);
  uint8_t *buf = lean_sarray_cptr(buf_obj);
  ssize_t got;
  long backoff_ns = 0;
  for (;;) {
    got = read(STDIN_FILENO, buf, cap);
    if (got >= 0) break;
    int err = errno;
    if (err == EINTR) continue;
    if (err == EAGAIN || err == EWOULDBLOCK) {
      int werr = wait_fd(STDIN_FILENO, POLLIN, &backoff_ns);
      if (werr == 0) continue;
      lean_dec_ref(buf_obj);
      return werr == EBADF ? mark_closed(STDIN_FILENO) : mk_io_err(werr);
    }
    lean_dec_ref(buf_obj);
    return is_closed_err(STDIN_FILENO, err) ? mark_closed(STDIN_FILENO) : mk_io_err(err);
  }
  size_t n = (size_t)got;
  if (n > cap) { lean_dec_ref(buf_obj); return mk_io_err(EIO); }
  if (n == cap) return mk_ok(buf_obj);
  lean_obj_res out = lean_alloc_sarray(1, n, n);
  if (n > 0) memcpy(lean_sarray_cptr(out), buf, n);
  lean_dec_ref(buf_obj);
  return mk_ok(out);
}

LEAN_EXPORT lean_obj_res leanswe_stdio_write_fd(uint8_t is_stderr, b_lean_obj_arg bytes_obj) {
  size_t len = lean_sarray_size(bytes_obj);
  if (len == 0) return mk_ok(lean_box(0));
  int fd = is_stderr ? STDERR_FILENO : STDOUT_FILENO;
  if (atomic_load_explicit(&g_closed[fd], memory_order_acquire)) return mk_closed();
  const uint8_t *buf = lean_sarray_cptr(bytes_obj);
  sigset_t ps, old;
  sigemptyset(&ps); sigaddset(&ps, SIGPIPE);
  int mrc = pthread_sigmask(SIG_BLOCK, &ps, &old);
  if (mrc != 0) return mk_io_err(mrc);
  int was_blocked = sigismember(&old, SIGPIPE) == 1, was_pending = 0;
  if (was_blocked) {
    sigset_t pend;
    was_pending = sigpending(&pend) != 0 || sigismember(&pend, SIGPIPE) == 1;
  }
  int err = 0, closed_err = 0, short_write = 0;
  size_t off = 0;
  long backoff_ns = 0;
  while (off < len) {
    size_t rem = len - off;
    size_t chunk = rem > (size_t)LEANSWE_STDIO_WRITE_CHUNK ? (size_t)LEANSWE_STDIO_WRITE_CHUNK : rem;
    ssize_t put = write(fd, buf + off, chunk);
    if (put < 0) {
      int e = errno;
      if (e == EINTR) continue;
      if (e == EAGAIN || e == EWOULDBLOCK) {
        int werr = wait_fd(fd, POLLOUT, &backoff_ns);
        if (werr == 0) continue;
        err = werr;
        closed_err = werr == EBADF;
        break;
      }
      err = e != 0 ? e : EIO;
      closed_err = is_closed_err(fd, e);
      break;
    }
    if (put == 0 || (size_t)put > chunk) { err = EIO; break; }
    if ((size_t)put < chunk) short_write = 1;
    off += (size_t)put;
    backoff_ns = 0;
  }
  int need_drain = err == EPIPE;
  if (!need_drain && short_write) {
    struct stat st;
    if (fstat(fd, &st) != 0 || S_ISFIFO(st.st_mode)) need_drain = 1;
  }
  if (need_drain && !was_pending) {
    struct timespec z = { 0, 0 };
    while (sigtimedwait(&ps, NULL, &z) < 0 && errno == EINTR) {}
  }
  if (!was_blocked) (void)pthread_sigmask(SIG_UNBLOCK, &ps, NULL);
  return err == 0 ? mk_ok(lean_box(0)) : (closed_err ? mark_closed(fd) : mk_io_err(err));
}
