#define _GNU_SOURCE

#include <errno.h>
#include <lean/lean.h>
#include <poll.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <sys/types.h>
#include <time.h>

extern int __real_ppoll(struct pollfd *fds, nfds_t nfds,
                        const struct timespec *tmo, const sigset_t *sigmask);
#ifdef __GLIBC__
extern int __real___ppoll_chk(struct pollfd *fds, nfds_t nfds,
                              const struct timespec *tmo, const sigset_t *sigmask,
                              size_t fdslen);
#endif
extern ssize_t __real_write(int fd, const void *buf, size_t count);

static _Thread_local int tls_epipe_armed;
static _Thread_local uint32_t tls_epipe_hits;

static void rewrite_ppoll_revents(struct pollfd *fds, nfds_t nfds, int rc) {
  if (rc <= 0 || fds == NULL) return;
  for (nfds_t i = 0; i < nfds; i++) {
    if (fds[i].events == POLLOUT &&
        (fds[i].revents & POLLNVAL) == 0 &&
        (fds[i].revents & (POLLERR | POLLHUP)) != 0) {
      unsigned rev = (unsigned)(unsigned short)fds[i].revents;
      fds[i].revents = (short)((rev & ~(unsigned)(POLLERR | POLLHUP)) | (unsigned)POLLOUT);
    }
  }
}

int __wrap_ppoll(struct pollfd *fds, nfds_t nfds,
                 const struct timespec *tmo, const sigset_t *sigmask) {
  if (!tls_epipe_armed) {
    return __real_ppoll(fds, nfds, tmo, sigmask);
  }
  int rc = __real_ppoll(fds, nfds, tmo, sigmask);
  rewrite_ppoll_revents(fds, nfds, rc);
  return rc;
}

#ifdef __GLIBC__
int __wrap___ppoll_chk(struct pollfd *fds, nfds_t nfds,
                       const struct timespec *tmo, const sigset_t *sigmask,
                       size_t fdslen) {
  if (!tls_epipe_armed) {
    return __real___ppoll_chk(fds, nfds, tmo, sigmask, fdslen);
  }
  int rc = __real___ppoll_chk(fds, nfds, tmo, sigmask, fdslen);
  rewrite_ppoll_revents(fds, nfds, rc);
  return rc;
}
#endif

ssize_t __wrap_write(int fd, const void *buf, size_t count) {
  if (!tls_epipe_armed) {
    return __real_write(fd, buf, count);
  }
  ssize_t rc = __real_write(fd, buf, count);
  if (rc < 0) {
    int saved = errno;
    if (saved == EPIPE && tls_epipe_hits < UINT32_MAX) {
      tls_epipe_hits++;
    }
    errno = saved;
  }
  return rc;
}

static lean_obj_res mk_err(int err) {
  return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_process_start_epipe_trap(void) {
  if (tls_epipe_armed) return mk_err(EBUSY);
  tls_epipe_hits = 0;
  tls_epipe_armed = 1;
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_process_stop_epipe_trap(void) {
  if (!tls_epipe_armed) return mk_err(EINVAL);
  uint32_t hits = tls_epipe_hits;
  tls_epipe_hits = 0;
  tls_epipe_armed = 0;
  return lean_io_result_mk_ok(lean_box_uint32(hits));
}
