#define _GNU_SOURCE

#include <errno.h>
#include <lean/lean.h>
#include <limits.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

_Static_assert(sizeof(rlim_t) == sizeof(uint64_t) && (rlim_t)-1 > 0, "rlim_t must be unsigned 64-bit");
_Static_assert(sizeof(pid_t) == 4 && (pid_t)-1 < 0 && sizeof(id_t) >= sizeof(pid_t),
               "pid_t must be signed 32-bit and fit in id_t");
_Static_assert(sizeof(sig_atomic_t) == 4 && (sig_atomic_t)-1 < 0,
               "sig_atomic_t must be signed 32-bit");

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

static volatile sig_atomic_t sig_hits[2] = {0, 0};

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

static void count_sig(int sig) {
  size_t idx = (sig == SIGPIPE) ? 0u : (sig == SIGUSR1) ? 1u : 2u;
  if (idx < 2u && sig_hits[idx] < (sig_atomic_t)INT32_MAX) {
    sig_hits[idx] = sig_hits[idx] + 1;
  }
}

static int sig_from_kind(uint32_t sig_kind, int *sig_out) {
  if (sig_kind == 0u) {
    *sig_out = SIGPIPE;
    return 1;
  }
  if (sig_kind == 1u) {
    *sig_out = SIGUSR1;
    return 1;
  }
  return 0;
}

static lean_obj_res mk_err(int err) {
  return lean_io_result_mk_error(lean_decode_io_error(err > 0 ? err : EIO, NULL));
}

static lean_obj_res mk_opt_u64(rlim_t v) {
  if (v == RLIM_INFINITY) return lean_box(0);
  lean_obj_res opt = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(opt, 0, lean_box_uint64((uint64_t)v));
  return opt;
}

static __attribute__((noinline)) void prefault_stack(void) {
  volatile uint8_t buf[65536];
  for (size_t i = 0; i < sizeof(buf); i += 4096) {
    buf[i] = 0;
  }
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_process_get_rlim_stack(void) {
  struct rlimit rl;
  if (getrlimit(RLIMIT_STACK, &rl) != 0) {
    int e = errno;
    return mk_err(e);
  }
  lean_obj_res cur = mk_opt_u64(rl.rlim_cur);
  lean_obj_res max = mk_opt_u64(rl.rlim_max);
  lean_obj_res pair = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(pair, 0, cur);
  lean_ctor_set(pair, 1, max);
  return lean_io_result_mk_ok(pair);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_process_set_rlim_stack_soft(b_lean_obj_arg soft_obj) {
  struct rlimit rl;
  if (getrlimit(RLIMIT_STACK, &rl) != 0) {
    int e = errno;
    return mk_err(e);
  }
  rlim_t want;
  if (lean_is_scalar(soft_obj)) {
    want = RLIM_INFINITY;
  } else {
    uint64_t u = lean_unbox_uint64(lean_ctor_get(soft_obj, 0));
    if (u == (uint64_t)RLIM_INFINITY) return mk_err(EINVAL);
    want = (rlim_t)u;
  }
  if (rl.rlim_max != RLIM_INFINITY && (want == RLIM_INFINITY || want > rl.rlim_max)) {
    return lean_io_result_mk_ok(lean_box(0));
  }
  if (want != RLIM_INFINITY &&
      (rl.rlim_cur == RLIM_INFINITY || want < rl.rlim_cur) &&
      (rl.rlim_cur == RLIM_INFINITY || rl.rlim_cur >= 262144)) {
    prefault_stack();
  }
  rl.rlim_cur = want;
  if (setrlimit(RLIMIT_STACK, &rl) == 0) {
    return lean_io_result_mk_ok(lean_box(1));
  }
  int e = errno;
  if (e == EPERM || e == EINVAL) return lean_io_result_mk_ok(lean_box(0));
  return mk_err(e);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_process_set_rlim_core_zero(void) {
  struct rlimit rl;
  if (getrlimit(RLIMIT_CORE, &rl) != 0) {
    int e = errno;
    return mk_err(e);
  }
  if (rl.rlim_cur == 0) return lean_io_result_mk_ok(lean_box(1));
  rl.rlim_cur = 0;
  if (setrlimit(RLIMIT_CORE, &rl) == 0) {
    return lean_io_result_mk_ok(lean_box(1));
  }
  int e = errno;
  if (e == EPERM || e == EINVAL) return lean_io_result_mk_ok(lean_box(0));
  return mk_err(e);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_process_get_ids(void) {
  pid_t pid = getpid();
  pid_t pgid = getpgrp();
  if (pid <= 0 || pgid < 0) return mk_err(EIO);
  lean_obj_res pair = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(pair, 0, lean_box_uint64((uint64_t)pid));
  lean_ctor_set(pair, 1, lean_box_uint64((uint64_t)pgid));
  return lean_io_result_mk_ok(pair);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_process_child_state(uint64_t pid_u64) {
  if (pid_u64 == 0 || pid_u64 > (uint64_t)INT32_MAX) return mk_err(EINVAL);
  siginfo_t si;
  int rc;
  do {
    memset(&si, 0, sizeof(si));
    rc = waitid(P_PID, (id_t)(pid_t)pid_u64, &si, WEXITED | WNOHANG | WNOWAIT);
  } while (rc < 0 && errno == EINTR);
  if (rc < 0) {
    int e = errno;
    if (e == ECHILD) return lean_io_result_mk_ok(lean_box(0));
    return mk_err(e);
  }
  if (rc == 0) {
    if (si.si_pid == 0) return lean_io_result_mk_ok(lean_box(1));
    if (si.si_pid > 0 && (uint64_t)si.si_pid == pid_u64) {
      return lean_io_result_mk_ok(lean_box(2));
    }
    return mk_err(EIO);
  }
  return mk_err(EIO);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_process_fifo_no_writer(uint32_t fd) {
  if (fd > (uint32_t)INT_MAX) return mk_err(EBADF);
  uint8_t byte = 0;
  ssize_t got;
  do {
    got = read((int)fd, &byte, 1);
  } while (got < 0 && errno == EINTR);
  if (got == 0) return lean_io_result_mk_ok(lean_box(1));
  if (got < 0) {
    int e = errno;
    if (e == EAGAIN || e == EWOULDBLOCK) return lean_io_result_mk_ok(lean_box(0));
    return mk_err(e);
  }
  return mk_err(EIO);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_process_set_sig(
    uint32_t sig_kind, uint32_t disp, uint32_t blocked, uint32_t pending) {
  int sig = 0;
  if (!sig_from_kind(sig_kind, &sig) || disp > 2u || blocked > 1u || pending > 1u ||
      (pending == 1u && blocked == 0u)) {
    return mk_err(EINVAL);
  }
  sigset_t set;
  if (sigemptyset(&set) != 0 || sigaddset(&set, sig) != 0) {
    int e = errno;
    return mk_err(e);
  }
  int pe = pthread_sigmask(SIG_BLOCK, &set, NULL);
  if (pe != 0) return mk_err(pe);
  struct timespec zero = {0, 0};
  for (;;) {
    int sr = sigtimedwait(&set, NULL, &zero);
    if (sr == sig) continue;
    int e = (sr == -1) ? errno : 0;
    if (sr == -1 && e == EINTR) continue;
    if (sr == -1 && e == EAGAIN) break;
    return mk_err(sr == -1 ? e : EIO);
  }
  struct sigaction sa;
  memset(&sa, 0, sizeof(sa));
  sigemptyset(&sa.sa_mask);
  if (disp == 0u) {
    sa.sa_handler = SIG_DFL;
  } else if (disp == 1u) {
    sa.sa_handler = SIG_IGN;
  } else {
    sa.sa_handler = count_sig;
  }
  if (sigaction(sig, &sa, NULL) != 0) {
    int e = errno;
    return mk_err(e);
  }
  sig_hits[sig_kind] = 0;
  if (pending == 1u) {
    pe = pthread_kill(pthread_self(), sig);
    if (pe != 0) return mk_err(pe);
  }
  if (blocked == 0u) {
    pe = pthread_sigmask(SIG_UNBLOCK, &set, NULL);
    if (pe != 0) return mk_err(pe);
  }
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_process_get_sig(uint32_t sig_kind) {
  int sig = 0;
  if (!sig_from_kind(sig_kind, &sig)) return mk_err(EINVAL);
  struct sigaction sa;
  memset(&sa, 0, sizeof(sa));
  if (sigaction(sig, NULL, &sa) != 0) {
    int e = errno;
    return mk_err(e);
  }
  uint32_t disp;
  if ((sa.sa_flags & SA_SIGINFO) != 0) {
    disp = 3u;
  } else if (sa.sa_handler == SIG_DFL) {
    disp = 0u;
  } else if (sa.sa_handler == SIG_IGN) {
    disp = 1u;
  } else if (sa.sa_handler == count_sig) {
    disp = 2u;
  } else {
    disp = 3u;
  }
  sigset_t cur;
  sigemptyset(&cur);
  int pe = pthread_sigmask(SIG_BLOCK, NULL, &cur);
  if (pe != 0) return mk_err(pe);
  int is_blk = sigismember(&cur, sig);
  if (is_blk < 0) {
    int e = errno;
    return mk_err(e);
  }
  sigset_t pnd;
  sigemptyset(&pnd);
  if (sigpending(&pnd) != 0) {
    int e = errno;
    return mk_err(e);
  }
  int is_pnd = sigismember(&pnd, sig);
  if (is_pnd < 0) {
    int e = errno;
    return mk_err(e);
  }
  sig_atomic_t hits = sig_hits[sig_kind];
  if (hits < 0) return mk_err(EIO);
  uint32_t state = disp | (is_blk ? 4u : 0u) | (is_pnd ? 8u : 0u);
  lean_obj_res pair = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(pair, 0, lean_box_uint32(state));
  lean_ctor_set(pair, 1, lean_box_uint32((uint32_t)hits));
  return lean_io_result_mk_ok(pair);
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
