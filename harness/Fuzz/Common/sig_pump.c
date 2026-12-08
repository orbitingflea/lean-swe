#define _GNU_SOURCE
#include <errno.h>
#include <lean/lean.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <sys/types.h>
#include <time.h>
#include <unistd.h>

#define PERIOD_NS_LIMIT 10000000ULL

_Static_assert(PERIOD_NS_LIMIT < 1000000000ULL, "PERIOD_NS_LIMIT must fit in tv_nsec");
_Static_assert(SIG_ATOMIC_MAX > 0 && (uintmax_t)SIG_ATOMIC_MAX <= UINT32_MAX,
               "SIG_ATOMIC_MAX must fit in uint32_t");

extern ssize_t __real_getrandom(void *buf, size_t len, unsigned int flags);

static pthread_mutex_t g_mu = PTHREAD_MUTEX_INITIALIZER;
static volatile sig_atomic_t g_hits;
static atomic_int g_stop;
static pthread_t g_thr, g_target;
static struct timespec g_iv;
static struct sigaction g_old_sa;
static sigset_t g_old_mask;
static int g_active;

static _Thread_local int tls_raw_getrandom;
static _Thread_local int tls_eintr_active;
static _Thread_local uint32_t tls_inject_eintr;

static lean_obj_res mk_err(int err) {
  return lean_io_result_mk_error(lean_decode_io_error(err != 0 ? err : EIO, NULL));
}

/* Route getrandom(2) directly to SYS_getrandom when requested so glibc 2.41+ vDSO
 * userspace generation does not mask real kernel short reads under SIGALRM. */
ssize_t __wrap_getrandom(void *buf, size_t len, unsigned int flags) {
  if (tls_eintr_active && tls_inject_eintr > 0) {
    tls_inject_eintr--;
    errno = EINTR;
    return -1;
  }
  if (tls_raw_getrandom) {
    return (ssize_t)syscall(SYS_getrandom, buf, len, flags);
  }
  return __real_getrandom(buf, len, flags);
}

static void on_alrm(int sig) {
  (void)sig;
  if (g_hits < SIG_ATOMIC_MAX) g_hits++;
}

static void *pump(void *arg) {
  (void)arg;
  (void)prctl(PR_SET_TIMERSLACK, 1UL, 0UL, 0UL, 0UL);
  while (!atomic_load_explicit(&g_stop, memory_order_relaxed)) {
    nanosleep(&g_iv, NULL);
    if (!atomic_load_explicit(&g_stop, memory_order_relaxed)) {
      (void)pthread_kill(g_target, SIGALRM);
    }
  }
  return NULL;
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_sig_start(uint64_t period_ns, uint8_t raw_getrandom) {
  if (period_ns == 0 || period_ns >= PERIOD_NS_LIMIT) return mk_err(EINVAL);
  int lrc = pthread_mutex_lock(&g_mu);
  if (lrc != 0) return mk_err(lrc);
  if (g_active) {
    (void)pthread_mutex_unlock(&g_mu);
    return mk_err(EBUSY);
  }
  sigset_t set, pend;
  sigemptyset(&set);
  sigaddset(&set, SIGALRM);
  int rc = pthread_sigmask(SIG_BLOCK, &set, &g_old_mask), sa_set = 0, thr_set = 0;
  if (rc != 0) {
    (void)pthread_mutex_unlock(&g_mu);
    return mk_err(rc);
  }
  if (sigpending(&pend) != 0) { rc = errno; goto fail; }
  int pending = sigismember(&pend, SIGALRM);
  if (pending < 0) { rc = errno; goto fail; }
  if (pending == 1) { rc = EBUSY; goto fail; }
  struct sigaction sa = { 0 };
  sa.sa_handler = on_alrm;
  sigemptyset(&sa.sa_mask);
  if (sigaction(SIGALRM, &sa, &g_old_sa) != 0) { rc = errno; goto fail; }
  sa_set = 1;
  g_hits = 0;
  g_iv.tv_sec = 0;
  g_iv.tv_nsec = (long)period_ns;
  g_target = pthread_self();
  atomic_store_explicit(&g_stop, 0, memory_order_release);
  tls_raw_getrandom = raw_getrandom ? 1 : 0;
  if ((rc = pthread_create(&g_thr, NULL, pump, NULL)) != 0) goto fail;
  thr_set = 1;
  if ((rc = pthread_sigmask(SIG_UNBLOCK, &set, NULL)) != 0) goto fail;
  g_active = 1;
  (void)pthread_mutex_unlock(&g_mu);
  return lean_io_result_mk_ok(lean_box(0));
fail:
  tls_raw_getrandom = 0;
  if (thr_set) {
    atomic_store_explicit(&g_stop, 1, memory_order_release);
    (void)pthread_join(g_thr, NULL);
    struct timespec z = { 0, 0 };
    while (sigtimedwait(&set, NULL, &z) < 0 && errno == EINTR) {}
  }
  if (sa_set) (void)sigaction(SIGALRM, &g_old_sa, NULL);
  (void)pthread_sigmask(SIG_SETMASK, &g_old_mask, NULL);
  (void)pthread_mutex_unlock(&g_mu);
  return mk_err(rc);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_sig_stop(void) {
  int lrc = pthread_mutex_lock(&g_mu);
  if (lrc != 0) return mk_err(lrc);
  if (!g_active) {
    (void)pthread_mutex_unlock(&g_mu);
    return mk_err(EINVAL);
  }
  if (!pthread_equal(pthread_self(), g_target)) {
    (void)pthread_mutex_unlock(&g_mu);
    return mk_err(EPERM);
  }
  sigset_t set;
  sigemptyset(&set);
  sigaddset(&set, SIGALRM);
  tls_raw_getrandom = 0;
  atomic_store_explicit(&g_stop, 1, memory_order_release);
  int mask_rc = pthread_sigmask(SIG_BLOCK, &set, NULL);
  (void)pthread_join(g_thr, NULL);
  if (mask_rc == 0) {
    struct timespec z = { 0, 0 };
    while (sigtimedwait(&set, NULL, &z) < 0 && errno == EINTR) {}
  }
  (void)sigaction(SIGALRM, &g_old_sa, NULL);
  (void)pthread_sigmask(SIG_SETMASK, &g_old_mask, NULL);
  uint32_t hits = g_hits > 0 ? (uint32_t)g_hits : 0u;
  g_active = 0;
  (void)pthread_mutex_unlock(&g_mu);
  return lean_io_result_mk_ok(lean_box_uint32(hits));
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_sig_start_eintr(uint32_t count) {
  if (tls_eintr_active) return mk_err(EBUSY);
  tls_eintr_active = 1;
  tls_inject_eintr = count;
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_sig_stop_eintr(void) {
  if (!tls_eintr_active) return mk_err(EINVAL);
  uint32_t rem = tls_inject_eintr;
  tls_inject_eintr = 0;
  tls_eintr_active = 0;
  return lean_io_result_mk_ok(lean_box_uint32(rem));
}
