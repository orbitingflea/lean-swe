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

#define NSEC_PER_SEC 1000000000ULL
#define MAX_PERIOD_NS (1ULL << 62)

extern ssize_t __real_getrandom(void *buf, size_t len, unsigned int flags);

static volatile sig_atomic_t g_hits;
static atomic_int g_stop, g_raw_getrandom;
static pthread_t g_thr, g_target;
static struct timespec g_iv;
static struct sigaction g_old_sa;
static sigset_t g_old_mask;
static int g_active;

static lean_obj_res mk_err(int err) {
  return lean_io_result_mk_error(lean_decode_io_error(err != 0 ? err : EIO, NULL));
}

/* Route getrandom(2) directly to SYS_getrandom when requested so glibc 2.41+ vDSO
 * userspace generation does not mask real kernel short reads under SIGALRM. */
ssize_t __wrap_getrandom(void *buf, size_t len, unsigned int flags) {
  if (atomic_load_explicit(&g_raw_getrandom, memory_order_acquire) &&
      pthread_equal(pthread_self(), g_target)) {
    return (ssize_t)syscall(SYS_getrandom, buf, len, flags);
  }
  return __real_getrandom(buf, len, flags);
}

static void on_alrm(int sig) {
  (void)sig;
  g_hits++;
}

static void *pump(void *arg) {
  (void)arg;
  /* Keep target thread's default timer slack intact while waking the pump on time. */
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
  if (g_active) return mk_err(EBUSY);
  if (period_ns == 0 || period_ns >= MAX_PERIOD_NS) return mk_err(EINVAL);
  sigset_t set, pend;
  sigemptyset(&set);
  sigaddset(&set, SIGALRM);
  int rc = pthread_sigmask(SIG_BLOCK, &set, &g_old_mask), sa_set = 0, thr_set = 0;
  if (rc != 0) return mk_err(rc);
  if (sigpending(&pend) != 0 || sigismember(&pend, SIGALRM) == 1) { rc = EBUSY; goto fail; }
  struct sigaction sa = { 0 };
  sa.sa_handler = on_alrm;
  sigemptyset(&sa.sa_mask);
  if (sigaction(SIGALRM, &sa, &g_old_sa) != 0) { rc = errno; goto fail; }
  sa_set = 1;
  g_hits = 0;
  g_iv.tv_sec = (time_t)(period_ns / NSEC_PER_SEC);
  g_iv.tv_nsec = (long)(period_ns % NSEC_PER_SEC);
  g_target = pthread_self();
  atomic_store_explicit(&g_stop, 0, memory_order_release);
  atomic_store_explicit(&g_raw_getrandom, raw_getrandom ? 1 : 0, memory_order_release);
  if ((rc = pthread_create(&g_thr, NULL, pump, NULL)) != 0) goto fail;
  thr_set = 1;
  if ((rc = pthread_sigmask(SIG_UNBLOCK, &set, NULL)) != 0) goto fail;
  g_active = 1;
  return lean_io_result_mk_ok(lean_box(0));
fail:
  atomic_store_explicit(&g_raw_getrandom, 0, memory_order_release);
  if (thr_set) {
    atomic_store_explicit(&g_stop, 1, memory_order_release);
    (void)pthread_join(g_thr, NULL);
    struct timespec z = { 0, 0 };
    while (sigtimedwait(&set, NULL, &z) < 0 && errno == EINTR) {}
  }
  if (sa_set) (void)sigaction(SIGALRM, &g_old_sa, NULL);
  (void)pthread_sigmask(SIG_SETMASK, &g_old_mask, NULL);
  return mk_err(rc);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_sig_stop(void) {
  if (!g_active) return mk_err(EINVAL);
  sigset_t set;
  sigemptyset(&set);
  sigaddset(&set, SIGALRM);
  atomic_store_explicit(&g_raw_getrandom, 0, memory_order_release);
  atomic_store_explicit(&g_stop, 1, memory_order_release);
  (void)pthread_sigmask(SIG_BLOCK, &set, NULL);
  (void)pthread_join(g_thr, NULL);
  struct timespec z = { 0, 0 };
  while (sigtimedwait(&set, NULL, &z) < 0 && errno == EINTR) {}
  (void)sigaction(SIGALRM, &g_old_sa, NULL);
  (void)pthread_sigmask(SIG_SETMASK, &g_old_mask, NULL);
  g_active = 0;
  uint32_t hits = g_hits > 0 ? (uint32_t)g_hits : 0u;
  return lean_io_result_mk_ok(lean_box_uint32(hits));
}
