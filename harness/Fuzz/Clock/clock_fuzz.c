#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <lean/lean.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <time.h>

static volatile sig_atomic_t g_hits;
static atomic_int g_stop;
static pthread_t g_thr, g_target;
static struct sigaction g_old_sa;
static sigset_t g_old_mask;
static int g_active;

static lean_obj_res mk_err(int err) {
  return lean_io_result_mk_error(lean_decode_io_error(err != 0 ? err : EIO, NULL));
}

static void on_alrm(int sig) {
  (void)sig;
  g_hits++;
}

static void *pump(void *arg) {
  (void)arg;
  struct timespec iv = { 0, 50000L };
  while (!atomic_load_explicit(&g_stop, memory_order_relaxed)) {
    nanosleep(&iv, NULL);
    if (!atomic_load_explicit(&g_stop, memory_order_relaxed)) {
      (void)pthread_kill(g_target, SIGALRM);
    }
  }
  return NULL;
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_clock_alrm_start(void) {
  if (g_active) return mk_err(EBUSY);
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
  atomic_store(&g_stop, 0);
  g_target = pthread_self();
  if ((rc = pthread_create(&g_thr, NULL, pump, NULL)) != 0) goto fail;
  thr_set = 1;
  if ((rc = pthread_sigmask(SIG_UNBLOCK, &set, NULL)) != 0) goto fail;
  g_active = 1;
  return lean_io_result_mk_ok(lean_box(0));
fail:
  if (thr_set) {
    atomic_store(&g_stop, 1);
    (void)pthread_join(g_thr, NULL);
    struct timespec z = { 0, 0 };
    while (sigtimedwait(&set, NULL, &z) < 0 && errno == EINTR) {}
  }
  if (sa_set) (void)sigaction(SIGALRM, &g_old_sa, NULL);
  (void)pthread_sigmask(SIG_SETMASK, &g_old_mask, NULL);
  return mk_err(rc);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_clock_alrm_stop(void) {
  if (!g_active) return mk_err(EINVAL);
  sigset_t set;
  sigemptyset(&set);
  sigaddset(&set, SIGALRM);
  atomic_store(&g_stop, 1);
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
