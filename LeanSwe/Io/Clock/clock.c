#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <lean/lean.h>
#include <stdint.h>
#include <time.h>

#define NSEC_PER_SEC 1000000000L
#define SLEEP_NANOS_LIMIT (1ULL << 62)

_Static_assert(sizeof(time_t) == sizeof(int64_t) && (time_t)-1 < 0, "64-bit signed time_t");

static lean_obj_res mk_err(int err) {
  return lean_io_result_mk_error(lean_decode_io_error(err != 0 ? err : EIO, NULL));
}

LEAN_EXPORT lean_obj_res leanswe_clock_now(uint8_t mono) {
  struct timespec ts;
  if (clock_gettime(mono ? CLOCK_MONOTONIC : CLOCK_REALTIME, &ts) != 0) {
    lean_internal_panic("leanswe_clock_now: clock_gettime failed");
  }
  if ((mono && ts.tv_sec < 0) || ts.tv_nsec < 0 || ts.tv_nsec >= NSEC_PER_SEC) {
    lean_internal_panic("leanswe_clock_now: invalid timespec");
  }
  lean_obj_res sec = lean_int64_to_int((int64_t)ts.tv_sec);
  lean_obj_res scale = lean_int64_to_int((int64_t)NSEC_PER_SEC);
  lean_obj_res prod = lean_int_mul(sec, scale);
  lean_obj_res nsec = lean_int64_to_int((int64_t)ts.tv_nsec);
  lean_obj_res total = lean_int_add(prod, nsec);
  lean_dec(sec);
  lean_dec(scale);
  lean_dec(prod);
  lean_dec(nsec);
  return total;
}

LEAN_EXPORT lean_obj_res leanswe_clock_sleep(uint64_t nanos) {
  if (nanos >= SLEEP_NANOS_LIMIT) return mk_err(EINVAL);
  if (nanos == 0) return lean_io_result_mk_ok(lean_box(0));
  struct timespec deadline;
  if (clock_gettime(CLOCK_MONOTONIC, &deadline) != 0) return mk_err(errno);
  if (deadline.tv_sec < 0 || deadline.tv_nsec < 0 || deadline.tv_nsec >= NSEC_PER_SEC) {
    return mk_err(EIO);
  }
  int64_t dsec = (int64_t)(nanos / (uint64_t)NSEC_PER_SEC);
  long nsec = deadline.tv_nsec + (long)(nanos % (uint64_t)NSEC_PER_SEC);
  if (nsec >= NSEC_PER_SEC) {
    nsec -= NSEC_PER_SEC;
    dsec += 1;
  }
  if ((int64_t)deadline.tv_sec > INT64_MAX - dsec) return mk_err(EOVERFLOW);
  deadline.tv_sec = (time_t)((int64_t)deadline.tv_sec + dsec);
  deadline.tv_nsec = nsec;
  int rc;
  while ((rc = clock_nanosleep(CLOCK_MONOTONIC, TIMER_ABSTIME, &deadline, NULL)) == EINTR) {}
  return rc == 0 ? lean_io_result_mk_ok(lean_box(0)) : mk_err(rc);
}
