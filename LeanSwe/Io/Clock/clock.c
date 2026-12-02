#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <lean/lean.h>
#include <stdint.h>
#include <time.h>

#define NSEC_PER_SEC 1000000000L

_Static_assert(sizeof(time_t) == sizeof(int64_t) && (time_t)-1 < 0, "64-bit signed time_t");

static lean_obj_res mk_err(int err) {
  return lean_io_result_mk_error(lean_decode_io_error(err != 0 ? err : EIO, NULL));
}

LEAN_EXPORT lean_obj_res leanswe_clock_now(uint8_t mono) {
  struct timespec ts;
  if (clock_gettime(mono ? CLOCK_MONOTONIC : CLOCK_REALTIME, &ts) != 0) return mk_err(errno);
  if ((mono && ts.tv_sec < 0) || ts.tv_nsec < 0 || ts.tv_nsec >= NSEC_PER_SEC) {
    return mk_err(EINVAL);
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
  return lean_io_result_mk_ok(total);
}

LEAN_EXPORT lean_obj_res leanswe_clock_sleep(uint64_t nanos) {
  uint64_t base = (uint64_t)NSEC_PER_SEC;
  struct timespec req = { (time_t)(nanos / base), (long)(nanos % base) };
  struct timespec rem = { 0, 0 };
  int rc;
  while ((rc = clock_nanosleep(CLOCK_MONOTONIC, 0, &req, &rem)) == EINTR) {
    req = rem;
    rem = (struct timespec){ 0, 0 };
  }
  return rc == 0 ? lean_io_result_mk_ok(lean_box(0)) : mk_err(rc);
}
