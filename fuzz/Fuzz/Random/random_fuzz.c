#define _GNU_SOURCE
#include <errno.h>
#include <lean/lean.h>
#include <stddef.h>
#include <stdint.h>
#include <sys/syscall.h>
#include <sys/types.h>
#include <unistd.h>

extern ssize_t __real_getrandom(void *buf, size_t len, unsigned int flags);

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

LEAN_EXPORT lean_obj_res leanswe_fuzz_random_start_raw(void) {
  if (tls_raw_getrandom) return mk_err(EBUSY);
  tls_raw_getrandom = 1;
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_random_stop_raw(void) {
  if (!tls_raw_getrandom) return mk_err(EINVAL);
  tls_raw_getrandom = 0;
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_random_start_eintr(uint32_t count) {
  if (tls_eintr_active) return mk_err(EBUSY);
  tls_eintr_active = 1;
  tls_inject_eintr = count;
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_random_stop_eintr(void) {
  if (!tls_eintr_active) return mk_err(EINVAL);
  uint32_t rem = tls_inject_eintr;
  tls_inject_eintr = 0;
  tls_eintr_active = 0;
  return lean_io_result_mk_ok(lean_box_uint32(rem));
}
