#define _XOPEN_SOURCE 700

#include <errno.h>
#include <lean/lean.h>
#include <stdint.h>
#include <sys/resource.h>
#include <unistd.h>

_Static_assert(sizeof(rlim_t) == sizeof(uint64_t) && (rlim_t)-1 > 0, "rlim_t must be unsigned 64-bit");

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

LEAN_EXPORT lean_obj_res leanswe_fuzz_process_get_ids(void) {
  pid_t pid = getpid();
  pid_t pgid = getpgrp();
  if (pid <= 0 || pgid < 0) return mk_err(EIO);
  lean_obj_res pair = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(pair, 0, lean_box_uint64((uint64_t)pid));
  lean_ctor_set(pair, 1, lean_box_uint64((uint64_t)pgid));
  return lean_io_result_mk_ok(pair);
}
