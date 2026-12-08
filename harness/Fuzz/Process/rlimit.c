#define _XOPEN_SOURCE 700

#include <errno.h>
#include <lean/lean.h>
#include <limits.h>
#include <stdint.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

_Static_assert(sizeof(rlim_t) == sizeof(uint64_t) && (rlim_t)-1 > 0, "rlim_t must be unsigned 64-bit");
_Static_assert(sizeof(pid_t) == 4 && (pid_t)-1 < 0 && sizeof(id_t) >= sizeof(pid_t),
               "pid_t must be signed 32-bit and fit in id_t");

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
