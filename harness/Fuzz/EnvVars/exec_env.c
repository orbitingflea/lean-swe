#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <lean/lean.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

static lean_obj_res mk_err(int err) {
  return lean_io_result_mk_error(lean_decode_io_error(err != 0 ? err : EIO, NULL));
}

static void free_vec(char **vec, size_t n) {
  for (size_t i = 0; i < n; i++) free(vec[i]);
  free(vec);
}

static int has_nul_str(b_lean_obj_arg s, const char *cstr) {
  return lean_string_size(s) != strlen(cstr) + 1;
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_exec_env(
    b_lean_obj_arg exe_obj, b_lean_obj_arg seed_obj,
    b_lean_obj_arg idx_obj, b_lean_obj_arg env_obj) {
  const char *exe = lean_string_cstr(exe_obj);
  const char *seed_s = lean_string_cstr(seed_obj);
  const char *idx_s = lean_string_cstr(idx_obj);
  if (has_nul_str(exe_obj, exe) || has_nul_str(seed_obj, seed_s) || has_nul_str(idx_obj, idx_s)) {
    return mk_err(EINVAL);
  }
  size_t envc = lean_array_size(env_obj);
  char **envp = calloc(envc + 1, sizeof(char *));
  if (envp == NULL) return mk_err(ENOMEM);
  int err = 0;
  for (size_t i = 0; i < envc; i++) {
    b_lean_obj_arg entry = lean_array_get_core(env_obj, i);
    size_t n = lean_sarray_size(entry);
    const uint8_t *p = lean_sarray_cptr(entry);
    if (n > 0 && memchr(p, '\0', n) != NULL) { err = EINVAL; goto fail; }
    envp[i] = malloc(n + 1);
    if (envp[i] == NULL) { err = ENOMEM; goto fail; }
    if (n > 0) memcpy(envp[i], p, n);
    envp[i][n] = '\0';
  }
  char *argv[4] = { (char *)exe, (char *)seed_s, (char *)idx_s, NULL };
  pid_t pid = fork();
  if (pid < 0) { err = errno; goto fail; }
  if (pid == 0) {
    execve(exe, argv, envp);
    _exit(127);
  }
  int status = 0;
  while (waitpid(pid, &status, 0) < 0) {
    if (errno != EINTR) { err = errno; goto fail; }
  }
  free_vec(envp, envc);
  uint32_t code = WIFEXITED(status) ? (uint32_t)WEXITSTATUS(status)
                : WIFSIGNALED(status) ? (uint32_t)(128 + WTERMSIG(status)) : 255u;
  return lean_io_result_mk_ok(lean_box_uint32(code));
fail:
  free_vec(envp, envc);
  return mk_err(err);
}
