#define _GNU_SOURCE

#include <errno.h>
#include <fcntl.h>
#include <lean/lean.h>
#include <limits.h>
#include <poll.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/syscall.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

extern char **environ;

#define PROC_PATH_LIMIT 4096u
#define PROC_SEG_LIMIT 255u
#define PROC_READ_CHUNK 8192u
#define PROC_READ_BURST 8u
#define PROC_PPOLL_SLICE_SEC ((time_t)1000000)

enum proc_err {
  PROC_INVALID_INPUT = 0,
  PROC_NOT_FOUND = 1,
  PROC_PERMISSION_DENIED = 2,
  PROC_NOT_DIR = 3,
  PROC_NOT_EXECUTABLE = 4,
  PROC_SYMLINK_LOOP = 5,
  PROC_OUTPUT_TOO_LARGE = 6,
  PROC_TIMED_OUT = 7,
};

enum child_stage {
  STAGE_SETUP = 1,
  STAGE_CHDIR = 2,
  STAGE_EXEC = 3,
};

struct child_err {
  int32_t stage;
  int32_t err;
};

_Static_assert(sizeof(struct child_err) == 8, "child_err must be 8 bytes");
_Static_assert(sizeof(size_t) == sizeof(uint64_t) && SIZE_MAX == UINT64_MAX,
               "size_t must be 64-bit");
_Static_assert(sizeof(time_t) == sizeof(int64_t) && (time_t)-1 < 0,
               "time_t must be signed 64-bit");

static int pos_errno(int e) {
  return e > 0 ? e : EIO;
}

static int mono_now(struct timespec *ts) {
  if (clock_gettime(CLOCK_MONOTONIC, ts) != 0) return pos_errno(errno);
  if (ts->tv_sec < 0 || ts->tv_nsec < 0 || ts->tv_nsec >= 1000000000L) return EIO;
  return 0;
}

static int add_ms_deadline(struct timespec start, uint64_t ms, struct timespec *out) {
  uint64_t add_sec = ms / 1000u;
  long add_nsec = (long)((ms % 1000u) * 1000000u);
  long nsec = start.tv_nsec + add_nsec;
  uint64_t carry = 0;
  if (nsec >= 1000000000L) {
    nsec -= 1000000000L;
    carry = 1;
  }
  if (add_sec + carry > (uint64_t)INT64_MAX - (uint64_t)start.tv_sec) return 0;
  out->tv_sec = (time_t)((uint64_t)start.tv_sec + add_sec + carry);
  out->tv_nsec = nsec;
  return 1;
}

static int remaining_ppoll(struct timespec dl, struct timespec *tmo, int *expired) {
  struct timespec now;
  int err = mono_now(&now);
  if (err != 0) return err;
  if (now.tv_sec > dl.tv_sec || (now.tv_sec == dl.tv_sec && now.tv_nsec >= dl.tv_nsec)) {
    *expired = 1;
    return 0;
  }
  time_t sec = dl.tv_sec - now.tv_sec;
  long nsec = dl.tv_nsec - now.tv_nsec;
  if (nsec < 0) {
    sec -= 1;
    nsec += 1000000000L;
  }
  if (sec >= PROC_PPOLL_SLICE_SEC) {
    sec = PROC_PPOLL_SLICE_SEC;
    nsec = 0;
  }
  tmo->tv_sec = sec;
  tmo->tv_nsec = nsec;
  *expired = 0;
  return 0;
}

static lean_obj_res mk_io_err(int err) {
  return lean_io_result_mk_error(lean_decode_io_error(pos_errno(err), NULL));
}

static lean_obj_res mk_proc_err(enum proc_err tag) {
  lean_obj_res r = lean_alloc_ctor(0, 1, 0);
  lean_ctor_set(r, 0, lean_box((size_t)tag));
  return lean_io_result_mk_ok(r);
}

static lean_obj_res mk_ok(lean_obj_res val) {
  lean_obj_res r = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(r, 0, val);
  return lean_io_result_mk_ok(r);
}

static lean_obj_res copy_bytes(const void *src, size_t len) {
  lean_obj_res arr = lean_alloc_sarray(1, len, len);
  if (len > 0) memcpy(lean_sarray_cptr(arr), src, len);
  return arr;
}

static void close_fd(int *fd) {
  if (*fd >= 0) {
    (void)close(*fd);
    *fd = -1;
  }
}

static int has_byte(const uint8_t *p, size_t len, int ch) {
  return len > 0 && memchr(p, ch, len) != NULL;
}

static int validate_abs_path(b_lean_obj_arg path_obj, char out[PROC_PATH_LIMIT]) {
  size_t len = lean_sarray_size(path_obj);
  if (len == 0 || len >= PROC_PATH_LIMIT) return 0;
  const uint8_t *p = lean_sarray_cptr(path_obj);
  if (p[0] != '/') return 0;
  if (len == 1) {
    out[0] = '/';
    out[1] = '\0';
    return 1;
  }
  if (p[len - 1] == '/') return 0;
  size_t i = 1;
  while (i < len) {
    size_t start = i;
    while (i < len && p[i] != '/') {
      if (p[i] == 0) return 0;
      i++;
    }
    size_t slen = i - start;
    if (slen == 0 || slen > PROC_SEG_LIMIT) return 0;
    if (slen == 1 && p[start] == '.') return 0;
    if (slen == 2 && p[start] == '.' && p[start + 1] == '.') return 0;
    if (i < len) i++;
  }
  memcpy(out, p, len);
  out[len] = '\0';
  return 1;
}

static int validate_args(b_lean_obj_arg args_obj) {
  size_t argc = lean_array_size(args_obj);
  for (size_t i = 0; i < argc; i++) {
    b_lean_obj_arg arg = lean_array_get_core(args_obj, i);
    if (has_byte(lean_sarray_cptr(arg), lean_sarray_size(arg), '\0')) return 0;
  }
  return 1;
}

static int validate_env(b_lean_obj_arg env_arr) {
  size_t envc = lean_array_size(env_arr);
  for (size_t i = 0; i < envc; i++) {
    b_lean_obj_arg pair = lean_array_get_core(env_arr, i);
    b_lean_obj_arg k = lean_ctor_get(pair, 0);
    b_lean_obj_arg v = lean_ctor_get(pair, 1);
    size_t klen = lean_sarray_size(k);
    size_t vlen = lean_sarray_size(v);
    if (klen == 0) return 0;
    const uint8_t *kp = lean_sarray_cptr(k);
    const uint8_t *vp = lean_sarray_cptr(v);
    if (has_byte(kp, klen, '\0') || has_byte(kp, klen, '=')) return 0;
    if (has_byte(vp, vlen, '\0')) return 0;
  }
  return 1;
}

static int set_nonblock(int fd) {
  int fl = fcntl(fd, F_GETFL, 0);
  if (fl < 0) return pos_errno(errno);
  if (fcntl(fd, F_SETFL, fl | O_NONBLOCK) < 0) return pos_errno(errno);
  return 0;
}

_Noreturn static void report_and_exit(int fd, int32_t stage, int err) {
  struct child_err ce;
  ce.stage = stage;
  ce.err = pos_errno(err);
  const uint8_t *p = (const uint8_t *)&ce;
  size_t off = 0;
  while (off < sizeof(ce)) {
    ssize_t put = write(fd, p + off, sizeof(ce) - off);
    if (put < 0) {
      if (errno == EINTR) continue;
      break;
    }
    if (put == 0 || (size_t)put > sizeof(ce) - off) break;
    off += (size_t)put;
  }
  _exit(127);
}

static int append_buf(uint8_t **buf, size_t *len, size_t *cap,
                      const uint8_t *src, size_t n, size_t cap_limit) {
  if (n == 0) return 0;
  if (n > SIZE_MAX - *len) return ENOMEM;
  size_t need = *len + n;
  if (need > cap_limit) return ENOMEM;
  if (need > *cap) {
    size_t next_cap = *cap == 0 ? PROC_READ_CHUNK : *cap;
    while (next_cap < need) {
      if (next_cap > SIZE_MAX / 2) {
        next_cap = need;
        break;
      }
      next_cap *= 2;
    }
    if (next_cap > cap_limit) next_cap = cap_limit;
    uint8_t *next = realloc(*buf, next_cap);
    if (next == NULL) return ENOMEM;
    *buf = next;
    *cap = next_cap;
  }
  memcpy(*buf + *len, src, n);
  *len += n;
  return 0;
}

static int drain_stream(int *fd, uint8_t **buf, size_t *len, size_t *cap,
                        int has_max_out, size_t max_out, size_t other_len,
                        int *too_large) {
  uint8_t tmp[PROC_READ_CHUNK];
  unsigned reads = 0;
  while (reads < PROC_READ_BURST) {
    ssize_t got = read(*fd, tmp, sizeof(tmp));
    if (got < 0) {
      int e = errno;
      if (e == EINTR) continue;
      if (e == EAGAIN || e == EWOULDBLOCK) return 0;
      return pos_errno(e);
    }
    if (got == 0) {
      close_fd(fd);
      return 0;
    }
    if ((size_t)got > sizeof(tmp)) return EIO;
    size_t stream_limit = SIZE_MAX;
    if (has_max_out) {
      if (other_len > max_out || *len > max_out - other_len) {
        *too_large = 1;
        return 0;
      }
      stream_limit = max_out - other_len;
      if ((size_t)got > stream_limit - *len) {
        *too_large = 1;
        return 0;
      }
    }
    int aerr = append_buf(buf, len, cap, tmp, (size_t)got, stream_limit);
    if (aerr != 0) return aerr;
    reads++;
  }
  return 0;
}

static int drain_exec(int *fd, uint8_t buf[sizeof(struct child_err) + 1], size_t *len) {
  const size_t cap = sizeof(struct child_err) + 1;
  size_t reads = 0;
  while (reads < cap) {
    size_t avail = cap - *len;
    if (avail == 0) return EIO;
    ssize_t got = read(*fd, buf + *len, avail);
    if (got < 0) {
      int e = errno;
      if (e == EINTR) continue;
      if (e == EAGAIN || e == EWOULDBLOCK) return 0;
      return pos_errno(e);
    }
    if (got == 0) {
      close_fd(fd);
      return 0;
    }
    if ((size_t)got > avail) return EIO;
    *len += (size_t)got;
    if (*len > sizeof(struct child_err)) return EIO;
    reads++;
  }
  return 0;
}

static lean_obj_res map_child_err(int32_t stage, int32_t err) {
  switch (stage) {
    case STAGE_SETUP:
      return mk_io_err(err);
    case STAGE_CHDIR:
      switch (err) {
        case ENAMETOOLONG: return mk_proc_err(PROC_INVALID_INPUT);
        case ENOENT: return mk_proc_err(PROC_NOT_FOUND);
        case EACCES: return mk_proc_err(PROC_PERMISSION_DENIED);
        case ENOTDIR: return mk_proc_err(PROC_NOT_DIR);
        case ELOOP: return mk_proc_err(PROC_SYMLINK_LOOP);
        default: return mk_io_err(err);
      }
    case STAGE_EXEC:
      switch (err) {
        case E2BIG:
        case ENAMETOOLONG: return mk_proc_err(PROC_INVALID_INPUT);
        case ENOENT: return mk_proc_err(PROC_NOT_FOUND);
        case EACCES:
        case EISDIR: return mk_proc_err(PROC_PERMISSION_DENIED);
        case ENOTDIR: return mk_proc_err(PROC_NOT_DIR);
        case ENOEXEC:
        case EINVAL:
        case ELIBBAD: return mk_proc_err(PROC_NOT_EXECUTABLE);
        case ELOOP: return mk_proc_err(PROC_SYMLINK_LOOP);
        default: return mk_io_err(err);
      }
    default:
      return mk_io_err(EIO);
  }
}

static int build_argv(char *prog_buf, b_lean_obj_arg args_obj, char ***argv_out, char **blob_out) {
  size_t argc = lean_array_size(args_obj);
  if (argc > (SIZE_MAX / sizeof(char *)) - 2) return ENOMEM;
  size_t total = 0;
  for (size_t i = 0; i < argc; i++) {
    size_t alen = lean_sarray_size(lean_array_get_core(args_obj, i));
    if (alen == SIZE_MAX || alen + 1 > SIZE_MAX - total) return ENOMEM;
    total += alen + 1;
  }
  char **argv = malloc((argc + 2) * sizeof(char *));
  if (argv == NULL) return ENOMEM;
  char *blob = NULL;
  if (argc > 0) {
    blob = malloc(total);
    if (blob == NULL) {
      free(argv);
      return ENOMEM;
    }
  }
  argv[0] = prog_buf;
  size_t off = 0;
  for (size_t i = 0; i < argc; i++) {
    b_lean_obj_arg arg = lean_array_get_core(args_obj, i);
    size_t alen = lean_sarray_size(arg);
    if (alen > 0) memcpy(blob + off, lean_sarray_cptr(arg), alen);
    blob[off + alen] = '\0';
    argv[i + 1] = blob + off;
    off += alen + 1;
  }
  argv[argc + 1] = NULL;
  *argv_out = argv;
  *blob_out = blob;
  return 0;
}

static int build_envp(b_lean_obj_arg env_obj, char ***envp_out, char **blob_out) {
  if (!lean_is_scalar(env_obj)) {
    b_lean_obj_arg env_arr = lean_ctor_get(env_obj, 0);
    size_t envc = lean_array_size(env_arr);
    if (envc > (SIZE_MAX / sizeof(char *)) - 1) return ENOMEM;
    size_t total = 0;
    for (size_t i = 0; i < envc; i++) {
      b_lean_obj_arg pair = lean_array_get_core(env_arr, i);
      size_t klen = lean_sarray_size(lean_ctor_get(pair, 0));
      size_t vlen = lean_sarray_size(lean_ctor_get(pair, 1));
      if (klen > SIZE_MAX - 2 || klen + 2 > SIZE_MAX - total) return ENOMEM;
      size_t step = klen + 2;
      if (vlen > SIZE_MAX - total - step) return ENOMEM;
      total += step + vlen;
    }
    char **envp = malloc((envc + 1) * sizeof(char *));
    if (envp == NULL) return ENOMEM;
    char *blob = NULL;
    if (envc > 0) {
      blob = malloc(total);
      if (blob == NULL) {
        free(envp);
        return ENOMEM;
      }
    }
    size_t off = 0;
    for (size_t i = 0; i < envc; i++) {
      b_lean_obj_arg pair = lean_array_get_core(env_arr, i);
      b_lean_obj_arg k = lean_ctor_get(pair, 0);
      b_lean_obj_arg v = lean_ctor_get(pair, 1);
      size_t klen = lean_sarray_size(k);
      size_t vlen = lean_sarray_size(v);
      envp[i] = blob + off;
      if (klen > 0) memcpy(blob + off, lean_sarray_cptr(k), klen);
      off += klen;
      blob[off++] = '=';
      if (vlen > 0) memcpy(blob + off, lean_sarray_cptr(v), vlen);
      off += vlen;
      blob[off++] = '\0';
    }
    envp[envc] = NULL;
    *envp_out = envp;
    *blob_out = blob;
    return 0;
  }
  size_t cnt = 0;
  char **env = environ;
  if (env != NULL) {
    for (size_t i = 0; env[i] != NULL; i++) {
      const char *eq = strchr(env[i], '=');
      if (eq != NULL && eq != env[i]) {
        if (cnt == (SIZE_MAX / sizeof(char *)) - 1) return ENOMEM;
        cnt++;
      }
    }
  }
  char **envp = malloc((cnt + 1) * sizeof(char *));
  if (envp == NULL) return ENOMEM;
  size_t idx = 0;
  if (env != NULL) {
    for (size_t i = 0; env[i] != NULL; i++) {
      const char *eq = strchr(env[i], '=');
      if (eq != NULL && eq != env[i]) envp[idx++] = env[i];
    }
  }
  envp[cnt] = NULL;
  *envp_out = envp;
  *blob_out = NULL;
  return 0;
}

LEAN_EXPORT lean_obj_res leanswe_process_run(
    b_lean_obj_arg program_obj,
    b_lean_obj_arg args_obj,
    b_lean_obj_arg cwd_obj,
    b_lean_obj_arg env_obj,
    b_lean_obj_arg stdin_obj,
    b_lean_obj_arg max_out_obj,
    b_lean_obj_arg timeout_ms_obj) {
  char prog_buf[PROC_PATH_LIMIT];
  char cwd_buf[PROC_PATH_LIMIT];
  int has_cwd = !lean_is_scalar(cwd_obj);
  if (!validate_abs_path(program_obj, prog_buf)) return mk_proc_err(PROC_INVALID_INPUT);
  if (has_cwd && !validate_abs_path(lean_ctor_get(cwd_obj, 0), cwd_buf)) {
    return mk_proc_err(PROC_INVALID_INPUT);
  }
  if (!validate_args(args_obj)) return mk_proc_err(PROC_INVALID_INPUT);
  if (!lean_is_scalar(env_obj) && !validate_env(lean_ctor_get(env_obj, 0))) {
    return mk_proc_err(PROC_INVALID_INPUT);
  }
  int has_timeout = !lean_is_scalar(timeout_ms_obj);
#ifndef SYS_pidfd_open
  if (has_timeout) return mk_io_err(ENOSYS);
#endif
  uint64_t timeout_ms = has_timeout ? lean_unbox_uint64(lean_ctor_get(timeout_ms_obj, 0)) : 0u;

  char **argv = NULL;
  char *arg_blob = NULL;
  char **envp = NULL;
  char *env_blob = NULL;
  int in_p[2] = { -1, -1 };
  int out_p[2] = { -1, -1 };
  int err_p[2] = { -1, -1 };
  int exec_p[2] = { -1, -1 };
  int saved_err = 0;

  saved_err = build_argv(prog_buf, args_obj, &argv, &arg_blob);
  if (saved_err != 0) goto fail_pre_fork;
  saved_err = build_envp(env_obj, &envp, &env_blob);
  if (saved_err != 0) goto fail_pre_fork;

  size_t stdin_len = lean_sarray_size(stdin_obj);
  const uint8_t *stdin_ptr = lean_sarray_cptr(stdin_obj);
  int has_max_out = !lean_is_scalar(max_out_obj);
  size_t max_out = has_max_out ? (size_t)lean_unbox_uint64(lean_ctor_get(max_out_obj, 0)) : 0u;

  if (pipe2(in_p, O_CLOEXEC) != 0 || pipe2(out_p, O_CLOEXEC) != 0 ||
      pipe2(err_p, O_CLOEXEC) != 0 || pipe2(exec_p, O_CLOEXEC) != 0) {
    saved_err = pos_errno(errno);
    goto fail_pre_fork;
  }
  if (stdin_len > 0) {
    saved_err = set_nonblock(in_p[1]);
    if (saved_err != 0) goto fail_pre_fork;
  }
  saved_err = set_nonblock(out_p[0]);
  if (saved_err != 0) goto fail_pre_fork;
  saved_err = set_nonblock(err_p[0]);
  if (saved_err != 0) goto fail_pre_fork;
  saved_err = set_nonblock(exec_p[0]);
  if (saved_err != 0) goto fail_pre_fork;

  struct timespec deadline = { 0, 0 };
  int has_deadline = 0;
  if (has_timeout) {
    struct timespec start;
    saved_err = mono_now(&start);
    if (saved_err != 0) goto fail_pre_fork;
    has_deadline = add_ms_deadline(start, timeout_ms, &deadline);
  }

  pid_t pid = fork();
  if (pid < 0) {
    saved_err = pos_errno(errno);
    goto fail_pre_fork;
  }

  if (pid == 0) {
    (void)close(in_p[1]);
    (void)close(out_p[0]);
    (void)close(err_p[0]);
    (void)close(exec_p[0]);
    int exec_w = exec_p[1];
    if (exec_w < 3) {
      int moved = fcntl(exec_w, F_DUPFD_CLOEXEC, 3);
      if (moved < 0) report_and_exit(exec_w, STAGE_SETUP, errno);
      (void)close(exec_w);
      exec_w = moved;
    }
    if (setpgid(0, 0) != 0) report_and_exit(exec_w, STAGE_SETUP, errno);
    int want[3] = { in_p[0], out_p[1], err_p[1] };
    for (int i = 0; i < 3; i++) {
      if (want[i] < 3) {
        int moved = fcntl(want[i], F_DUPFD_CLOEXEC, 3);
        if (moved < 0) report_and_exit(exec_w, STAGE_SETUP, errno);
        (void)close(want[i]);
        want[i] = moved;
      }
    }
    for (int i = 0; i < 3; i++) {
      while (dup2(want[i], i) != i) {
        if (errno != EINTR) report_and_exit(exec_w, STAGE_SETUP, errno);
      }
      (void)close(want[i]);
    }
    if (has_cwd && chdir(cwd_buf) != 0) {
      report_and_exit(exec_w, STAGE_CHDIR, errno);
    }
    execve(prog_buf, argv, envp);
    report_and_exit(exec_w, STAGE_EXEC, errno);
  }

  close_fd(&in_p[0]);
  close_fd(&out_p[1]);
  close_fd(&err_p[1]);
  close_fd(&exec_p[1]);

  int in_fd = in_p[1];
  int out_fd = out_p[0];
  int err_fd = err_p[0];
  int exec_fd = exec_p[0];
  if (stdin_len == 0) close_fd(&in_fd);

  int pid_fd = -1;
  int timed_out = 0;
  int fatal_err = 0;
#ifdef SYS_pidfd_open
  if (has_timeout) {
    long pfd;
    do {
      pfd = syscall(SYS_pidfd_open, (long)pid, 0L);
    } while (pfd < 0 && errno == EINTR);
    if (pfd < 0) {
      fatal_err = pos_errno(errno);
    } else if (pfd > INT_MAX) {
      fatal_err = EIO;
    } else {
      pid_fd = (int)pfd;
    }
  }
#endif
  int masked = 0;
  int was_blocked = 0;
  int was_pending = 0;
  int hit_epipe = 0;
  sigset_t ps, old;
  if (fatal_err == 0 && in_fd >= 0) {
    sigemptyset(&ps);
    sigaddset(&ps, SIGPIPE);
    int mrc = pthread_sigmask(SIG_BLOCK, &ps, &old);
    if (mrc != 0) {
      fatal_err = pos_errno(mrc);
    } else {
      masked = 1;
      was_blocked = sigismember(&old, SIGPIPE) == 1;
      if (was_blocked) {
        sigset_t pend;
        was_pending = sigpending(&pend) != 0 || sigismember(&pend, SIGPIPE) == 1;
      }
    }
  }

  size_t in_off = 0;
  uint8_t *out_buf = NULL;
  size_t out_len = 0;
  size_t out_cap = 0;
  uint8_t *err_buf = NULL;
  size_t err_len = 0;
  size_t err_cap = 0;
  uint8_t exec_buf[sizeof(struct child_err) + 1];
  size_t exec_len = 0;
  int output_too_large = 0;

  while (fatal_err == 0 && !output_too_large && !timed_out &&
         (in_fd >= 0 || out_fd >= 0 || err_fd >= 0 || exec_fd >= 0 || pid_fd >= 0)) {
    struct timespec tmo = { 0, 0 };
    if (has_deadline) {
      int rerr = remaining_ppoll(deadline, &tmo, &timed_out);
      if (rerr != 0) {
        fatal_err = rerr;
        break;
      }
      if (timed_out) break;
    }
    struct pollfd pf[5];
    int kind[5];
    nfds_t nf = 0;
    if (in_fd >= 0) {
      pf[nf] = (struct pollfd){ in_fd, POLLOUT, 0 };
      kind[nf++] = 0;
    }
    if (out_fd >= 0) {
      pf[nf] = (struct pollfd){ out_fd, POLLIN, 0 };
      kind[nf++] = 1;
    }
    if (err_fd >= 0) {
      pf[nf] = (struct pollfd){ err_fd, POLLIN, 0 };
      kind[nf++] = 2;
    }
    if (exec_fd >= 0) {
      pf[nf] = (struct pollfd){ exec_fd, POLLIN, 0 };
      kind[nf++] = 3;
    }
    if (pid_fd >= 0) {
      pf[nf] = (struct pollfd){ pid_fd, POLLIN, 0 };
      kind[nf++] = 4;
    }
    int prc = ppoll(pf, nf, has_deadline ? &tmo : NULL, NULL);
    if (prc < 0) {
      if (errno == EINTR) continue;
      fatal_err = pos_errno(errno);
      break;
    }
    if (prc == 0) {
      if (has_deadline) continue;
      fatal_err = EIO;
      break;
    }
    for (nfds_t i = 0; i < nf && fatal_err == 0 && !output_too_large; i++) {
      short rev = pf[i].revents;
      if (rev == 0) continue;
      if (rev & POLLNVAL) {
        fatal_err = EBADF;
        break;
      }
      switch (kind[i]) {
        case 0:
          if (rev & (POLLERR | POLLHUP)) {
            close_fd(&in_fd);
          } else if (rev & POLLOUT) {
            size_t rem = stdin_len - in_off;
            size_t chunk = rem > (size_t)SSIZE_MAX ? (size_t)SSIZE_MAX : rem;
            ssize_t put;
            do {
              put = write(in_fd, stdin_ptr + in_off, chunk);
            } while (put < 0 && errno == EINTR);
            if (put < 0) {
              int e = errno;
              if (e == EPIPE) {
                hit_epipe = 1;
                close_fd(&in_fd);
              } else if (e != EAGAIN && e != EWOULDBLOCK) {
                fatal_err = pos_errno(e);
              }
            } else if (put == 0 || (size_t)put > chunk) {
              fatal_err = EIO;
            } else {
              in_off += (size_t)put;
              if (in_off == stdin_len) close_fd(&in_fd);
            }
          }
          break;
        case 1:
          if (rev & (POLLIN | POLLHUP | POLLERR)) {
            fatal_err = drain_stream(&out_fd, &out_buf, &out_len, &out_cap,
                                     has_max_out, max_out, err_len, &output_too_large);
          }
          break;
        case 2:
          if (rev & (POLLIN | POLLHUP | POLLERR)) {
            fatal_err = drain_stream(&err_fd, &err_buf, &err_len, &err_cap,
                                     has_max_out, max_out, out_len, &output_too_large);
          }
          break;
        case 3:
          if (rev & (POLLIN | POLLHUP | POLLERR)) {
            fatal_err = drain_exec(&exec_fd, exec_buf, &exec_len);
          }
          break;
        case 4:
          if (rev & POLLIN) {
            close_fd(&pid_fd);
          } else {
            fatal_err = EIO;
          }
          break;
      }
    }
  }

  close_fd(&in_fd);
  close_fd(&out_fd);
  close_fd(&err_fd);
  close_fd(&exec_fd);
  close_fd(&pid_fd);
  if (fatal_err != 0 || output_too_large || timed_out) {
    (void)kill(pid, SIGKILL);
    if (pid > 1) (void)kill(-pid, SIGKILL);
  }

  int wstatus = 0;
  pid_t wr;
  do {
    wr = waitpid(pid, &wstatus, 0);
  } while (wr < 0 && errno == EINTR);
  int wait_err = (wr == pid) ? 0 : (wr < 0 ? pos_errno(errno) : EIO);

  if (masked && hit_epipe && !was_pending) {
    struct timespec z = { 0, 0 };
    while (sigtimedwait(&ps, NULL, &z) < 0 && errno == EINTR) {}
  }
  if (masked && !was_blocked) {
    (void)pthread_sigmask(SIG_UNBLOCK, &ps, NULL);
  }

  lean_obj_res result;
  if (fatal_err != 0) {
    result = mk_io_err(fatal_err);
  } else if (wait_err != 0) {
    result = mk_io_err(wait_err);
  } else if (exec_len > 0) {
    if (exec_len != sizeof(struct child_err)) {
      result = mk_io_err(EIO);
    } else {
      struct child_err ce;
      memcpy(&ce, exec_buf, sizeof(ce));
      result = map_child_err(ce.stage, ce.err);
    }
  } else if (output_too_large) {
    result = mk_proc_err(PROC_OUTPUT_TOO_LARGE);
  } else if (timed_out) {
    result = mk_proc_err(PROC_TIMED_OUT);
  } else if (WIFEXITED(wstatus)) {
    lean_obj_res st = lean_alloc_ctor(0, 0, 1);
    lean_ctor_set_uint8(st, 0, (uint8_t)WEXITSTATUS(wstatus));
    lean_obj_res rr = lean_alloc_ctor(0, 3, 0);
    lean_ctor_set(rr, 0, st);
    lean_ctor_set(rr, 1, copy_bytes(out_buf, out_len));
    lean_ctor_set(rr, 2, copy_bytes(err_buf, err_len));
    result = mk_ok(rr);
  } else if (WIFSIGNALED(wstatus)) {
    lean_obj_res st = lean_alloc_ctor(1, 0, 4);
    lean_ctor_set_uint32(st, 0, (uint32_t)WTERMSIG(wstatus));
    lean_obj_res rr = lean_alloc_ctor(0, 3, 0);
    lean_ctor_set(rr, 0, st);
    lean_ctor_set(rr, 1, copy_bytes(out_buf, out_len));
    lean_ctor_set(rr, 2, copy_bytes(err_buf, err_len));
    result = mk_ok(rr);
  } else {
    result = mk_io_err(EIO);
  }

  free(argv);
  free(arg_blob);
  free(envp);
  free(env_blob);
  free(out_buf);
  free(err_buf);
  return result;

fail_pre_fork:
  close_fd(&in_p[0]);
  close_fd(&in_p[1]);
  close_fd(&out_p[0]);
  close_fd(&out_p[1]);
  close_fd(&err_p[0]);
  close_fd(&err_p[1]);
  close_fd(&exec_p[0]);
  close_fd(&exec_p[1]);
  free(argv);
  free(arg_blob);
  free(envp);
  free(env_blob);
  return mk_io_err(saved_err);
}
