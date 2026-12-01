#if !defined(__linux__) || (!defined(__x86_64__) && !defined(__aarch64__)) || !defined(__LP64__)
#error "LeanSwe PostFork fuzz harness requires LP64 Linux on x86_64 or aarch64"
#endif
#define _GNU_SOURCE
#include "../../../../LeanSwe/LinuxSyscall/c/fd_box.h"

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <lean/lean.h>
#include <limits.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#ifndef SYS_kcmp
#if defined(__x86_64__)
#define SYS_kcmp 312
#elif defined(__aarch64__)
#define SYS_kcmp 272
#endif
#endif

#ifndef KCMP_FILE
#define KCMP_FILE 0
#endif

static inline lean_obj_res mk_ok(lean_obj_arg v) {
  lean_obj_res r = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(r, 0, v);
  return r;
}

static inline lean_obj_res mk_err(int err) {
  if (err == EFAULT) {
    abort();
  }
  lean_obj_res r = lean_alloc_ctor(0, 1, 0);
  lean_ctor_set(r, 0, lean_box_uint32((uint32_t)(err > 0 ? err : EIO)));
  return r;
}

static inline lean_obj_res mk_pair(lean_obj_arg a, lean_obj_arg b) {
  lean_obj_res p = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p, 0, a);
  lean_ctor_set(p, 1, b);
  return p;
}

static inline lean_obj_res mk_bytes(const uint8_t *src, size_t n) {
  lean_obj_res ba = lean_alloc_sarray(1, n, n);
  if (n > 0u) {
    memcpy(lean_sarray_cptr(ba), src, n);
  }
  return ba;
}

/* Harness-local LeanFdBox external class for constructing and closing managed RawFd handles. */

static pthread_once_t g_fuzz_fd_once = PTHREAD_ONCE_INIT;
static lean_external_class *g_fuzz_fd_class = NULL;

static void fuzz_fd_finalize(void *ptr) {
  int saved = errno;
  LeanFdBox *box = (LeanFdBox *)ptr;
  if (box != NULL) {
    pthread_mutex_lock(&box->mu);
    if (!box->closed && box->fd >= 0) {
      (void)close(box->fd);
      box->fd = -1;
      box->closed = 1;
    }
    pthread_mutex_unlock(&box->mu);
    pthread_mutex_destroy(&box->mu);
    free(box);
  }
  errno = saved;
}

static void fuzz_fd_foreach(void *ptr, b_lean_obj_arg f) {
  (void)ptr;
  (void)f;
}

static void fuzz_fd_init(void) {
  g_fuzz_fd_class = lean_register_external_class(fuzz_fd_finalize, fuzz_fd_foreach);
}

static lean_external_class *fuzz_get_fd_class(void) {
  pthread_once(&g_fuzz_fd_once, fuzz_fd_init);
  return g_fuzz_fd_class;
}

/** Wrap raw OS descriptor `fd` into a mutex-guarded `RawFd` external object (takes ownership of `fd`, closing it on error). */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_mk_handle(uint32_t fd) {
  LeanFdBox *box = (LeanFdBox *)malloc(sizeof(LeanFdBox));
  if (box == NULL) {
    (void)close((int)fd);
    return mk_err(ENOMEM);
  }
  pthread_mutex_init(&box->mu, NULL);
  box->fd = (int)fd;
  box->in_use = 0u;
  box->closed = 0u;
  return mk_ok(lean_alloc_external(fuzz_get_fd_class(), box));
}

/** Close a managed `RawFd` handle, unconditionally detaching `box->fd` after Linux `close(2)`. */
LEAN_EXPORT uint32_t leanswe_fuzz_pf_close_handle(b_lean_obj_arg h) {
  LeanFdBox *box = (LeanFdBox *)lean_get_external_data(h);
  pthread_mutex_lock(&box->mu);
  if (box->closed || box->fd < 0) {
    pthread_mutex_unlock(&box->mu);
    return (uint32_t)EBADF;
  }
  if (box->in_use > 0u) {
    pthread_mutex_unlock(&box->mu);
    return (uint32_t)EBUSY;
  }
  int rc = close(box->fd);
  int err = (rc < 0) ? errno : 0;
  box->fd = -1;
  box->closed = 1u;
  pthread_mutex_unlock(&box->mu);
  return (uint32_t)err;
}

/** Create a pipe via `pipe2(2)` with optional `O_CLOEXEC`. */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_pipe(uint8_t cloexec) {
  int fds[2] = { -1, -1 };
  if (pipe2(fds, cloexec ? O_CLOEXEC : 0) != 0) {
    return mk_err(errno);
  }
  return mk_ok(mk_pair(lean_box_uint32((uint32_t)fds[0]), lean_box_uint32((uint32_t)fds[1])));
}

/** Open a file with bitmask flags: `1=WRONLY, 2=RDWR, 4=CREAT, 8=TRUNC, 16=CLOEXEC`. */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_open_file(b_lean_obj_arg path, uint32_t flags, uint32_t mode) {
  int oflags = O_RDONLY;
  if ((flags & 2u) != 0u) {
    oflags = O_RDWR;
  } else if ((flags & 1u) != 0u) {
    oflags = O_WRONLY;
  }
  if ((flags & 4u) != 0u) oflags |= O_CREAT;
  if ((flags & 8u) != 0u) oflags |= O_TRUNC;
  if ((flags & 16u) != 0u) oflags |= O_CLOEXEC;
  int fd;
  do {
    fd = open(lean_string_cstr(path), oflags, (mode_t)mode);
  } while (fd < 0 && errno == EINTR);
  if (fd < 0) {
    return mk_err(errno);
  }
  return mk_ok(lean_box_uint32((uint32_t)fd));
}

/** Duplicate `fd` to the lowest descriptor `>= min_fd` with optional `FD_CLOEXEC`. */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_dup(uint32_t fd, uint32_t min_fd, uint8_t cloexec) {
  int nfd = fcntl((int)fd, cloexec ? F_DUPFD_CLOEXEC : F_DUPFD, (int)min_fd);
  if (nfd < 0) {
    return mk_err(errno);
  }
  return mk_ok(lean_box_uint32((uint32_t)nfd));
}

/** Duplicate `src` onto `dst` with optional `FD_CLOEXEC`. */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_dup2(uint32_t src, uint32_t dst, uint8_t cloexec) {
  if (src == dst) {
    int fl = fcntl((int)dst, F_GETFD, 0);
    if (fl < 0) return mk_err(errno);
    int nfl = cloexec ? (fl | FD_CLOEXEC) : (fl & ~FD_CLOEXEC);
    if (fcntl((int)dst, F_SETFD, nfl) < 0) return mk_err(errno);
    return mk_ok(lean_box(0));
  }
  int rc;
  do {
    rc = dup3((int)src, (int)dst, cloexec ? O_CLOEXEC : 0);
  } while (rc < 0 && errno == EINTR);
  if (rc < 0) {
    return mk_err(errno);
  }
  return mk_ok(lean_box(0));
}

/** Close raw descriptor `fd`, returning `0` or `errno`. */
LEAN_EXPORT uint32_t leanswe_fuzz_pf_close_fd(uint32_t fd) {
  return close((int)fd) == 0 ? 0u : (uint32_t)errno;
}

/** Query whether `fd` is open (`0=closed, 1=open no cloexec, 2=open with cloexec`). */
LEAN_EXPORT uint32_t leanswe_fuzz_pf_probe_fd(uint32_t fd) {
  int fl = fcntl((int)fd, F_GETFD, 0);
  if (fl < 0) {
    return 0u;
  }
  return (fl & FD_CLOEXEC) != 0 ? 2u : 1u;
}

/** Set or clear `FD_CLOEXEC` on raw descriptor `fd`. */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_set_cloexec(uint32_t fd, uint8_t cloexec) {
  int fl = fcntl((int)fd, F_GETFD, 0);
  if (fl < 0) return mk_err(errno);
  int nfl = cloexec ? (fl | FD_CLOEXEC) : (fl & ~FD_CLOEXEC);
  if (fcntl((int)fd, F_SETFD, nfl) < 0) return mk_err(errno);
  return mk_ok(lean_box(0));
}

/** Find a verified-closed raw descriptor number (`fcntl(F_GETFD) == -1 && errno == EBADF`). */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_find_closed_fd(uint32_t start_fd) {
  int start = (start_fd >= 3u && start_fd < 65000u) ? (int)start_fd : 128;
  for (int fd = start; fd < 65536; fd++) {
    if (fcntl(fd, F_GETFD, 0) < 0 && errno == EBADF) {
      return mk_ok(lean_box_uint32((uint32_t)fd));
    }
  }
  for (int fd = 3; fd < start; fd++) {
    if (fcntl(fd, F_GETFD, 0) < 0 && errno == EBADF) {
      return mk_ok(lean_box_uint32((uint32_t)fd));
    }
  }
  return mk_err(EMFILE);
}

/** Write all bytes of `data` to `fd` with a `timeout_ms` poll bound. */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_write_all(uint32_t fd, b_lean_obj_arg data, uint32_t timeout_ms) {
  const uint8_t *p = lean_sarray_cptr(data);
  size_t len = lean_sarray_size(data);
  size_t off = 0u;
  while (off < len) {
    struct pollfd pfd = { (int)fd, POLLOUT, 0 };
    int pr;
    do {
      pr = poll(&pfd, 1, (int)timeout_ms);
    } while (pr < 0 && errno == EINTR);
    if (pr < 0) return mk_err(errno);
    if (pr == 0) return mk_err(ETIMEDOUT);
    ssize_t n = write((int)fd, p + off, len - off);
    if (n > 0) {
      off += (size_t)n;
    } else if (n < 0 && errno != EINTR) {
      return mk_err(errno);
    }
  }
  return mk_ok(lean_box(0));
}

/** Read up to `max_bytes` from `fd` (if `wait_eof == 0`, return after first chunk or `max_bytes`). */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_read_fd(uint32_t fd, uint32_t max_bytes, uint32_t timeout_ms, uint8_t wait_eof) {
  size_t cap = max_bytes > 65536u ? 65536u : (size_t)max_bytes;
  uint8_t *buf = (uint8_t *)malloc(cap > 0u ? cap : 1u);
  if (buf == NULL) return mk_err(ENOMEM);
  size_t total = 0u;
  while (total < cap) {
    struct pollfd pfd = { (int)fd, POLLIN, 0 };
    int pr;
    do {
      pr = poll(&pfd, 1, (int)timeout_ms);
    } while (pr < 0 && errno == EINTR);
    if (pr < 0) {
      int e = errno;
      free(buf);
      return mk_err(e);
    }
    if (pr == 0) {
      free(buf);
      return mk_err(ETIMEDOUT);
    }
    ssize_t n = read((int)fd, buf + total, cap - total);
    if (n == 0) break;
    if (n > 0) {
      total += (size_t)n;
      if (!wait_eof) break;
    } else if (errno != EINTR) {
      int e = errno;
      free(buf);
      return mk_err(e);
    }
  }
  lean_obj_res out = mk_bytes(buf, total);
  free(buf);
  return mk_ok(out);
}

/** Call `chmod(2)` on `path`, returning `0` or `errno`. */
LEAN_EXPORT uint32_t leanswe_fuzz_pf_chmod(b_lean_obj_arg path, uint32_t mode) {
  return chmod(lean_string_cstr(path), (mode_t)mode) == 0 ? 0u : (uint32_t)errno;
}

/** Call `symlink(2)` creating `linkpath -> target`, returning `0` or `errno`. */
LEAN_EXPORT uint32_t leanswe_fuzz_pf_symlink(b_lean_obj_arg target, b_lean_obj_arg linkpath) {
  return symlink(lean_string_cstr(target), lean_string_cstr(linkpath)) == 0 ? 0u : (uint32_t)errno;
}

/** Return `1` iff effective UID is `0` (root). */
LEAN_EXPORT uint8_t leanswe_fuzz_pf_is_root(uint32_t unused) {
  (void)unused;
  return geteuid() == 0 ? 1u : 0u;
}

/** Return `(getpid(), getpgid(0))`. */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_get_ids(uint32_t unused) {
  (void)unused;
  return mk_pair(lean_box_uint32((uint32_t)getpid()), lean_box_uint32((uint32_t)getpgid(0)));
}

/** Return `getpgid(pid)`. */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_getpgid(uint32_t pid) {
  pid_t pg = getpgid((pid_t)pid);
  if (pg < 0) return mk_err(errno);
  return mk_ok(lean_box_uint32((uint32_t)pg));
}

/** Return `getcwd(3)`. */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_getcwd(uint32_t unused) {
  (void)unused;
  char *s = getcwd(NULL, 0u);
  if (s == NULL) return mk_err(errno);
  lean_obj_res out = lean_mk_string(s);
  free(s);
  return mk_ok(out);
}

/** Return `realpath(3)` of `path`. */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_realpath(b_lean_obj_arg path) {
  char *s = realpath(lean_string_cstr(path), NULL);
  if (s == NULL) return mk_err(errno);
  lean_obj_res out = lean_mk_string(s);
  free(s);
  return mk_ok(out);
}

/** Return `readlink(2)` target of `path`. */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_readlink(b_lean_obj_arg path) {
  size_t cap = 4096u;
  for (;;) {
    char *buf = (char *)malloc(cap);
    if (buf == NULL) return mk_err(ENOMEM);
    ssize_t n = readlink(lean_string_cstr(path), buf, cap);
    if (n < 0) {
      int e = errno;
      free(buf);
      return mk_err(e);
    }
    if ((size_t)n < cap) {
      lean_obj_res out = lean_mk_string_from_bytes(buf, (size_t)n);
      free(buf);
      return mk_ok(out);
    }
    free(buf);
    if (cap >= 65536u) return mk_err(ENAMETOOLONG);
    cap *= 2u;
  }
}

static int read_file_bytes(const char *path, uint8_t **out_buf, size_t *out_len) {
  int fd;
  do {
    fd = open(path, O_RDONLY | O_CLOEXEC);
  } while (fd < 0 && errno == EINTR);
  if (fd < 0) return errno;
  size_t cap = 4096u;
  size_t len = 0u;
  uint8_t *buf = (uint8_t *)malloc(cap);
  if (buf == NULL) {
    (void)close(fd);
    return ENOMEM;
  }
  for (;;) {
    if (len == cap) {
      if (cap >= 1048576u) {
        free(buf);
        (void)close(fd);
        return EFBIG;
      }
      size_t ncap = cap * 2u;
      uint8_t *nb = (uint8_t *)realloc(buf, ncap);
      if (nb == NULL) {
        free(buf);
        (void)close(fd);
        return ENOMEM;
      }
      buf = nb;
      cap = ncap;
    }
    ssize_t n = read(fd, buf + len, cap - len);
    if (n == 0) break;
    if (n > 0) {
      len += (size_t)n;
    } else if (errno != EINTR) {
      int e = errno;
      free(buf);
      (void)close(fd);
      return e;
    }
  }
  (void)close(fd);
  *out_buf = buf;
  *out_len = len;
  return 0;
}

static int parse_u64_base(const char *s, unsigned base, uint64_t *out, const char **end_out) {
  uint64_t acc = 0u;
  size_t count = 0u;
  while (s[count] != '\0') {
    char ch = s[count];
    unsigned d;
    if (ch >= '0' && ch <= '9') d = (unsigned)(ch - '0');
    else if (ch >= 'a' && ch <= 'f') d = 10u + (unsigned)(ch - 'a');
    else if (ch >= 'A' && ch <= 'F') d = 10u + (unsigned)(ch - 'A');
    else break;
    if (d >= base) break;
    if (acc > (UINT64_MAX - (uint64_t)d) / (uint64_t)base) return 0;
    acc = acc * (uint64_t)base + (uint64_t)d;
    count++;
  }
  if (count == 0u) return 0;
  *out = acc;
  if (end_out != NULL) *end_out = s + count;
  return 1;
}

static int parse_fdinfo(uint32_t pid, uint32_t fd, long long *pos_out, unsigned long *flags_out) {
  char path[96];
  if (pid == 0u) {
    snprintf(path, sizeof(path), "/proc/self/fdinfo/%u", fd);
  } else {
    snprintf(path, sizeof(path), "/proc/%u/fdinfo/%u", pid, fd);
  }
  uint8_t *buf = NULL;
  size_t len = 0u;
  int err = read_file_bytes(path, &buf, &len);
  if (err != 0) return err;
  char *str = (char *)realloc(buf, len + 1u);
  if (str == NULL) {
    free(buf);
    return ENOMEM;
  }
  str[len] = '\0';
  int got_pos = 0;
  int got_flags = 0;
  char *line = str;
  while (*line != '\0') {
    char *nl = strchr(line, '\n');
    if (nl != NULL) *nl = '\0';
    if (strncmp(line, "pos:\t", 5u) == 0) {
      uint64_t v = 0u;
      if (parse_u64_base(line + 5u, 10u, &v, NULL)) {
        *pos_out = (long long)v;
        got_pos = 1;
      }
    } else if (strncmp(line, "flags:\t", 7u) == 0) {
      uint64_t v = 0u;
      if (parse_u64_base(line + 7u, 8u, &v, NULL)) {
        *flags_out = (unsigned long)v;
        got_flags = 1;
      }
    }
    if (nl == NULL) break;
    line = nl + 1;
  }
  free(str);
  return (got_pos && got_flags) ? 0 : EIO;
}

static int cmp_u32_pair(const void *a, const void *b) {
  const uint32_t *pa = (const uint32_t *)a;
  const uint32_t *pb = (const uint32_t *)b;
  return (pa[0] < pb[0]) ? -1 : (pa[0] > pb[0] ? 1 : 0);
}

/** Return sorted `(fd, cloexec)` entries for `/proc/self/fd` (`pid == 0`) or `/proc/<pid>/fd`. */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_list_fds(uint32_t pid) {
  char dirpath[64];
  if (pid == 0u) {
    snprintf(dirpath, sizeof(dirpath), "/proc/self/fd");
  } else {
    snprintf(dirpath, sizeof(dirpath), "/proc/%u/fd", pid);
  }
  DIR *d = opendir(dirpath);
  if (d == NULL) return mk_err(errno);
  int dfd = dirfd(d);
  size_t cap = 32u;
  size_t count = 0u;
  uint32_t (*items)[2] = (uint32_t (*)[2])malloc(cap * sizeof(*items));
  if (items == NULL) {
    closedir(d);
    return mk_err(ENOMEM);
  }
  struct dirent *ent;
  while ((ent = readdir(d)) != NULL) {
    if (ent->d_name[0] == '.') continue;
    const char *end = NULL;
    uint64_t v = 0u;
    if (!parse_u64_base(ent->d_name, 10u, &v, &end) || *end != '\0' || v > (uint64_t)INT_MAX) continue;
    if (pid == 0u && (int)v == dfd) continue;
    uint32_t clo = 0u;
    if (pid == 0u) {
      int fl = fcntl((int)v, F_GETFD, 0);
      if (fl < 0) continue;
      clo = (fl & FD_CLOEXEC) != 0 ? 1u : 0u;
    } else {
      long long pos = 0;
      unsigned long fl = 0ul;
      if (parse_fdinfo(pid, (uint32_t)v, &pos, &fl) != 0) {
        free(items);
        closedir(d);
        return mk_err(EIO);
      }
      clo = (fl & (unsigned long)O_CLOEXEC) != 0ul ? 1u : 0u;
    }
    if (count == cap) {
      size_t ncap = cap * 2u;
      uint32_t (*ni)[2] = (uint32_t (*)[2])realloc(items, ncap * sizeof(*items));
      if (ni == NULL) {
        free(items);
        closedir(d);
        return mk_err(ENOMEM);
      }
      items = ni;
      cap = ncap;
    }
    items[count][0] = (uint32_t)v;
    items[count][1] = clo;
    count++;
  }
  closedir(d);
  qsort(items, count, sizeof(*items), cmp_u32_pair);
  lean_obj_res arr = lean_alloc_array(count, count);
  for (size_t i = 0u; i < count; i++) {
    lean_array_set_core(arr, i, mk_pair(lean_box_uint32(items[i][0]), lean_box_uint32(items[i][1])));
  }
  free(items);
  return mk_ok(arr);
}

/** Return `1` iff `(pid1, fd1)` and `(pid2, fd2)` refer to the same open file description (`kcmp(KCMP_FILE)` with `stat+fdinfo` fallback). */
LEAN_EXPORT uint8_t leanswe_fuzz_pf_same_open_file(uint32_t pid1, uint32_t fd1, uint32_t pid2, uint32_t fd2) {
  pid_t p1 = pid1 == 0u ? getpid() : (pid_t)pid1;
  pid_t p2 = pid2 == 0u ? getpid() : (pid_t)pid2;
  long rc = syscall(SYS_kcmp, (long)p1, (long)p2, (long)KCMP_FILE,
                    (unsigned long)fd1, (unsigned long)fd2);
  if (rc == 0) return 1u;
  if (rc > 0) return 0u;
  if (errno != ENOSYS && errno != EPERM && errno != EACCES) {
    return 0u;
  }
  char path1[96], path2[96];
  snprintf(path1, sizeof(path1), "/proc/%u/fd/%u", (unsigned)p1, fd1);
  snprintf(path2, sizeof(path2), "/proc/%u/fd/%u", (unsigned)p2, fd2);
  struct stat st1, st2;
  if (stat(path1, &st1) != 0 || stat(path2, &st2) != 0) return 0u;
  if (st1.st_dev != st2.st_dev || st1.st_ino != st2.st_ino) return 0u;
  long long pos1 = 0, pos2 = 0;
  unsigned long fl1 = 0ul, fl2 = 0ul;
  if (parse_fdinfo((uint32_t)p1, fd1, &pos1, &fl1) != 0 ||
      parse_fdinfo((uint32_t)p2, fd2, &pos2, &fl2) != 0) {
    return 0u;
  }
  return ((fl1 & (unsigned long)O_ACCMODE) == (fl2 & (unsigned long)O_ACCMODE) && pos1 == pos2) ? 1u : 0u;
}

/** Parse `(SigIgn, SigBlk)` 64-bit masks from `/proc/self/status` (`pid == 0`) or `/proc/<pid>/status`. */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_read_sig_masks(uint32_t pid) {
  char path[64];
  if (pid == 0u) {
    snprintf(path, sizeof(path), "/proc/self/task/%ld/status", (long)syscall(SYS_gettid));
  } else {
    snprintf(path, sizeof(path), "/proc/%u/status", pid);
  }
  uint8_t *buf = NULL;
  size_t len = 0u;
  int err = read_file_bytes(path, &buf, &len);
  if (err != 0) return mk_err(err);
  char *str = (char *)realloc(buf, len + 1u);
  if (str == NULL) {
    free(buf);
    return mk_err(ENOMEM);
  }
  str[len] = '\0';
  uint64_t ign = 0u;
  uint64_t blk = 0u;
  int got_ign = 0;
  int got_blk = 0;
  char *line = str;
  while (*line != '\0') {
    char *nl = strchr(line, '\n');
    if (nl != NULL) *nl = '\0';
    if (strncmp(line, "SigIgn:\t", 8u) == 0) {
      if (parse_u64_base(line + 8u, 16u, &ign, NULL)) got_ign = 1;
    } else if (strncmp(line, "SigBlk:\t", 8u) == 0) {
      if (parse_u64_base(line + 8u, 16u, &blk, NULL)) got_blk = 1;
    }
    if (nl == NULL) break;
    line = nl + 1;
  }
  free(str);
  if (!got_ign || !got_blk) return mk_err(EIO);
  return mk_ok(mk_pair(lean_box_uint64(ign), lean_box_uint64(blk)));
}

static int g_sig_saved = 0;
static struct sigaction g_prev_sigpipe;
static struct sigaction g_prev_sigusr1;
static struct sigaction g_prev_sigchld;
static sigset_t g_prev_sigmask;

/** Return `1` iff the current process has `SA_NOCLDWAIT` set on `SIGCHLD`, else `0`. */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_sigchld_nocldwait(uint32_t unused) {
  (void)unused;
  struct sigaction sa;
  memset(&sa, 0, sizeof(sa));
  if (sigaction(SIGCHLD, NULL, &sa) != 0) return mk_err(errno);
  return mk_ok(lean_box_uint32((sa.sa_flags & SA_NOCLDWAIT) != 0 ? 1u : 0u));
}

/** Save previous `SIGPIPE`/`SIGUSR1`/`SIGCHLD` dispositions and mask, then apply test states.
 *  `chld_mode`: `0` = restore saved `SIGCHLD`, `1` = `SIG_IGN`, `2` = `SIG_DFL | SA_NOCLDWAIT`. */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_sig_save_and_set(
    uint8_t pipe_ign, uint8_t pipe_blk, uint8_t usr1_ign, uint8_t usr1_blk, uint8_t chld_mode) {
  if (!g_sig_saved) {
    if (sigaction(SIGPIPE, NULL, &g_prev_sigpipe) != 0 ||
        sigaction(SIGUSR1, NULL, &g_prev_sigusr1) != 0 ||
        sigaction(SIGCHLD, NULL, &g_prev_sigchld) != 0) {
      return mk_err(errno);
    }
    int merr = pthread_sigmask(SIG_SETMASK, NULL, &g_prev_sigmask);
    if (merr != 0) return mk_err(merr);
    g_sig_saved = 1;
  }
  struct sigaction sa;
  memset(&sa, 0, sizeof(sa));
  sigemptyset(&sa.sa_mask);
  sa.sa_handler = pipe_ign ? SIG_IGN : SIG_DFL;
  if (sigaction(SIGPIPE, &sa, NULL) != 0) return mk_err(errno);
  sa.sa_handler = usr1_ign ? SIG_IGN : SIG_DFL;
  if (sigaction(SIGUSR1, &sa, NULL) != 0) return mk_err(errno);
  if (chld_mode == 1u) {
    sa.sa_handler = SIG_IGN;
    sa.sa_flags = 0;
    if (sigaction(SIGCHLD, &sa, NULL) != 0) return mk_err(errno);
  } else if (chld_mode == 2u) {
    sa.sa_handler = SIG_DFL;
    sa.sa_flags = SA_NOCLDWAIT;
    if (sigaction(SIGCHLD, &sa, NULL) != 0) return mk_err(errno);
  } else {
    if (sigaction(SIGCHLD, &g_prev_sigchld, NULL) != 0) return mk_err(errno);
  }

  sigset_t to_blk, to_unblk;
  sigemptyset(&to_blk);
  sigemptyset(&to_unblk);
  if (pipe_blk) sigaddset(&to_blk, SIGPIPE); else sigaddset(&to_unblk, SIGPIPE);
  if (usr1_blk) sigaddset(&to_blk, SIGUSR1); else sigaddset(&to_unblk, SIGUSR1);
  int e1 = pthread_sigmask(SIG_BLOCK, &to_blk, NULL);
  if (e1 != 0) return mk_err(e1);
  int e2 = pthread_sigmask(SIG_UNBLOCK, &to_unblk, NULL);
  if (e2 != 0) return mk_err(e2);
  return mk_ok(lean_box(0));
}

/** Restore the signal dispositions and mask saved by `leanswe_fuzz_pf_sig_save_and_set`. */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_sig_restore(uint32_t unused) {
  (void)unused;
  if (g_sig_saved) {
    (void)sigaction(SIGPIPE, &g_prev_sigpipe, NULL);
    (void)sigaction(SIGUSR1, &g_prev_sigusr1, NULL);
    (void)sigaction(SIGCHLD, &g_prev_sigchld, NULL);
    (void)pthread_sigmask(SIG_SETMASK, &g_prev_sigmask, NULL);
    g_sig_saved = 0;
  }
  return lean_box(0);
}

/** Read NUL-terminated items from `/proc/<pid>/cmdline` (`kind == 0`) or `/proc/<pid>/environ` (`kind == 1`). */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_read_proc_nul_list(uint32_t pid, uint8_t kind) {
  char path[64];
  snprintf(path, sizeof(path), "/proc/%u/%s", pid, kind == 0u ? "cmdline" : "environ");
  uint8_t *buf = NULL;
  size_t len = 0u;
  int err = read_file_bytes(path, &buf, &len);
  if (err != 0) return mk_err(err);
  lean_obj_res arr = lean_mk_empty_array();
  size_t start = 0u;
  for (size_t i = 0u; i < len; i++) {
    if (buf[i] == 0u) {
      arr = lean_array_push(arr, mk_bytes(buf + start, i - start));
      start = i + 1u;
    }
  }
  if (start < len) {
    arr = lean_array_push(arr, mk_bytes(buf + start, len - start));
  }
  free(buf);
  return mk_ok(arr);
}

static uint64_t mono_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

static int proc_is_nanosleeping(uint32_t pid, int allow_status_fallback) {
  char path[64];
  snprintf(path, sizeof(path), "/proc/%u/syscall", pid);
  uint8_t *buf = NULL;
  size_t len = 0u;
  int err = read_file_bytes(path, &buf, &len);
  if (err == 0) {
    char *str = (char *)realloc(buf, len + 1u);
    if (str == NULL) {
      free(buf);
      return 0;
    }
    str[len] = '\0';
    uint64_t sc = 0u;
    int matched = 0;
    if (parse_u64_base(str, 10u, &sc, NULL)) {
      if (sc == (uint64_t)SYS_clock_nanosleep) matched = 1;
#ifdef SYS_nanosleep
      if (sc == (uint64_t)SYS_nanosleep) matched = 1;
#endif
    }
    free(str);
    return matched;
  }
  if (!allow_status_fallback) return 0;
  snprintf(path, sizeof(path), "/proc/%u/status", pid);
  if (read_file_bytes(path, &buf, &len) != 0) return 0;
  char *str = (char *)realloc(buf, len + 1u);
  if (str == NULL) {
    free(buf);
    return 0;
  }
  str[len] = '\0';
  int sleeping = (strstr(str, "\nState:\tS") != NULL);
  free(str);
  return sleeping;
}

/** Wait for a `/bin/sleep` child to settle inside `nanosleep`/`clock_nanosleep`.
 *  Returns: `0` = sleeping (NOT reaped), `1` = timeout (NOT reaped),
 *  `0x10000 | code` = exited (REAPED), `0x20000 | sig` = signaled (REAPED),
 *  `0x30000 | errno` = waitpid error. */
LEAN_EXPORT uint32_t leanswe_fuzz_pf_wait_child_sleeping(uint32_t pid, uint32_t timeout_ms) {
  uint64_t t0 = mono_ns();
  uint64_t deadline = t0 + (uint64_t)timeout_ms * 1000000ull;
  struct timespec step = { 0, 200000 };
  for (;;) {
    int st = 0;
    pid_t r;
    do {
      r = waitpid((pid_t)pid, &st, WNOHANG);
    } while (r < 0 && errno == EINTR);
    if (r == (pid_t)pid) {
      if (WIFEXITED(st)) return 0x10000u | (uint32_t)WEXITSTATUS(st);
      if (WIFSIGNALED(st)) return 0x20000u | (uint32_t)WTERMSIG(st);
      return 0x30000u | (uint32_t)EIO;
    }
    if (r < 0) {
      return 0x30000u | (uint32_t)errno;
    }
    uint64_t now = mono_ns();
    if (proc_is_nanosleeping(pid, (now - t0) >= 2000000ull)) {
      return 0u;
    }
    if (now >= deadline) {
      return 1u;
    }
    (void)clock_nanosleep(CLOCK_MONOTONIC, 0, &step, NULL);
  }
}

/** Non-blocking `waitpid(pid, &st, WNOHANG)`: `(0, 0)` live, `(1, code)` exited/reaped, `(2, sig)` signaled/reaped, `(3, err)` error. */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_waitpid_nonblock(uint32_t pid) {
  int st = 0;
  pid_t r;
  do {
    r = waitpid((pid_t)pid, &st, WNOHANG);
  } while (r < 0 && errno == EINTR);
  if (r == 0) return mk_pair(lean_box_uint32(0u), lean_box_uint32(0u));
  if (r < 0) return mk_pair(lean_box_uint32(3u), lean_box_uint32((uint32_t)errno));
  if (WIFEXITED(st)) return mk_pair(lean_box_uint32(1u), lean_box_uint32((uint32_t)WEXITSTATUS(st)));
  if (WIFSIGNALED(st)) return mk_pair(lean_box_uint32(2u), lean_box_uint32((uint32_t)WTERMSIG(st)));
  return mk_pair(lean_box_uint32(3u), lean_box_uint32((uint32_t)EIO));
}

/** Blocking `waitpid(pid, &st, 0)`: `(0, code)` exited, `(1, sig)` signaled. */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_waitpid_blocking(uint32_t pid) {
  int st = 0;
  pid_t r;
  do {
    r = waitpid((pid_t)pid, &st, 0);
  } while (r < 0 && errno == EINTR);
  if (r < 0) return mk_err(errno);
  if (WIFEXITED(st)) return mk_ok(mk_pair(lean_box_uint32(0u), lean_box_uint32((uint32_t)WEXITSTATUS(st))));
  if (WIFSIGNALED(st)) return mk_ok(mk_pair(lean_box_uint32(1u), lean_box_uint32((uint32_t)WTERMSIG(st))));
  return mk_err(EIO);
}

/** Send `SIGKILL` (ignoring `ESRCH`) and reap `pid` via blocking `waitpid(2)`. */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_kill_and_reap(uint32_t pid) {
  if (kill((pid_t)pid, SIGKILL) < 0 && errno != ESRCH) {
    return mk_err(errno);
  }
  return leanswe_fuzz_pf_waitpid_blocking(pid);
}

/** Verify no unreaped child exists: `(0, 0)` iff `waitpid(-1, WNOHANG) == -1 && errno == ECHILD`,
 *  `(1, 0)` if a live child exists (`rc == 0`), `(2, pid)` if a zombie was reaped, `(3, err)` otherwise. */
LEAN_EXPORT lean_obj_res leanswe_fuzz_pf_check_no_unreaped(uint32_t unused) {
  (void)unused;
  int st = 0;
  pid_t r;
  do {
    r = waitpid(-1, &st, WNOHANG);
  } while (r < 0 && errno == EINTR);
  if (r < 0 && errno == ECHILD) return mk_pair(lean_box_uint32(0u), lean_box_uint32(0u));
  if (r == 0) return mk_pair(lean_box_uint32(1u), lean_box_uint32(0u));
  if (r > 0) return mk_pair(lean_box_uint32(2u), lean_box_uint32((uint32_t)r));
  return mk_pair(lean_box_uint32(3u), lean_box_uint32((uint32_t)errno));
}
