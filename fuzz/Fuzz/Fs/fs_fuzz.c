#define _GNU_SOURCE

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <grp.h>
#include <lean/lean.h>
#include <limits.h>
#include <poll.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#include <unistd.h>

_Static_assert(sizeof(uid_t) == 4 && sizeof(gid_t) == 4, "uid_t and gid_t must be 32-bit");

static lean_obj_res mk_err(int err) {
  return lean_io_result_mk_error(lean_decode_io_error(err > 0 ? err : EIO, NULL));
}

static lean_obj_res mk_pair(lean_obj_arg a, lean_obj_arg b) {
  lean_obj_res p = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p, 0, a);
  lean_ctor_set(p, 1, b);
  return p;
}

static lean_obj_res copy_bytes(const char *src, size_t len) {
  lean_obj_res arr = lean_alloc_sarray(1, len, len);
  if (len > 0) memcpy(lean_sarray_cptr(arr), src, len);
  return arr;
}

static char *to_cstr(b_lean_obj_arg obj) {
  size_t len = lean_sarray_size(obj);
  const uint8_t *p = lean_sarray_cptr(obj);
  if (len == 0 || memchr(p, '\0', len) != NULL) return NULL;
  char *out = malloc(len + 1);
  if (out == NULL) return NULL;
  memcpy(out, p, len);
  out[len] = '\0';
  return out;
}

static int has_prefix(const char *s, const char *pfx) {
  return strncmp(s, pfx, strlen(pfx)) == 0;
}

static const char *sandbox_suffix(const char *path) {
  static const char pfx[] = "/tmp/leanswe-fs-fuzz-";
  static const char tag[] = "/leanswe-fs-fuzz-";
  if (has_prefix(path, pfx)) return path + (sizeof(pfx) - 1);
  char *real_tmp = realpath("/tmp", NULL);
  if (real_tmp == NULL) return NULL;
  size_t tlen = strlen(real_tmp);
  const char *sfx = (has_prefix(path, real_tmp) && has_prefix(path + tlen, tag))
                        ? path + tlen + (sizeof(tag) - 1)
                        : NULL;
  free(real_tmp);
  return sfx;
}

static int is_sandbox_root(const char *path) {
  const char *sfx = sandbox_suffix(path);
  return sfx != NULL && sfx[0] != '\0' && sfx[0] != '/';
}

static int no_dotdot(const char *p) {
  const char *s = p;
  while (*s != '\0') {
    while (*s == '/') s++;
    const char *end = s;
    while (*end != '\0' && *end != '/') end++;
    if (end - s == 2 && s[0] == '.' && s[1] == '.') return 0;
    s = end;
  }
  return 1;
}

static int resolve_sandbox_path(b_lean_obj_arg obj, char **out) {
  char *raw = to_cstr(obj);
  if (raw == NULL) return EINVAL;
  if (!is_sandbox_root(raw) || !no_dotdot(raw)) {
    free(raw);
    return EPERM;
  }
  char *resolved = realpath(raw, NULL);
  int e = errno;
  free(raw);
  if (resolved == NULL) return e != 0 ? e : EIO;
  if (!is_sandbox_root(resolved)) {
    free(resolved);
    return EPERM;
  }
  *out = resolved;
  return 0;
}

static int resolve_sandbox_nofollow(b_lean_obj_arg obj, char **out) {
  char *raw = to_cstr(obj);
  if (raw == NULL) return EINVAL;
  if (!is_sandbox_root(raw) || !no_dotdot(raw)) {
    free(raw);
    return EPERM;
  }
  char *slash = strrchr(raw, '/');
  if (slash == NULL || slash == raw) {
    free(raw);
    return EINVAL;
  }
  const char *base = slash + 1;
  if (base[0] == '\0' || strcmp(base, ".") == 0) {
    free(raw);
    return EINVAL;
  }
  *slash = '\0';
  if (!is_sandbox_root(raw)) {
    free(raw);
    return EPERM;
  }
  char *rpar = realpath(raw, NULL);
  int e = errno;
  if (rpar == NULL) {
    free(raw);
    return e != 0 ? e : EIO;
  }
  if (!is_sandbox_root(rpar)) {
    free(rpar);
    free(raw);
    return EPERM;
  }
  size_t rlen = strlen(rpar);
  size_t blen = strlen(base);
  if (rlen > SIZE_MAX - 2 - blen) {
    free(rpar);
    free(raw);
    return ENOMEM;
  }
  char *joined = malloc(rlen + 1 + blen + 1);
  if (joined == NULL) {
    free(rpar);
    free(raw);
    return ENOMEM;
  }
  memcpy(joined, rpar, rlen);
  joined[rlen] = '/';
  memcpy(joined + rlen + 1, base, blen + 1);
  free(rpar);
  free(raw);
  *out = joined;
  return 0;
}

static lean_obj_res drop_cred_err(int e) {
  if (e == EPERM || e == EACCES || e == EINVAL || e == ENOSYS) {
    return lean_io_result_mk_ok(lean_box(0));
  }
  return mk_err(e);
}

static int rm_rec(const char *path) {
  struct stat st;
  if (lstat(path, &st) != 0) return errno == ENOENT ? 0 : errno;
  if (!S_ISDIR(st.st_mode)) return unlink(path) == 0 ? 0 : errno;
  (void)chmod(path, 0700);
  DIR *dir = opendir(path);
  if (dir == NULL) return errno;
  size_t plen = strlen(path);
  int first_err = 0;
  for (;;) {
    errno = 0;
    struct dirent *ent = readdir(dir);
    if (ent == NULL) {
      if (errno != 0 && first_err == 0) first_err = errno;
      break;
    }
    if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) continue;
    size_t nlen = strlen(ent->d_name);
    char *child = malloc(plen + 1 + nlen + 1);
    if (child == NULL) {
      first_err = ENOMEM;
      break;
    }
    memcpy(child, path, plen);
    child[plen] = '/';
    memcpy(child + plen + 1, ent->d_name, nlen + 1);
    int rc = rm_rec(child);
    free(child);
    if (rc != 0 && first_err == 0) first_err = rc;
  }
  (void)closedir(dir);
  if (rmdir(path) != 0 && first_err == 0) first_err = errno;
  return first_err;
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_fs_mkdtemp(void) {
  char tmpl[] = "/tmp/leanswe-fs-fuzz-XXXXXX";
  if (mkdtemp(tmpl) == NULL) return mk_err(errno);
  char *real = realpath(tmpl, NULL);
  if (real == NULL) {
    int e = errno;
    (void)rmdir(tmpl);
    return mk_err(e);
  }
  lean_obj_res out = copy_bytes(real, strlen(real));
  free(real);
  return lean_io_result_mk_ok(out);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_fs_rmtree(b_lean_obj_arg path_obj) {
  char *path = to_cstr(path_obj);
  if (path == NULL) return mk_err(EINVAL);
  const char *sfx = sandbox_suffix(path);
  if (sfx == NULL || sfx[0] == '\0' || strchr(sfx, '/') != NULL) {
    free(path);
    return mk_err(EPERM);
  }
  int rc = rm_rec(path);
  free(path);
  return rc == 0 ? lean_io_result_mk_ok(lean_box(0)) : mk_err(rc);
}

static lean_obj_res make_special(b_lean_obj_arg path_obj, mode_t ftype, uint32_t mode) {
  char *path = to_cstr(path_obj);
  if (path == NULL) return mk_err(EINVAL);
  int ok = mknod(path, (mode_t)(ftype | (mode & 0777u)), (dev_t)0) == 0 ? 1 : 0;
  free(path);
  return lean_io_result_mk_ok(lean_box((size_t)ok));
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_fs_mkfifo(b_lean_obj_arg path_obj, uint32_t mode) {
  return make_special(path_obj, S_IFIFO, mode);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_fs_mksock(b_lean_obj_arg path_obj, uint32_t mode) {
  return make_special(path_obj, S_IFSOCK, mode);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_fs_open_path(b_lean_obj_arg path_obj) {
  char pbuf[4096];
  size_t len = lean_sarray_size(path_obj);
  if (len == 0 || len >= sizeof(pbuf)) return lean_io_result_mk_ok(lean_box(0));
  const uint8_t *p = lean_sarray_cptr(path_obj);
  if (memchr(p, '\0', len) != NULL) return lean_io_result_mk_ok(lean_box(0));
  memcpy(pbuf, p, len);
  pbuf[len] = '\0';
  int fd;
  do {
    fd = open(pbuf, O_PATH | O_CLOEXEC);
  } while (fd < 0 && errno == EINTR);
  if (fd < 0) {
    int e = errno;
    if (e == ENOENT || e == ENOTDIR || e == EACCES || e == ELOOP ||
        e == ENAMETOOLONG || e == EINVAL) {
      return lean_io_result_mk_ok(lean_box(0));
    }
    return mk_err(e);
  }
  lean_obj_res some = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(some, 0, lean_box_uint32((uint32_t)fd));
  return lean_io_result_mk_ok(some);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_fs_fstat_mode(uint32_t fd_u) {
  struct stat st;
  if (fstat((int)fd_u, &st) != 0) return mk_err(errno);
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)(st.st_mode & 07777)));
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_fs_chdir(b_lean_obj_arg path_obj) {
  char *path = to_cstr(path_obj);
  if (path == NULL) return mk_err(EINVAL);
  int ok = chdir(path) == 0 ? 1 : 0;
  free(path);
  return lean_io_result_mk_ok(lean_box((size_t)ok));
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_fs_set_umask(uint32_t mask) {
  mode_t prev = umask((mode_t)(mask & 0777u));
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)(prev & 0777)));
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_fs_get_creds(void) {
  gid_t *buf = NULL;
  int got = 0;
  for (int attempt = 0; attempt < 16; attempt++) {
    int n = getgroups(0, NULL);
    if (n < 0) return mk_err(errno);
    if (n == 0) {
      got = 0;
      break;
    }
    if ((size_t)n > SIZE_MAX / sizeof(gid_t)) return mk_err(ENOMEM);
    buf = malloc((size_t)n * sizeof(gid_t));
    if (buf == NULL) return mk_err(ENOMEM);
    got = getgroups(n, buf);
    if (got < 0) {
      int e = errno;
      free(buf);
      buf = NULL;
      if (e == EINVAL) continue;
      return mk_err(e);
    }
    if (got > n) {
      free(buf);
      return mk_err(EIO);
    }
    break;
  }
  if (got < 0) return mk_err(EAGAIN);
  lean_obj_res arr = got == 0 ? lean_mk_empty_array() : lean_alloc_array(0, (size_t)got);
  for (int i = 0; i < got; i++) {
    arr = lean_array_push(arr, lean_box_uint32((uint32_t)buf[i]));
  }
  free(buf);
  lean_obj_res inner = mk_pair(lean_box_uint32((uint32_t)getegid()), arr);
  return lean_io_result_mk_ok(mk_pair(lean_box_uint32((uint32_t)geteuid()), inner));
}

static lean_obj_res stat_meta_impl(b_lean_obj_arg path_obj, int follow) {
  char *path = to_cstr(path_obj);
  if (path == NULL) return mk_err(EINVAL);
  struct stat st;
  int rc = follow ? stat(path, &st) : lstat(path, &st);
  int e = errno;
  free(path);
  if (rc != 0) {
    if (e == ENOENT || e == ENOTDIR || e == EACCES || e == ELOOP) {
      return lean_io_result_mk_ok(lean_box(0));
    }
    return mk_err(e);
  }
  lean_obj_res owner = mk_pair(lean_box_uint32((uint32_t)st.st_uid),
                               lean_box_uint32((uint32_t)st.st_gid));
  lean_obj_res triple = mk_pair(lean_box_uint32((uint32_t)(st.st_mode & 07777)), owner);
  lean_obj_res some = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(some, 0, triple);
  return lean_io_result_mk_ok(some);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_fs_stat_meta(b_lean_obj_arg path_obj) {
  return stat_meta_impl(path_obj, 1);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_fs_lstat_meta(b_lean_obj_arg path_obj) {
  return stat_meta_impl(path_obj, 0);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_fs_open_fifo(b_lean_obj_arg path_obj, uint8_t rdwr) {
  char *path = to_cstr(path_obj);
  if (path == NULL) return mk_err(EINVAL);
  int flags = (rdwr ? O_RDWR : O_RDONLY) | O_NONBLOCK | O_CLOEXEC;
  int fd;
  do {
    fd = open(path, flags);
  } while (fd < 0 && errno == EINTR);
  int e = errno;
  free(path);
  if (fd < 0) return mk_err(e);
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_fs_read_eof(uint32_t fd_u) {
  if (fd_u > (uint32_t)INT_MAX) return mk_err(EBADF);
  int fd = (int)fd_u;
  struct pollfd pfd;
  int prc;
  do {
    pfd.fd = fd;
    pfd.events = POLLIN;
    pfd.revents = 0;
    prc = poll(&pfd, 1, 0);
  } while (prc < 0 && errno == EINTR);
  if (prc < 0) return mk_err(errno);
  if ((pfd.revents & POLLNVAL) != 0) return mk_err(EBADF);
  if ((pfd.revents & POLLERR) != 0) return mk_err(EIO);
  if (prc == 0 || (pfd.revents & POLLHUP) == 0 || (pfd.revents & POLLIN) != 0) {
    return lean_io_result_mk_ok(lean_box(0));
  }
  uint8_t b = 0;
  ssize_t got;
  do {
    got = read(fd, &b, 1);
  } while (got < 0 && errno == EINTR);
  if (got < 0) return mk_err(errno);
  return lean_io_result_mk_ok(lean_box(got == 0 ? 1 : 0));
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_fs_is_rdonly(b_lean_obj_arg path_obj) {
  char *path = to_cstr(path_obj);
  if (path == NULL) return mk_err(EINVAL);
  struct statvfs sv;
  int rc;
  do {
    rc = statvfs(path, &sv);
  } while (rc != 0 && errno == EINTR);
  int e = errno;
  free(path);
  if (rc != 0) return mk_err(e);
  return lean_io_result_mk_ok(lean_box((sv.f_flag & ST_RDONLY) != 0 ? 1 : 0));
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_fs_chgrp(b_lean_obj_arg path_obj, uint32_t gid) {
  if (gid == UINT32_MAX) return lean_io_result_mk_ok(lean_box(0));
  char *path = to_cstr(path_obj);
  if (path == NULL) return mk_err(EINVAL);
  int rc;
  do {
    rc = chown(path, (uid_t)-1, (gid_t)gid);
  } while (rc != 0 && errno == EINTR);
  int e = errno;
  free(path);
  if (rc == 0) return lean_io_result_mk_ok(lean_box(1));
  if (e == EPERM || e == EINVAL) return lean_io_result_mk_ok(lean_box(0));
  return mk_err(e);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_fs_close_fd(uint32_t fd_u) {
  (void)close((int)fd_u);
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_fs_mount_tmpfs(b_lean_obj_arg path_obj, uint32_t mode) {
  char *path = NULL;
  int err = resolve_sandbox_path(path_obj, &path);
  if (err != 0) return mk_err(err);
  char opts[64];
  int n = snprintf(opts, sizeof(opts), "size=4m,mode=%04o", (unsigned)(mode & 07777u));
  if (n < 0 || (size_t)n >= sizeof(opts)) {
    free(path);
    return mk_err(EINVAL);
  }
  int rc = mount("tmpfs", path, "tmpfs", 0, opts);
  int e = errno;
  free(path);
  if (rc == 0) return lean_io_result_mk_ok(lean_box(1));
  if (e == EPERM || e == EACCES || e == ENOSYS) return lean_io_result_mk_ok(lean_box(0));
  return mk_err(e);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_fs_bind_mount(b_lean_obj_arg src_obj,
                                                    b_lean_obj_arg dst_obj) {
  char *src = NULL;
  int err = resolve_sandbox_path(src_obj, &src);
  if (err != 0) return mk_err(err);
  char *dst = NULL;
  err = resolve_sandbox_path(dst_obj, &dst);
  if (err != 0) {
    free(src);
    return mk_err(err);
  }
  int rc = mount(src, dst, NULL, MS_BIND, NULL);
  int e = errno;
  free(src);
  free(dst);
  if (rc == 0) return lean_io_result_mk_ok(lean_box(1));
  if (e == EPERM || e == EACCES || e == ENOSYS) return lean_io_result_mk_ok(lean_box(0));
  return mk_err(e);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_fs_lchown(b_lean_obj_arg path_obj,
                                                uint32_t uid, uint32_t gid) {
  if (uid == UINT32_MAX || gid == UINT32_MAX) return mk_err(EINVAL);
  char *path = NULL;
  int err = resolve_sandbox_nofollow(path_obj, &path);
  if (err != 0) return mk_err(err);
  int rc;
  do {
    rc = lchown(path, (uid_t)uid, (gid_t)gid);
  } while (rc != 0 && errno == EINTR);
  int e = errno;
  free(path);
  if (rc == 0) return lean_io_result_mk_ok(lean_box(1));
  if (e == EPERM || e == EINVAL) return lean_io_result_mk_ok(lean_box(0));
  return mk_err(e);
}

LEAN_EXPORT lean_obj_res leanswe_fuzz_fs_drop_creds(uint32_t uid, uint32_t gid,
                                                    b_lean_obj_arg groups_obj) {
  if (uid == UINT32_MAX || gid == UINT32_MAX) return mk_err(EINVAL);
  size_t n = lean_array_size(groups_obj);
  if (n > 64) return mk_err(EINVAL);
  gid_t gs[64] = {0};
  for (size_t i = 0; i < n; i++) {
    uint32_t g = lean_unbox_uint32(lean_array_get_core(groups_obj, i));
    if (g == UINT32_MAX) return mk_err(EINVAL);
    gs[i] = (gid_t)g;
  }
  if (setgroups(n, gs) != 0) return drop_cred_err(errno);
  if (setresgid((gid_t)gid, (gid_t)gid, (gid_t)gid) != 0) return drop_cred_err(errno);
  if (setresuid((uid_t)uid, (uid_t)uid, (uid_t)uid) != 0) return drop_cred_err(errno);
  return lean_io_result_mk_ok(lean_box(1));
}
