#define _GNU_SOURCE

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <lean/lean.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

#define FS_PATH_LIMIT 4096u
#define FS_SEG_LIMIT 255u

enum fs_err {
  FS_INVALID_INPUT = 0,
  FS_NOT_FOUND = 1,
  FS_ALREADY_EXISTS = 2,
  FS_NOT_DIR = 3,
  FS_IS_DIR = 4,
  FS_NOT_EMPTY = 5,
  FS_PERMISSION_DENIED = 6,
  FS_SYMLINK_LOOP = 7,
  FS_CROSS_DEVICE = 8,
  FS_BUSY = 9,
};

enum fs_map_flags {
  MAP_NONE = 0u,
  MAP_EEXIST_NOT_EMPTY = 1u << 0,
  MAP_ALLOW_BUSY = 1u << 1,
  MAP_DEV_INVALID = 1u << 2,
};

static lean_obj_res mk_io_err(int err) {
  return lean_io_result_mk_error(lean_decode_io_error(err > 0 ? err : EIO, NULL));
}

static lean_obj_res mk_fs_err(enum fs_err tag) {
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

static void close_ignore(int fd) {
  (void)close(fd);
}

static int close_checked(int fd) {
  if (close(fd) != 0) {
    int e = errno;
    if (e != EINTR) return e != 0 ? e : EIO;
  }
  return 0;
}

static int open_retry(const char *path, int flags, mode_t mode) {
  int fd;
  do {
    fd = (flags & O_CREAT) ? open(path, flags, mode) : open(path, flags);
  } while (fd < 0 && errno == EINTR);
  return fd;
}

static lean_obj_res map_errno(int err, unsigned flags) {
  switch (err) {
    case ENOENT:
      return mk_fs_err(FS_NOT_FOUND);
    case EEXIST:
      return mk_fs_err((flags & MAP_EEXIST_NOT_EMPTY) ? FS_NOT_EMPTY : FS_ALREADY_EXISTS);
    case ENOTDIR:
      return mk_fs_err(FS_NOT_DIR);
    case EISDIR:
      return mk_fs_err(FS_IS_DIR);
    case ENOTEMPTY:
      return mk_fs_err(FS_NOT_EMPTY);
    case EACCES:
    case EPERM:
      return mk_fs_err(FS_PERMISSION_DENIED);
    case ELOOP:
      return mk_fs_err(FS_SYMLINK_LOOP);
    case EINVAL:
    case ENAMETOOLONG:
      return mk_fs_err(FS_INVALID_INPUT);
    case EXDEV:
      return mk_fs_err(FS_CROSS_DEVICE);
    case EBUSY:
      if (flags & MAP_ALLOW_BUSY) return mk_fs_err(FS_BUSY);
      return mk_io_err(err);
    case ENXIO:
    case ENODEV:
      if (flags & MAP_DEV_INVALID) return mk_fs_err(FS_INVALID_INPUT);
      return mk_io_err(err);
    default:
      return mk_io_err(err);
  }
}

static int validate_abs_path(b_lean_obj_arg path_obj, char out[FS_PATH_LIMIT]) {
  size_t len = lean_sarray_size(path_obj);
  if (len == 0 || len >= FS_PATH_LIMIT) return 0;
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
    if (slen == 0 || slen > FS_SEG_LIMIT) return 0;
    if (slen == 1 && p[start] == '.') return 0;
    if (slen == 2 && p[start] == '.' && p[start + 1] == '.') return 0;
    if (i < len) i++;
  }
  memcpy(out, p, len);
  out[len] = '\0';
  return 1;
}

static int validate_mut_abs_path(b_lean_obj_arg path_obj, char out[FS_PATH_LIMIT]) {
  return lean_sarray_size(path_obj) > 1 && validate_abs_path(path_obj, out);
}

static int validate_symlink_target(b_lean_obj_arg obj, char out[FS_PATH_LIMIT]) {
  size_t len = lean_sarray_size(obj);
  if (len == 0 || len >= FS_PATH_LIMIT) return 0;
  const uint8_t *p = lean_sarray_cptr(obj);
  if (memchr(p, '\0', len) != NULL) return 0;
  memcpy(out, p, len);
  out[len] = '\0';
  return 1;
}

#define FS_CWD_MAX_RETRIES 8

static int openat_retry(int dirfd, const char *path, int flags) {
  int fd;
  do {
    fd = openat(dirfd, path, flags);
  } while (fd < 0 && errno == EINTR);
  return fd;
}

static int prepend_seg(char **buf, size_t *cap, size_t *pos, const char *name, size_t nlen) {
  if (nlen == SIZE_MAX) return ENOMEM;
  size_t need = nlen + 1u;
  if (need > *pos) {
    size_t used = *cap - *pos;
    if (used > SIZE_MAX - need) return ENOMEM;
    size_t min_cap = used + need;
    size_t ncap = *cap > 0u ? *cap : min_cap;
    while (ncap < min_cap) {
      if (ncap > SIZE_MAX / 2u) {
        ncap = min_cap;
        break;
      }
      ncap *= 2u;
    }
    char *nbuf = malloc(ncap);
    if (nbuf == NULL) return ENOMEM;
    if (used > 0u) memcpy(nbuf + (ncap - used), *buf + *pos, used);
    free(*buf);
    *buf = nbuf;
    *pos = ncap - used;
    *cap = ncap;
  }
  *pos -= need;
  (*buf)[*pos] = '/';
  memcpy(*buf + *pos + 1u, name, nlen);
  return 0;
}

static int walk_deep_cwd(lean_obj_res *out) {
  struct stat root_st;
  if (stat("/", &root_st) != 0) {
    int e = errno;
    *out = (e == EACCES) ? mk_fs_err(FS_PERMISSION_DENIED) : mk_io_err(e);
    return 0;
  }
  int cur_fd = openat_retry(AT_FDCWD, ".", O_PATH | O_DIRECTORY | O_CLOEXEC);
  if (cur_fd < 0) {
    int e = errno;
    if (e == EACCES) *out = mk_fs_err(FS_PERMISSION_DENIED);
    else if (e == ENOENT) *out = mk_fs_err(FS_NOT_FOUND);
    else *out = mk_io_err(e);
    return 0;
  }
  struct stat cur_st;
  if (fstat(cur_fd, &cur_st) != 0) {
    int e = errno;
    close_ignore(cur_fd);
    *out = mk_io_err(e);
    return 0;
  }
  size_t cap = (size_t)FS_PATH_LIMIT * 2u;
  size_t pos = cap;
  char *buf = malloc(cap);
  if (buf == NULL) {
    close_ignore(cur_fd);
    *out = mk_io_err(ENOMEM);
    return 0;
  }
  while (!(cur_st.st_dev == root_st.st_dev && cur_st.st_ino == root_st.st_ino)) {
    int par_fd = openat_retry(cur_fd, "..", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (par_fd < 0) {
      int e = errno;
      close_ignore(cur_fd);
      free(buf);
      if (e == EACCES) { *out = mk_fs_err(FS_PERMISSION_DENIED); return 0; }
      if (e == ENOENT) return EAGAIN;
      *out = mk_io_err(e);
      return 0;
    }
    struct stat par_st;
    if (fstat(par_fd, &par_st) != 0) {
      int e = errno;
      close_ignore(par_fd);
      close_ignore(cur_fd);
      free(buf);
      *out = mk_io_err(e);
      return 0;
    }
    if (par_st.st_dev == cur_st.st_dev && par_st.st_ino == cur_st.st_ino) {
      close_ignore(par_fd);
      close_ignore(cur_fd);
      free(buf);
      *out = mk_fs_err(FS_NOT_FOUND);
      return 0;
    }
    DIR *dir = fdopendir(par_fd);
    if (dir == NULL) {
      int e = errno;
      close_ignore(par_fd);
      close_ignore(cur_fd);
      free(buf);
      *out = mk_io_err(e);
      return 0;
    }
    int dfd = dirfd(dir);
    if (dfd < 0) {
      int e = errno;
      (void)closedir(dir);
      close_ignore(cur_fd);
      free(buf);
      *out = mk_io_err(e);
      return 0;
    }
    int same_dev = (cur_st.st_dev == par_st.st_dev);
    int use_dino = same_dev;
    int found = 0;
    int dino_eacces = 0;
    int dino_err = 0;
    int saw_eacces = 0;
    int first_err = 0;
    for (int pass = 0; pass < 2 && !found; pass++) {
      if (pass == 1) {
        if (!use_dino) break;
        use_dino = 0;
        rewinddir(dir);
      }
      for (;;) {
        errno = 0;
        struct dirent *de = readdir(dir);
        if (de == NULL) {
          int re = errno;
          if (re == 0) break;
          (void)closedir(dir);
          close_ignore(cur_fd);
          free(buf);
          if (re == ENOENT) return EAGAIN;
          *out = mk_io_err(re);
          return 0;
        }
        if (strcmp(de->d_name, ".") == 0 || strcmp(de->d_name, "..") == 0) continue;
        if (use_dino && de->d_ino != cur_st.st_ino) continue;
        struct stat est;
        if (fstatat(dfd, de->d_name, &est, AT_SYMLINK_NOFOLLOW) != 0) {
          if (use_dino) continue;
          int fe = errno;
          if (fe == ENOENT || fe == ENOTDIR) continue;
          int is_dino = same_dev && de->d_ino == cur_st.st_ino;
          if (fe == EACCES) {
            if (is_dino) dino_eacces = 1;
            else saw_eacces = 1;
            continue;
          }
          int pe = (fe > 0) ? fe : EIO;
          if (is_dino) {
            if (dino_err == 0) dino_err = pe;
          } else if (first_err == 0) {
            first_err = pe;
          }
          continue;
        }
        if (S_ISDIR(est.st_mode) && est.st_dev == cur_st.st_dev && est.st_ino == cur_st.st_ino) {
          size_t nlen = strlen(de->d_name);
          if (nlen == 0u) {
            (void)closedir(dir);
            close_ignore(cur_fd);
            free(buf);
            *out = mk_io_err(EIO);
            return 0;
          }
          int perr = prepend_seg(&buf, &cap, &pos, de->d_name, nlen);
          if (perr != 0) {
            (void)closedir(dir);
            close_ignore(cur_fd);
            free(buf);
            *out = mk_io_err(perr);
            return 0;
          }
          found = 1;
          break;
        }
      }
    }
    if (!found) {
      (void)closedir(dir);
      close_ignore(cur_fd);
      free(buf);
      if (dino_eacces) { *out = mk_fs_err(FS_PERMISSION_DENIED); return 0; }
      if (dino_err != 0) return dino_err;
      if (saw_eacces) { *out = mk_fs_err(FS_PERMISSION_DENIED); return 0; }
      return first_err != 0 ? first_err : EAGAIN;
    }
    int next_fd = fcntl(dfd, F_DUPFD_CLOEXEC, 0);
    if (next_fd < 0) {
      int e = errno;
      (void)closedir(dir);
      close_ignore(cur_fd);
      free(buf);
      *out = mk_io_err(e);
      return 0;
    }
    (void)closedir(dir);
    close_ignore(cur_fd);
    cur_fd = next_fd;
    cur_st = par_st;
  }
  close_ignore(cur_fd);
  lean_obj_res bytes = (pos == cap) ? copy_bytes("/", 1u) : copy_bytes(buf + pos, cap - pos);
  free(buf);
  *out = mk_ok(bytes);
  return 0;
}

LEAN_EXPORT lean_obj_res leanswe_fs_cwd(void) {
  int retry_err = EAGAIN;
  for (int attempt = 0; ; attempt++) {
    char sbuf[FS_PATH_LIMIT];
    long n = syscall(SYS_getcwd, sbuf, sizeof(sbuf));
    if (n >= 0) {
      if (n < 2 || (size_t)n > sizeof(sbuf) || sbuf[n - 1] != '\0' ||
          memchr(sbuf, '\0', (size_t)(n - 1)) != NULL) {
        return mk_io_err(EIO);
      }
      if (sbuf[0] != '/') return mk_fs_err(FS_NOT_FOUND);
      return mk_ok(copy_bytes(sbuf, (size_t)(n - 1)));
    }
    int se = errno;
    if (se == ENOENT) return mk_fs_err(FS_NOT_FOUND);
    if (se == EACCES) return mk_fs_err(FS_PERMISSION_DENIED);
    if (se != ENAMETOOLONG && se != ERANGE) return mk_io_err(se);
    if (attempt == FS_CWD_MAX_RETRIES) return mk_io_err(retry_err);

    lean_obj_res res = NULL;
    retry_err = walk_deep_cwd(&res);
    if (retry_err == 0) return res;
  }
}

LEAN_EXPORT lean_obj_res leanswe_fs_read_file(b_lean_obj_arg path_obj) {
  char pbuf[FS_PATH_LIMIT];
  if (!validate_abs_path(path_obj, pbuf)) return mk_fs_err(FS_INVALID_INPUT);
  int fd = open_retry(pbuf, O_RDONLY | O_NONBLOCK | O_NOCTTY | O_CLOEXEC, 0);
  if (fd < 0) return map_errno(errno, MAP_DEV_INVALID);
  struct stat st;
  if (fstat(fd, &st) != 0) {
    int e = errno;
    close_ignore(fd);
    return mk_io_err(e);
  }
  if (S_ISDIR(st.st_mode)) {
    close_ignore(fd);
    return mk_fs_err(FS_IS_DIR);
  }
  if (!S_ISREG(st.st_mode)) {
    close_ignore(fd);
    return mk_fs_err(FS_INVALID_INPUT);
  }
  size_t cap = FS_PATH_LIMIT;
  size_t len = 0;
  uint8_t *buf = malloc(cap);
  if (buf == NULL) {
    close_ignore(fd);
    return mk_io_err(ENOMEM);
  }
  for (;;) {
    if (len == cap) {
      if (cap > SIZE_MAX / 2) {
        free(buf);
        close_ignore(fd);
        return mk_io_err(ENOMEM);
      }
      cap *= 2;
      uint8_t *next = realloc(buf, cap);
      if (next == NULL) {
        free(buf);
        close_ignore(fd);
        return mk_io_err(ENOMEM);
      }
      buf = next;
    }
    size_t avail = cap - len;
    size_t chunk = avail > (size_t)SSIZE_MAX ? (size_t)SSIZE_MAX : avail;
    ssize_t got = read(fd, buf + len, chunk);
    if (got < 0) {
      int e = errno;
      if (e == EINTR) continue;
      free(buf);
      close_ignore(fd);
      return mk_io_err(e);
    }
    if (got == 0) break;
    if ((size_t)got > chunk) {
      free(buf);
      close_ignore(fd);
      return mk_io_err(EIO);
    }
    len += (size_t)got;
  }
  int cerr = close_checked(fd);
  if (cerr != 0) {
    free(buf);
    return mk_io_err(cerr);
  }
  lean_obj_res out = copy_bytes(buf, len);
  free(buf);
  return mk_ok(out);
}

LEAN_EXPORT lean_obj_res leanswe_fs_write_file(b_lean_obj_arg path_obj, b_lean_obj_arg data_obj) {
  char pbuf[FS_PATH_LIMIT];
  if (!validate_abs_path(path_obj, pbuf)) return mk_fs_err(FS_INVALID_INPUT);
  int flags = O_WRONLY | O_CREAT | O_TRUNC | O_NONBLOCK | O_NOCTTY | O_CLOEXEC;
  int fd = open_retry(pbuf, flags, 0666);
  if (fd < 0) return map_errno(errno, MAP_DEV_INVALID);
  struct stat st;
  if (fstat(fd, &st) != 0) {
    int e = errno;
    close_ignore(fd);
    return mk_io_err(e);
  }
  if (S_ISDIR(st.st_mode)) {
    close_ignore(fd);
    return mk_fs_err(FS_IS_DIR);
  }
  if (!S_ISREG(st.st_mode)) {
    close_ignore(fd);
    return mk_fs_err(FS_INVALID_INPUT);
  }
  size_t len = lean_sarray_size(data_obj);
  const uint8_t *buf = lean_sarray_cptr(data_obj);
  size_t off = 0;
  while (off < len) {
    size_t rem = len - off;
    size_t chunk = rem > (size_t)SSIZE_MAX ? (size_t)SSIZE_MAX : rem;
    ssize_t put = write(fd, buf + off, chunk);
    if (put < 0) {
      int e = errno;
      if (e == EINTR) continue;
      close_ignore(fd);
      return mk_io_err(e);
    }
    if (put == 0 || (size_t)put > chunk) {
      close_ignore(fd);
      return mk_io_err(EIO);
    }
    off += (size_t)put;
  }
  int cerr = close_checked(fd);
  if (cerr != 0) return mk_io_err(cerr);
  return mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanswe_fs_mkdir(b_lean_obj_arg path_obj) {
  char pbuf[FS_PATH_LIMIT];
  if (!validate_mut_abs_path(path_obj, pbuf)) return mk_fs_err(FS_INVALID_INPUT);
  if (mkdir(pbuf, 0777) != 0) return map_errno(errno, MAP_NONE);
  return mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanswe_fs_unlink(b_lean_obj_arg path_obj) {
  char pbuf[FS_PATH_LIMIT];
  if (!validate_mut_abs_path(path_obj, pbuf)) return mk_fs_err(FS_INVALID_INPUT);
  if (unlink(pbuf) != 0) return map_errno(errno, MAP_ALLOW_BUSY);
  return mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanswe_fs_rmdir(b_lean_obj_arg path_obj) {
  char pbuf[FS_PATH_LIMIT];
  if (!validate_mut_abs_path(path_obj, pbuf)) return mk_fs_err(FS_INVALID_INPUT);
  if (rmdir(pbuf) != 0) return map_errno(errno, MAP_EEXIST_NOT_EMPTY | MAP_ALLOW_BUSY);
  return mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanswe_fs_rename(b_lean_obj_arg src_obj, b_lean_obj_arg dst_obj) {
  char sbuf[FS_PATH_LIMIT];
  char dbuf[FS_PATH_LIMIT];
  if (!validate_mut_abs_path(src_obj, sbuf)) return mk_fs_err(FS_INVALID_INPUT);
  if (!validate_mut_abs_path(dst_obj, dbuf)) return mk_fs_err(FS_INVALID_INPUT);
  if (rename(sbuf, dbuf) != 0) return map_errno(errno, MAP_EEXIST_NOT_EMPTY | MAP_ALLOW_BUSY);
  return mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanswe_fs_list_dir(b_lean_obj_arg path_obj) {
  char pbuf[FS_PATH_LIMIT];
  if (!validate_abs_path(path_obj, pbuf)) return mk_fs_err(FS_INVALID_INPUT);
  int fd = open_retry(pbuf, O_RDONLY | O_DIRECTORY | O_CLOEXEC, 0);
  if (fd < 0) return map_errno(errno, MAP_NONE);
  DIR *dir = fdopendir(fd);
  if (dir == NULL) {
    int e = errno;
    close_ignore(fd);
    return mk_io_err(e);
  }
  lean_obj_res out = lean_mk_empty_array();
  for (;;) {
    errno = 0;
    struct dirent *ent = readdir(dir);
    if (ent == NULL) {
      int e = errno;
      if (e != 0) {
        (void)closedir(dir);
        lean_dec_ref(out);
        return mk_io_err(e);
      }
      break;
    }
    if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) continue;
    out = lean_array_push(out, copy_bytes(ent->d_name, strlen(ent->d_name)));
  }
  if (closedir(dir) != 0) {
    int e = errno;
    if (e != EINTR) {
      lean_dec_ref(out);
      return mk_io_err(e);
    }
  }
  return mk_ok(out);
}

static lean_obj_res do_stat(b_lean_obj_arg path_obj, int follow) {
  char pbuf[FS_PATH_LIMIT];
  if (!validate_abs_path(path_obj, pbuf)) return mk_fs_err(FS_INVALID_INPUT);
  struct stat st;
  int rc = follow ? stat(pbuf, &st) : lstat(pbuf, &st);
  if (rc != 0) return map_errno(errno, MAP_NONE);
  uint32_t mode = (uint32_t)(st.st_mode & 07777);
  uint64_t sz = st.st_size > 0 ? (uint64_t)st.st_size : 0u;
  lean_obj_res info;
  if (S_ISREG(st.st_mode)) {
    info = lean_alloc_ctor(0, 1, sizeof(uint32_t));
    lean_ctor_set(info, 0, lean_uint64_to_nat(sz));
    lean_ctor_set_uint32(info, sizeof(void *), mode);
  } else if (S_ISDIR(st.st_mode)) {
    info = lean_alloc_ctor(1, 0, sizeof(uint32_t));
    lean_ctor_set_uint32(info, 0, mode);
  } else if (S_ISLNK(st.st_mode)) {
    info = lean_alloc_ctor(2, 1, 0);
    lean_ctor_set(info, 0, lean_uint64_to_nat(sz));
  } else {
    info = lean_alloc_ctor(3, 0, sizeof(uint32_t));
    lean_ctor_set_uint32(info, 0, mode);
  }
  return mk_ok(info);
}

LEAN_EXPORT lean_obj_res leanswe_fs_stat(b_lean_obj_arg path_obj) {
  return do_stat(path_obj, 1);
}

LEAN_EXPORT lean_obj_res leanswe_fs_lstat(b_lean_obj_arg path_obj) {
  return do_stat(path_obj, 0);
}

LEAN_EXPORT lean_obj_res leanswe_fs_symlink(
    b_lean_obj_arg target_obj, b_lean_obj_arg link_obj) {
  char tbuf[FS_PATH_LIMIT];
  char lbuf[FS_PATH_LIMIT];
  if (!validate_symlink_target(target_obj, tbuf)) return mk_fs_err(FS_INVALID_INPUT);
  if (!validate_mut_abs_path(link_obj, lbuf)) return mk_fs_err(FS_INVALID_INPUT);
  if (symlink(tbuf, lbuf) != 0) return map_errno(errno, MAP_NONE);
  return mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanswe_fs_read_link(b_lean_obj_arg path_obj) {
  char pbuf[FS_PATH_LIMIT];
  if (!validate_abs_path(path_obj, pbuf)) return mk_fs_err(FS_INVALID_INPUT);
  size_t cap = FS_PATH_LIMIT;
  char *buf = malloc(cap);
  if (buf == NULL) return mk_io_err(ENOMEM);
  for (;;) {
    ssize_t n = readlink(pbuf, buf, cap);
    if (n < 0) {
      int e = errno;
      free(buf);
      return map_errno(e, MAP_NONE);
    }
    if ((size_t)n > cap) {
      free(buf);
      return mk_io_err(EIO);
    }
    if ((size_t)n < cap) {
      lean_obj_res out = copy_bytes(buf, (size_t)n);
      free(buf);
      return mk_ok(out);
    }
    if (cap == (size_t)INT_MAX) {
      free(buf);
      return mk_io_err(ENOMEM);
    }
    size_t next_cap = (cap > (size_t)INT_MAX / 2) ? (size_t)INT_MAX : cap * 2;
    char *next = realloc(buf, next_cap);
    if (next == NULL) {
      free(buf);
      return mk_io_err(ENOMEM);
    }
    buf = next;
    cap = next_cap;
  }
}

LEAN_EXPORT lean_obj_res leanswe_fs_chmod(b_lean_obj_arg path_obj, uint32_t mode) {
  char pbuf[FS_PATH_LIMIT];
  if (mode > 07777u || !validate_abs_path(path_obj, pbuf)) return mk_fs_err(FS_INVALID_INPUT);
  if (chmod(pbuf, (mode_t)mode) != 0) return map_errno(errno, MAP_NONE);
  return mk_ok(lean_box(0));
}
