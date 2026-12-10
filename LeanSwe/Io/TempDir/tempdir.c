#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <lean/lean.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include <sys/stat.h>

#define TEMPDIR_PATH_LIMIT 4096u
#define TEMPDIR_SEG_LIMIT 255u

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

static lean_obj_res map_errno(int err) {
  switch (err) {
    case ENOENT:
      return mk_fs_err(FS_NOT_FOUND);
    case EEXIST:
      return mk_fs_err(FS_ALREADY_EXISTS);
    case ENOTDIR:
      return mk_fs_err(FS_NOT_DIR);
    case EACCES:
    case EPERM:
      return mk_fs_err(FS_PERMISSION_DENIED);
    case ELOOP:
      return mk_fs_err(FS_SYMLINK_LOOP);
    case EINVAL:
    case ENAMETOOLONG:
      return mk_fs_err(FS_INVALID_INPUT);
    default:
      return mk_io_err(err);
  }
}

static int validate_mut_abs_path(b_lean_obj_arg path_obj, char out[TEMPDIR_PATH_LIMIT]) {
  size_t len = lean_sarray_size(path_obj);
  if (len <= 1 || len >= TEMPDIR_PATH_LIMIT) return 0;
  const uint8_t *p = lean_sarray_cptr(path_obj);
  if (p[0] != '/' || p[len - 1] == '/') return 0;
  size_t i = 1;
  while (i < len) {
    size_t start = i;
    while (i < len && p[i] != '/') {
      if (p[i] == 0) return 0;
      i++;
    }
    size_t slen = i - start;
    if (slen == 0 || slen > TEMPDIR_SEG_LIMIT) return 0;
    if (slen == 1 && p[start] == '.') return 0;
    if (slen == 2 && p[start] == '.' && p[start + 1] == '.') return 0;
    if (i < len) i++;
  }
  memcpy(out, p, len);
  out[len] = '\0';
  return 1;
}

LEAN_EXPORT lean_obj_res leanswe_tempdir_mkdir(b_lean_obj_arg path_obj) {
  char pbuf[TEMPDIR_PATH_LIMIT];
  if (!validate_mut_abs_path(path_obj, pbuf)) return mk_fs_err(FS_INVALID_INPUT);
  if (mkdir(pbuf, 0700) != 0) return map_errno(errno);
  return mk_ok(lean_box(0));
}
