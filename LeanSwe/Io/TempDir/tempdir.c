#define _GNU_SOURCE

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <lean/lean.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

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
  FS_BUSY = 9,
};

struct rm_frame {
  char *name;
  int dir_fd;
  DIR *dp;
  int removed_any;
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

static lean_obj_res map_errno(int err, int is_rmdir) {
  switch (err) {
    case ENOENT:
      return mk_fs_err(FS_NOT_FOUND);
    case EEXIST:
      return mk_fs_err(is_rmdir != 0 ? FS_NOT_EMPTY : FS_ALREADY_EXISTS);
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
    case EXDEV:
      return mk_fs_err(FS_CROSS_DEVICE);
    case EBUSY:
      return mk_fs_err(FS_BUSY);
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

static int push_frame(struct rm_frame **stack, size_t *len, size_t *cap,
                      char *name, int dir_fd, DIR *dp) {
  if (*len == *cap) {
    size_t next_cap = *cap == 0 ? 16 : (*cap > SIZE_MAX / 2 ? 0 : *cap * 2);
    if (next_cap == 0 || next_cap > SIZE_MAX / sizeof(**stack)) return 0;
    struct rm_frame *next = realloc(*stack, next_cap * sizeof(**stack));
    if (next == NULL) return 0;
    *stack = next;
    *cap = next_cap;
  }
  (*stack)[*len].name = name;
  (*stack)[*len].dir_fd = dir_fd;
  (*stack)[*len].dp = dp;
  (*stack)[*len].removed_any = 0;
  (*len)++;
  return 1;
}

static void close_frame(struct rm_frame *f) {
  if (f->dp != NULL) {
    (void)closedir(f->dp);
  } else if (f->dir_fd >= 0) {
    (void)close(f->dir_fd);
  }
  f->dp = NULL;
  f->dir_fd = -1;
}

static int evict_oldest(struct rm_frame *stack, size_t limit, size_t skip_idx) {
  for (size_t k = 0; k < limit; k++) {
    if (k == skip_idx) continue;
    if (stack[k].dp != NULL || stack[k].dir_fd >= 0) {
      close_frame(&stack[k]);
      return 1;
    }
  }
  return 0;
}

static int openat_bounded(int dirfd, const char *name, int flags,
                          struct rm_frame *stack, size_t evict_limit, size_t skip_idx) {
  for (;;) {
    int fd;
    do {
      fd = openat(dirfd, name, flags);
    } while (fd < 0 && errno == EINTR);
    if (fd >= 0) return fd;
    int err = errno;
    if ((err == EMFILE || err == ENFILE) && evict_oldest(stack, evict_limit, skip_idx)) {
      continue;
    }
    errno = err;
    return -1;
  }
}

static int open_ancestor_fd(int root_parent_fd, struct rm_frame *stack, size_t count,
                            size_t evict_limit, int *err_out) {
  if (count == 0) return root_parent_fd;
  size_t start = 0;
  int cur = root_parent_fd;
  for (size_t i = count; i > 0; i--) {
    if (stack[i - 1].dir_fd >= 0) {
      cur = stack[i - 1].dir_fd;
      start = i;
      break;
    }
  }
  for (size_t k = start; k < count; k++) {
    size_t skip_idx = k == 0 ? evict_limit : k - 1;
    int next = openat_bounded(cur, stack[k].name, O_PATH | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC,
                              stack, evict_limit, skip_idx);
    if (next < 0) {
      *err_out = errno;
      return -1;
    }
    stack[k].dir_fd = next;
    cur = next;
  }
  return cur;
}

static int enter_dir(int root_parent_fd, struct rm_frame **stack, size_t *len, size_t *cap,
                     const char *name, int *removed, int *err_out, int *is_rmdir, int *raw_io) {
  *removed = 0;
  int parent_fd = *len == 0 ? root_parent_fd : (*stack)[*len - 1].dir_fd;
  if (unlinkat(parent_fd, name, AT_REMOVEDIR) == 0) {
    *removed = 1;
    return 1;
  }
  int err = errno;
  if (err != ENOTEMPTY && err != EEXIST) {
    *err_out = err;
    *is_rmdir = 1;
    return 0;
  }
  size_t evict_keep_top = *len > 0 ? *len - 1 : 0;
  int dfd = openat_bounded(parent_fd, name, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC,
                           *stack, evict_keep_top, evict_keep_top);
  if (dfd < 0) {
    *err_out = errno;
    return 0;
  }
  DIR *dp = fdopendir(dfd);
  if (dp == NULL) {
    *err_out = errno;
    (void)close(dfd);
    *raw_io = 1;
    return 0;
  }
  char *copy = strdup(name);
  if (copy == NULL || !push_frame(stack, len, cap, copy, dfd, dp)) {
    (void)closedir(dp);
    free(copy);
    *err_out = ENOMEM;
    *raw_io = 1;
    return 0;
  }
  return 1;
}

LEAN_EXPORT lean_obj_res leanswe_tempdir_mkdir(b_lean_obj_arg path_obj) {
  char pbuf[TEMPDIR_PATH_LIMIT];
  if (!validate_mut_abs_path(path_obj, pbuf)) return mk_fs_err(FS_INVALID_INPUT);
  if (mkdir(pbuf, 0700) != 0) return map_errno(errno, 0);
  return mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanswe_tempdir_remove_tree(b_lean_obj_arg path_obj) {
  char pbuf[TEMPDIR_PATH_LIMIT];
  if (!validate_mut_abs_path(path_obj, pbuf)) return mk_fs_err(FS_INVALID_INPUT);
  char *slash = strrchr(pbuf, '/');
  const char *parent;
  const char *base;
  if (slash == pbuf) {
    parent = "/";
    base = pbuf + 1;
  } else {
    *slash = '\0';
    parent = pbuf;
    base = slash + 1;
  }
  int parent_fd;
  do {
    parent_fd = open(parent, O_PATH | O_DIRECTORY | O_CLOEXEC);
  } while (parent_fd < 0 && errno == EINTR);
  if (parent_fd < 0) return map_errno(errno, 0);
  struct stat st;
  if (fstatat(parent_fd, base, &st, AT_SYMLINK_NOFOLLOW) != 0) {
    int err = errno;
    (void)close(parent_fd);
    return map_errno(err, 0);
  }
  if (!S_ISDIR(st.st_mode)) {
    int rc = unlinkat(parent_fd, base, 0);
    int err = errno;
    (void)close(parent_fd);
    return rc == 0 ? mk_ok(lean_box(0)) : map_errno(err, 0);
  }
  struct rm_frame *stack = NULL;
  size_t len = 0;
  size_t cap = 0;
  int err = 0;
  int is_rmdir = 0;
  int raw_io = 0;
  int root_removed = 0;
  if (!enter_dir(parent_fd, &stack, &len, &cap, base, &root_removed, &err, &is_rmdir, &raw_io)) {
    goto fail;
  }
  while (len > 0) {
    if (stack[len - 1].dp == NULL) {
      close_frame(&stack[len - 1]);
      int anc_fd = open_ancestor_fd(parent_fd, stack, len - 1, len - 1, &err);
      if (anc_fd < 0) goto fail;
      size_t anc_skip = len >= 2 ? len - 2 : 0;
      int rdfd = openat_bounded(anc_fd, stack[len - 1].name,
                                O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC,
                                stack, len - 1, anc_skip);
      if (rdfd < 0) {
        err = errno;
        goto fail;
      }
      DIR *rdp = fdopendir(rdfd);
      if (rdp == NULL) {
        err = errno;
        (void)close(rdfd);
        raw_io = 1;
        goto fail;
      }
      stack[len - 1].dir_fd = rdfd;
      stack[len - 1].dp = rdp;
      stack[len - 1].removed_any = 0;
    }
    struct rm_frame *f = &stack[len - 1];
    errno = 0;
    struct dirent *ent = readdir(f->dp);
    if (ent == NULL) {
      if (errno != 0) {
        err = errno;
        raw_io = 1;
        goto fail;
      }
      int par_fd = open_ancestor_fd(parent_fd, stack, len - 1, len, &err);
      if (par_fd < 0) goto fail;
      if (unlinkat(par_fd, stack[len - 1].name, AT_REMOVEDIR) == 0) {
        close_frame(&stack[len - 1]);
        free(stack[len - 1].name);
        len--;
        if (len > 0 && stack[len - 1].dp != NULL) stack[len - 1].removed_any = 1;
        continue;
      }
      err = errno;
      if ((err == ENOTEMPTY || err == EEXIST) && stack[len - 1].removed_any) {
        stack[len - 1].removed_any = 0;
        if (stack[len - 1].dp != NULL) rewinddir(stack[len - 1].dp);
        continue;
      }
      is_rmdir = 1;
      goto fail;
    }
    if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) continue;
    int dfd = f->dir_fd;
    struct stat cst;
    if (fstatat(dfd, ent->d_name, &cst, AT_SYMLINK_NOFOLLOW) != 0) {
      err = errno;
      goto fail;
    }
    if (!S_ISDIR(cst.st_mode)) {
      if (unlinkat(dfd, ent->d_name, 0) != 0) {
        err = errno;
        goto fail;
      }
      stack[len - 1].removed_any = 1;
      continue;
    }
    int child_removed = 0;
    if (!enter_dir(parent_fd, &stack, &len, &cap, ent->d_name, &child_removed, &err, &is_rmdir,
                   &raw_io)) {
      goto fail;
    }
    if (child_removed) stack[len - 1].removed_any = 1;
  }
  free(stack);
  (void)close(parent_fd);
  return mk_ok(lean_box(0));

fail:
  while (len > 0) {
    len--;
    close_frame(&stack[len]);
    free(stack[len].name);
  }
  free(stack);
  (void)close(parent_fd);
  return raw_io ? mk_io_err(err) : map_errno(err, is_rmdir);
}
