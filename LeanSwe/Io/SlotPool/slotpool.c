#define _GNU_SOURCE

#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <lean/lean.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#define SLOTPOOL_PATH_LIMIT 4096u
#define SLOTPOOL_SEG_LIMIT 255u
#define SLOTPOOL_MAX_RACE_RETRIES 4u
#define SLOTPOOL_NSEC_PER_SEC 1000000000L
#define SLOTPOOL_MSEC_PER_SEC 1000ULL
#define SLOTPOOL_NSEC_PER_MSEC 1000000ULL

_Static_assert(sizeof(time_t) == sizeof(int64_t) && (time_t)-1 < 0, "64-bit signed time_t");

enum slot_err {
  SLOT_INVALID_INPUT = 0,
  SLOT_NOT_FOUND = 1,
  SLOT_PERMISSION_DENIED = 2,
  SLOT_NOT_DIR = 3,
  SLOT_SYMLINK_LOOP = 4,
  SLOT_UNSUPPORTED = 5,
};

static lean_obj_res mk_io_err(int err) {
  return lean_io_result_mk_error(lean_decode_io_error(err > 0 ? err : EIO, NULL));
}

static lean_obj_res mk_slot_err(enum slot_err tag) {
  lean_obj_res r = lean_alloc_ctor(0, 1, 0);
  lean_ctor_set(r, 0, lean_box((size_t)tag));
  return lean_io_result_mk_ok(r);
}

static lean_obj_res mk_ok_none(void) {
  lean_obj_res r = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(r, 0, lean_box(0));
  return lean_io_result_mk_ok(r);
}

static lean_obj_res mk_ok_some_lease(uint64_t slot_idx, uint32_t fd) {
  lean_obj_res pair = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(pair, 0, lean_uint64_to_nat(slot_idx));
  lean_ctor_set(pair, 1, lean_box_uint32(fd));
  lean_obj_res some = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(some, 0, pair);
  lean_obj_res ok = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(ok, 0, some);
  return lean_io_result_mk_ok(ok);
}

static lean_obj_res map_errno(int err) {
  switch (err) {
    case ENOENT:
      return mk_slot_err(SLOT_NOT_FOUND);
    case ENOTDIR:
      return mk_slot_err(SLOT_NOT_DIR);
    case EACCES:
    case EPERM:
      return mk_slot_err(SLOT_PERMISSION_DENIED);
    case ELOOP:
      return mk_slot_err(SLOT_SYMLINK_LOOP);
    case EOPNOTSUPP:
    case ENOLCK:
    case ENOSYS:
      return mk_slot_err(SLOT_UNSUPPORTED);
    case EINVAL:
    case ENAMETOOLONG:
      return mk_slot_err(SLOT_INVALID_INPUT);
    default:
      return mk_io_err(err);
  }
}

static int validate_abs_path(b_lean_obj_arg path_obj, char out[SLOTPOOL_PATH_LIMIT],
                             size_t *len_out) {
  size_t len = lean_sarray_size(path_obj);
  if (len == 0 || len >= SLOTPOOL_PATH_LIMIT) return 0;
  const uint8_t *p = lean_sarray_cptr(path_obj);
  if (p[0] != '/') return 0;
  if (len == 1) {
    out[0] = '/';
    out[1] = '\0';
    *len_out = 1;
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
    if (slen == 0 || slen > SLOTPOOL_SEG_LIMIT) return 0;
    if (slen == 1 && p[start] == '.') return 0;
    if (slen == 2 && p[start] == '.' && p[start + 1] == '.') return 0;
    if (i < len) i++;
  }
  memcpy(out, p, len);
  out[len] = '\0';
  *len_out = len;
  return 1;
}

static int open_dir_path(const char *pbuf) {
  int fd;
  do {
    fd = open(pbuf, O_PATH | O_DIRECTORY | O_CLOEXEC);
  } while (fd < 0 && errno == EINTR);
  return fd;
}

static int openat_eintr(int dirfd, const char *name, int flags, mode_t mode) {
  int fd;
  do {
    fd = openat(dirfd, name, flags, mode);
  } while (fd < 0 && errno == EINTR);
  return fd;
}

static int mkdir_eintr(const char *path) {
  int rc;
  do {
    rc = mkdir(path, 0777);
  } while (rc != 0 && errno == EINTR);
  return (rc == 0 || errno == EEXIST) ? 0 : errno;
}

static int mkdir_p(char *pbuf, size_t len) {
  for (size_t i = 1; i < len; i++) {
    if (pbuf[i] == '/') {
      pbuf[i] = '\0';
      int err = mkdir_eintr(pbuf);
      pbuf[i] = '/';
      if (err != 0) return err;
    }
  }
  return len > 1 ? mkdir_eintr(pbuf) : 0;
}

static int read_mono(struct timespec *ts) {
  if (clock_gettime(CLOCK_MONOTONIC, ts) != 0) return 0;
  if (ts->tv_sec < 0 || ts->tv_nsec < 0 || ts->tv_nsec >= SLOTPOOL_NSEC_PER_SEC) {
    errno = EIO;
    return 0;
  }
  return 1;
}

static int ts_ge(struct timespec a, struct timespec b) {
  return a.tv_sec > b.tv_sec || (a.tv_sec == b.tv_sec && a.tv_nsec >= b.tv_nsec);
}

static struct timespec add_timeout_ms(struct timespec start, uint64_t timeout_ms) {
  uint64_t add_sec = timeout_ms / SLOTPOOL_MSEC_PER_SEC;
  uint64_t add_nsec = (timeout_ms % SLOTPOOL_MSEC_PER_SEC) * SLOTPOOL_NSEC_PER_MSEC;
  uint64_t total_nsec = (uint64_t)start.tv_nsec + add_nsec;
  if (total_nsec >= (uint64_t)SLOTPOOL_NSEC_PER_SEC) {
    total_nsec -= (uint64_t)SLOTPOOL_NSEC_PER_SEC;
    add_sec += 1ULL;
  }
  uint64_t start_sec = (uint64_t)start.tv_sec;
  uint64_t max_sec = (uint64_t)INT64_MAX;
  struct timespec out;
  if (add_sec > max_sec - start_sec) {
    out.tv_sec = (time_t)INT64_MAX;
    out.tv_nsec = SLOTPOOL_NSEC_PER_SEC - 1L;
  } else {
    out.tv_sec = (time_t)(start_sec + add_sec);
    out.tv_nsec = (long)total_nsec;
  }
  return out;
}

static int open_slot_file(int dirfd, const char *name, int *fd_out, struct stat *st_out,
                          lean_obj_res *err_out) {
  int fd = openat_eintr(
      dirfd, name, O_RDWR | O_CREAT | O_EXCL | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC | O_NOCTTY,
      0666);
  int have_probe = 0;
  struct stat st_probe;
  if (fd < 0) {
    int err = errno;
    if (err != EEXIST) {
      *err_out = map_errno(err);
      return -1;
    }
    int pfd = openat_eintr(dirfd, name, O_PATH | O_NOFOLLOW | O_CLOEXEC, 0);
    if (pfd < 0) {
      err = errno;
      if (err == ENOENT) return 0;
      *err_out = map_errno(err);
      return -1;
    }
    if (fstat(pfd, &st_probe) != 0) {
      err = errno;
      (void)close(pfd);
      *err_out = map_errno(err);
      return -1;
    }
    if (!S_ISREG(st_probe.st_mode)) {
      (void)close(pfd);
      *err_out = mk_slot_err(SLOT_INVALID_INPUT);
      return -1;
    }
    char proc_path[48];
    int pn = snprintf(proc_path, sizeof(proc_path), "/proc/self/fd/%d", pfd);
    if (pn < 0 || (size_t)pn >= sizeof(proc_path)) {
      (void)close(pfd);
      *err_out = mk_io_err(EIO);
      return -1;
    }
    have_probe = 1;
    do {
      fd = open(proc_path, O_RDWR | O_NONBLOCK | O_CLOEXEC | O_NOCTTY);
    } while (fd < 0 && errno == EINTR);
    if (fd < 0) {
      err = errno;
      (void)close(pfd);
      if (err == ENOENT) {
        *err_out = mk_io_err(err);
        return -1;
      }
      if (err == ELOOP || err == EISDIR || err == ENXIO || err == ENODEV) {
        *err_out = mk_slot_err(SLOT_INVALID_INPUT);
        return -1;
      }
      *err_out = map_errno(err);
      return -1;
    }
    (void)close(pfd);
  }
  if (fstat(fd, st_out) != 0) {
    int err = errno;
    (void)close(fd);
    *err_out = map_errno(err);
    return -1;
  }
  if (!S_ISREG(st_out->st_mode)) {
    (void)close(fd);
    *err_out = mk_slot_err(SLOT_INVALID_INPUT);
    return -1;
  }
  if (have_probe && (st_out->st_dev != st_probe.st_dev || st_out->st_ino != st_probe.st_ino)) {
    (void)close(fd);
    return 0;
  }
  *fd_out = fd;
  return 1;
}

LEAN_EXPORT lean_obj_res leanswe_slotpool_acquire(b_lean_obj_arg pool_dir_obj,
                                                  uint64_t total_slots,
                                                  uint64_t poll_ms,
                                                  uint8_t mode_tag,
                                                  uint64_t timeout_ms) {
  char pbuf[SLOTPOOL_PATH_LIMIT];
  size_t plen = 0;
  if (!validate_abs_path(pool_dir_obj, pbuf, &plen) || total_slots == 0 || poll_ms == 0 ||
      mode_tag > 2) {
    return mk_slot_err(SLOT_INVALID_INPUT);
  }
  int dirfd = open_dir_path(pbuf);
  if (dirfd < 0) {
    int err = errno;
    if (err != ENOENT) return map_errno(err);
    int mk_err = mkdir_p(pbuf, plen);
    if (mk_err != 0) return map_errno(mk_err);
    dirfd = open_dir_path(pbuf);
    if (dirfd < 0) return map_errno(errno);
  }
  struct timespec deadline = {0, 0};
  if (mode_tag == 1) {
    struct timespec start;
    if (!read_mono(&start)) {
      int err = errno;
      (void)close(dirfd);
      return mk_io_err(err);
    }
    deadline = add_timeout_ms(start, timeout_ms);
  }
  for (;;) {
    for (uint64_t i = 0; i < total_slots; i++) {
      char name[32];
      int n = snprintf(name, sizeof(name), "slot-%" PRIu64 ".lock", i);
      if (n < 0 || (size_t)n >= sizeof(name)) {
        (void)close(dirfd);
        return mk_slot_err(SLOT_INVALID_INPUT);
      }
      for (unsigned attempt = 0; attempt <= SLOTPOOL_MAX_RACE_RETRIES; attempt++) {
        int fd = -1;
        struct stat st_fd;
        lean_obj_res err_res = NULL;
        int open_rc = open_slot_file(dirfd, name, &fd, &st_fd, &err_res);
        if (open_rc < 0) {
          (void)close(dirfd);
          return err_res;
        }
        if (open_rc == 0) continue;
        int frc;
        do {
          frc = flock(fd, LOCK_EX | LOCK_NB);
        } while (frc != 0 && errno == EINTR);
        if (frc != 0) {
          int err = errno;
          (void)close(fd);
          if (err == EWOULDBLOCK || err == EAGAIN) break;
          (void)close(dirfd);
          return map_errno(err);
        }
        struct stat st_path;
        if (fstatat(dirfd, name, &st_path, AT_SYMLINK_NOFOLLOW) != 0) {
          int err = errno;
          (void)close(fd);
          if (err == ENOENT) continue;
          (void)close(dirfd);
          return map_errno(err);
        }
        if (st_path.st_dev != st_fd.st_dev || st_path.st_ino != st_fd.st_ino) {
          (void)close(fd);
          continue;
        }
        if (fd < 0 || (uint64_t)fd > UINT32_MAX) {
          if (fd >= 0) (void)close(fd);
          (void)close(dirfd);
          return mk_io_err(EIO);
        }
        (void)close(dirfd);
        return mk_ok_some_lease(i, (uint32_t)fd);
      }
    }
    if (mode_tag == 0) {
      (void)close(dirfd);
      return mk_ok_none();
    }
    struct timespec now;
    if (!read_mono(&now)) {
      int err = errno;
      (void)close(dirfd);
      return mk_io_err(err);
    }
    if (mode_tag == 1 && ts_ge(now, deadline)) {
      (void)close(dirfd);
      return mk_ok_none();
    }
    struct timespec wake = add_timeout_ms(now, poll_ms);
    if (mode_tag == 1 && ts_ge(wake, deadline)) wake = deadline;
    int rc;
    while ((rc = clock_nanosleep(CLOCK_MONOTONIC, TIMER_ABSTIME, &wake, NULL)) == EINTR) {}
    if (rc != 0) {
      (void)close(dirfd);
      return mk_io_err(rc);
    }
  }
}

LEAN_EXPORT lean_obj_res leanswe_slotpool_release(uint32_t fd) {
  (void)close((int)fd);
  return lean_io_result_mk_ok(lean_box(0));
}
