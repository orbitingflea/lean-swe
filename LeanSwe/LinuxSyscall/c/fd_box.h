#ifndef LEANSWE_LINUX_FD_BOX_H
#define LEANSWE_LINUX_FD_BOX_H

#include <errno.h>
#include <pthread.h>
#include <stdint.h>

/** Mutex-guarded file descriptor backing opaque `LeanSwe.LinuxSyscall.RawFd` handles. */
typedef struct {
  pthread_mutex_t mu;
  int fd;
  uint32_t in_use;
  uint8_t closed;
} LeanFdBox;

/** Pin `box` across a syscall/fork boundary so concurrent closes return `EBADF`/`EBUSY`. */
static inline int leanswe_fd_box_pin(LeanFdBox *box, int *out_fd) {
  pthread_mutex_lock(&box->mu);
  if (box->closed || box->fd < 0) {
    pthread_mutex_unlock(&box->mu);
    return EBADF;
  }
  if (box->in_use == UINT32_MAX) {
    pthread_mutex_unlock(&box->mu);
    return EOVERFLOW;
  }
  box->in_use++;
  *out_fd = box->fd;
  pthread_mutex_unlock(&box->mu);
  return 0;
}

/** Release one pin acquired by `leanswe_fd_box_pin`. */
static inline void leanswe_fd_box_unpin(LeanFdBox *box) {
  pthread_mutex_lock(&box->mu);
  if (box->in_use > 0u) {
    box->in_use--;
  }
  pthread_mutex_unlock(&box->mu);
}

#endif
