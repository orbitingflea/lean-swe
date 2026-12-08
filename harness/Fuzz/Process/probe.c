#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

extern char **environ;

#define PROBE_BUF_SIZE 8192u
#define DUAL_CHUNK_SIZE 4096u
#define FLOOD_CHUNK_SIZE 65536u

_Static_assert(sizeof(time_t) == sizeof(int64_t) && (time_t)-1 < 0,
               "time_t must be signed 64-bit");

static void sleep_for_ms(uint64_t ms) {
  struct timespec req;
  req.tv_sec = (time_t)(ms / 1000u);
  req.tv_nsec = (long)((ms % 1000u) * 1000000u);
  struct timespec rem;
  while (nanosleep(&req, &rem) < 0 && errno == EINTR) {
    req = rem;
  }
}

static void reap_child(pid_t pid) {
  while (waitpid(pid, NULL, 0) < 0 && errno == EINTR) {}
}

static int ignore_sigpipe(void) {
  struct sigaction sa;
  memset(&sa, 0, sizeof(sa));
  sa.sa_handler = SIG_IGN;
  sigemptyset(&sa.sa_mask);
  return sigaction(SIGPIPE, &sa, NULL);
}

static int open_fifo_nb(const char *path, int mode) {
  int fd;
  do {
    fd = open(path, mode | O_NONBLOCK | O_CLOEXEC);
  } while (fd < 0 && errno == EINTR);
  return fd;
}

static int pipe_above_2(int sp[2]) {
  if (pipe(sp) != 0) return -1;
  for (int i = 0; i < 2; i++) {
    if (sp[i] < 3) {
      int moved = fcntl(sp[i], F_DUPFD, 3);
      if (moved < 0) {
        (void)close(sp[0]);
        (void)close(sp[1]);
        return -1;
      }
      (void)close(sp[i]);
      sp[i] = moved;
    }
  }
  return 0;
}

static int read_sync_byte(int fd) {
  uint8_t b = 0;
  ssize_t got;
  do {
    got = read(fd, &b, 1);
  } while (got < 0 && errno == EINTR);
  return got == 1 ? 1 : 0;
}

static int write_all(int fd, const void *buf, size_t len) {
  const uint8_t *p = (const uint8_t *)buf;
  size_t off = 0;
  while (off < len) {
    ssize_t put = write(fd, p + off, len - off);
    if (put < 0) {
      if (errno == EINTR) continue;
      return -1;
    }
    if (put == 0 || (size_t)put > len - off) return -1;
    off += (size_t)put;
  }
  return 0;
}

static int parse_u64(const char *s, uint64_t *out) {
  if (s == NULL || s[0] == '\0') return 0;
  uint64_t v = 0;
  for (size_t i = 0; s[i] != '\0'; i++) {
    unsigned char c = (unsigned char)s[i];
    if (c < '0' || c > '9') return 0;
    uint64_t d = (uint64_t)(c - '0');
    if (v > (UINT64_MAX - d) / 10u) return 0;
    v = v * 10u + d;
  }
  *out = v;
  return 1;
}

static void fill_pattern(uint8_t *buf, size_t len, size_t start, unsigned shift) {
  unsigned cur = (unsigned)((start + shift) % 251u);
  for (size_t i = 0; i < len; i++) {
    buf[i] = (uint8_t)cur;
    cur++;
    if (cur == 251u) cur = 0u;
  }
}

static int cmd_echo(void) {
  uint8_t buf[PROBE_BUF_SIZE];
  for (;;) {
    ssize_t got = read(STDIN_FILENO, buf, sizeof(buf));
    if (got < 0) {
      if (errno == EINTR) continue;
      return 2;
    }
    if (got == 0) return 0;
    if (write_all(STDOUT_FILENO, buf, (size_t)got) != 0) return 3;
  }
}

static int cmd_dup_stdin(const char *chunk_s) {
  uint64_t chunk = 0;
  if (!parse_u64(chunk_s, &chunk) || chunk == 0 || chunk > PROBE_BUF_SIZE) return 2;
  int fd2 = dup(STDIN_FILENO);
  if (fd2 < 0) return 3;
  uint8_t buf[PROBE_BUF_SIZE];
  int turn = 0;
  for (;;) {
    int fd = turn == 0 ? STDIN_FILENO : fd2;
    ssize_t got = read(fd, buf, (size_t)chunk);
    if (got < 0) {
      if (errno == EINTR) continue;
      (void)close(fd2);
      return 3;
    }
    if (got == 0) break;
    if (write_all(STDOUT_FILENO, buf, (size_t)got) != 0) {
      (void)close(fd2);
      return 3;
    }
    turn ^= 1;
  }
  int other = turn == 0 ? fd2 : STDIN_FILENO;
  for (;;) {
    ssize_t tail = read(other, buf, 1u);
    if (tail < 0) {
      if (errno == EINTR) continue;
      (void)close(fd2);
      return 3;
    }
    if (tail != 0) {
      (void)close(fd2);
      return 3;
    }
    break;
  }
  if (close(fd2) != 0 && errno != EINTR) return 3;
  return 0;
}

static int cmd_fork_stdin(const char *prefix_s, const char *pause_s) {
  uint64_t prefix_u64 = 0;
  uint64_t pause_ms = 0;
  if (!parse_u64(prefix_s, &prefix_u64) || !parse_u64(pause_s, &pause_ms)) return 2;
  if (prefix_u64 > SIZE_MAX) return 2;
  size_t rem = (size_t)prefix_u64;
  uint8_t buf[PROBE_BUF_SIZE];
  while (rem > 0) {
    size_t want = rem < sizeof(buf) ? rem : sizeof(buf);
    ssize_t got = read(STDIN_FILENO, buf, want);
    if (got < 0) {
      if (errno == EINTR) continue;
      return 3;
    }
    if (got == 0) break;
    if (write_all(STDOUT_FILENO, buf, (size_t)got) != 0) return 3;
    rem -= (size_t)got;
  }
  int sp[2];
  if (pipe_above_2(sp) != 0) return 3;
  pid_t ch = fork();
  if (ch < 0) {
    (void)close(sp[0]);
    (void)close(sp[1]);
    return 3;
  }
  if (ch == 0) {
    (void)close(sp[1]);
    (void)read_sync_byte(sp[0]);
    (void)close(sp[0]);
    _exit(cmd_echo());
  }
  (void)close(sp[0]);
  (void)close(STDIN_FILENO);
  if (pause_ms > 0) sleep_for_ms(pause_ms);
  (void)close(sp[1]);
  int st = 0;
  pid_t wr;
  do {
    wr = waitpid(ch, &st, 0);
  } while (wr < 0 && errno == EINTR);
  return (wr == ch && WIFEXITED(st) && WEXITSTATUS(st) == 0) ? 0 : 3;
}

static int cmd_pwd(void) {
  size_t cap = 4096u;
  char *buf = malloc(cap);
  if (buf == NULL) return 2;
  for (;;) {
    if (getcwd(buf, cap) != NULL) {
      int rc = write_all(STDOUT_FILENO, buf, strlen(buf)) == 0 ? 0 : 3;
      free(buf);
      return rc;
    }
    if (errno != ERANGE || cap > SIZE_MAX / 2u) {
      free(buf);
      return 2;
    }
    cap *= 2u;
    char *next = realloc(buf, cap);
    if (next == NULL) {
      free(buf);
      return 2;
    }
    buf = next;
  }
}

static int cmd_env(void) {
  char **env = environ;
  if (env == NULL) return 0;
  for (size_t i = 0; env[i] != NULL; i++) {
    if (write_all(STDOUT_FILENO, env[i], strlen(env[i]) + 1u) != 0) return 3;
  }
  return 0;
}

static int parse_dual_counts(const char *out_s, const char *err_s,
                             size_t *o_tot, size_t *e_tot) {
  uint64_t n_out = 0;
  uint64_t n_err = 0;
  if (!parse_u64(out_s, &n_out) || !parse_u64(err_s, &n_err)) return 0;
  if (n_out > SIZE_MAX || n_err > SIZE_MAX) return 0;
  *o_tot = (size_t)n_out;
  *e_tot = (size_t)n_err;
  return 1;
}

static int emit_dual(size_t o_tot, size_t e_tot) {
  size_t o_done = 0;
  size_t e_done = 0;
  uint8_t buf[DUAL_CHUNK_SIZE];
  while (o_done < o_tot || e_done < e_tot) {
    if (o_done < o_tot) {
      size_t n = o_tot - o_done;
      if (n > sizeof(buf)) n = sizeof(buf);
      fill_pattern(buf, n, o_done, 0u);
      if (write_all(STDOUT_FILENO, buf, n) != 0) return 3;
      o_done += n;
    }
    if (e_done < e_tot) {
      size_t n = e_tot - e_done;
      if (n > sizeof(buf)) n = sizeof(buf);
      fill_pattern(buf, n, e_done, 127u);
      if (write_all(STDERR_FILENO, buf, n) != 0) return 3;
      e_done += n;
    }
  }
  return 0;
}

static int cmd_dual(const char *out_s, const char *err_s) {
  size_t o_tot = 0;
  size_t e_tot = 0;
  if (!parse_dual_counts(out_s, err_s, &o_tot, &e_tot)) return 2;
  return emit_dual(o_tot, e_tot);
}

static int cmd_sig(const char *num_s) {
  uint64_t num = 0;
  if (!parse_u64(num_s, &num) || num == 0 || num > 64u) return 2;
  int sig = (int)num;
  struct sigaction sa;
  memset(&sa, 0, sizeof(sa));
  sa.sa_handler = SIG_DFL;
  sigemptyset(&sa.sa_mask);
  if (sigaction(sig, &sa, NULL) != 0) return 3;
  sigset_t set;
  sigemptyset(&set);
  sigaddset(&set, sig);
  if (sigprocmask(SIG_UNBLOCK, &set, NULL) != 0) return 4;
  (void)raise(sig);
  _exit(126);
}

static int cmd_close_stdin_sleep(const char *ms_s) {
  uint64_t ms = 0;
  if (!parse_u64(ms_s, &ms)) return 2;
  (void)close(STDIN_FILENO);
  sleep_for_ms(ms);
  return 0;
}

static int query_sig_state(int sig, const char **disp_out, int *blk_out, int *pnd_out) {
  struct sigaction sa;
  memset(&sa, 0, sizeof(sa));
  if (sigaction(sig, NULL, &sa) != 0) return -1;
  if ((sa.sa_flags & SA_SIGINFO) != 0) {
    *disp_out = "oth";
  } else if (sa.sa_handler == SIG_DFL) {
    *disp_out = "dfl";
  } else if (sa.sa_handler == SIG_IGN) {
    *disp_out = "ign";
  } else {
    *disp_out = "oth";
  }
  sigset_t cur;
  sigemptyset(&cur);
  if (sigprocmask(SIG_BLOCK, NULL, &cur) != 0) return -1;
  int blk = sigismember(&cur, sig);
  if (blk < 0) return -1;
  sigset_t pnd;
  sigemptyset(&pnd);
  if (sigpending(&pnd) != 0) return -1;
  int pnd_flag = sigismember(&pnd, sig);
  if (pnd_flag < 0) return -1;
  *blk_out = blk ? 1 : 0;
  *pnd_out = pnd_flag ? 1 : 0;
  return 0;
}

static int cmd_sigstate(void) {
  const char *pd = NULL;
  const char *ud = NULL;
  int pb = 0;
  int pp = 0;
  int ub = 0;
  int up = 0;
  if (query_sig_state(SIGPIPE, &pd, &pb, &pp) != 0) return 3;
  if (query_sig_state(SIGUSR1, &ud, &ub, &up) != 0) return 3;
  char buf[80];
  int n = snprintf(buf, sizeof(buf), "pipe=%s,%d,%d usr1=%s,%d,%d",
                   pd, pb, pp, ud, ub, up);
  if (n != 25) return 3;
  return write_all(STDOUT_FILENO, buf, (size_t)n) == 0 ? 0 : 3;
}

static int cmd_close_io_sleep(const char *ms_s) {
  uint64_t ms = 0;
  if (!parse_u64(ms_s, &ms)) return 2;
  (void)close(STDIN_FILENO);
  (void)close(STDOUT_FILENO);
  (void)close(STDERR_FILENO);
  sleep_for_ms(ms);
  return 0;
}

static int open_trunc(const char *path) {
  int fd;
  do {
    fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0600);
  } while (fd < 0 && errno == EINTR);
  return fd;
}

static int cmd_close_out_read_stdin(const char *path) {
  (void)close(STDOUT_FILENO);
  (void)close(STDERR_FILENO);
  int fd = open_trunc(path);
  if (fd < 0) return 2;
  uint8_t buf[PROBE_BUF_SIZE];
  for (;;) {
    ssize_t got = read(STDIN_FILENO, buf, sizeof(buf));
    if (got < 0) {
      if (errno == EINTR) continue;
      (void)close(fd);
      return 3;
    }
    if (got == 0) break;
    if (write_all(fd, buf, (size_t)got) != 0) {
      (void)close(fd);
      return 4;
    }
  }
  if (close(fd) != 0 && errno != EINTR) return 5;
  return 0;
}

static int cmd_flood_while_stdin(void) {
  pid_t w = fork();
  if (w < 0) return 2;
  if (w == 0) {
    (void)close(STDIN_FILENO);
    uint8_t chunk[FLOOD_CHUNK_SIZE];
    memset(chunk, 'F', sizeof(chunk));
    for (;;) {
      ssize_t put = write(STDOUT_FILENO, chunk, sizeof(chunk));
      if (put <= 0) {
        if (put < 0 && errno == EINTR) continue;
        _exit(0);
      }
    }
  }
  (void)close(STDOUT_FILENO);
  uint8_t buf[PROBE_BUF_SIZE];
  uint64_t total = 0;
  int read_err = 0;
  for (;;) {
    ssize_t got = read(STDIN_FILENO, buf, sizeof(buf));
    if (got < 0) {
      if (errno == EINTR) continue;
      read_err = 1;
      break;
    }
    if (got == 0) break;
    total += (uint64_t)got;
  }
  (void)kill(w, SIGKILL);
  reap_child(w);
  if (read_err) return 3;
  char msg[32];
  int n = snprintf(msg, sizeof(msg), "%llu", (unsigned long long)total);
  if (n < 0 || (size_t)n >= sizeof(msg)) return 4;
  return write_all(STDERR_FILENO, msg, (size_t)n) == 0 ? 0 : 5;
}

static int cmd_flood_out(void) {
  if (ignore_sigpipe() != 0) return 3;
  uint8_t buf[PROBE_BUF_SIZE];
  memset(buf, 'F', sizeof(buf));
  for (;;) {
    ssize_t put = write(STDOUT_FILENO, buf, sizeof(buf));
    if (put < 0) {
      if (errno == EINTR) continue;
      if (errno == EPIPE) {
        for (;;) (void)pause();
      }
      return 3;
    }
    if (put == 0 || (size_t)put > sizeof(buf)) return 3;
  }
}

static int cmd_touch(const char *path) {
  int fd = open_trunc(path);
  if (fd < 0) return 2;
  if (close(fd) != 0 && errno != EINTR) return 3;
  return 0;
}

static int cmd_touch_dual(const char *path, const char *out_s, const char *err_s) {
  size_t o_tot = 0;
  size_t e_tot = 0;
  if (!parse_dual_counts(out_s, err_s, &o_tot, &e_tot)) return 2;
  int rc = cmd_touch(path);
  if (rc != 0) return rc;
  return emit_dual(o_tot, e_tot);
}

static int cmd_touch_sleep(const char *path, const char *ms_s) {
  uint64_t ms = 0;
  if (!parse_u64(ms_s, &ms)) return 2;
  int rc = cmd_touch(path);
  if (rc != 0) return rc;
  sleep_for_ms(ms);
  return 0;
}

static int cmd_pgid(void) {
  pid_t p = getpid();
  pid_t g = getpgrp();
  if (p <= 0 || g < 0) return 3;
  char buf[64];
  int n = snprintf(buf, sizeof(buf), "%llu %llu",
                   (unsigned long long)p, (unsigned long long)g);
  if (n < 0 || (size_t)n >= sizeof(buf)) return 3;
  return write_all(STDOUT_FILENO, buf, (size_t)n) == 0 ? 0 : 3;
}

static int cmd_gc_flood_fifo(const char *fifo, const char *ms_s, const char *pe_s) {
  uint64_t ms = 0;
  if (!parse_u64(ms_s, &ms)) return 2;
  int parent_exit;
  if (strcmp(pe_s, "0") == 0) parent_exit = 0;
  else if (strcmp(pe_s, "1") == 0) parent_exit = 1;
  else return 2;
  if (fcntl(STDOUT_FILENO, F_GETFD) < 0) return 3;
  int sp[2];
  if (pipe_above_2(sp) != 0) return 3;
  int ep[2] = { -1, -1 };
  if (parent_exit == 1 && pipe_above_2(ep) != 0) {
    (void)close(sp[0]);
    (void)close(sp[1]);
    return 3;
  }
  pid_t orig_ppid = getpid();
  pid_t gc = fork();
  if (gc < 0) {
    (void)close(sp[0]);
    (void)close(sp[1]);
    if (parent_exit == 1) {
      (void)close(ep[0]);
      (void)close(ep[1]);
    }
    return 3;
  }
  if (gc == 0) {
    (void)close(sp[0]);
    if (parent_exit == 1) (void)close(ep[1]);
    int fd = open_fifo_nb(fifo, O_WRONLY);
    if (fd < 0) _exit(3);
    if (ignore_sigpipe() != 0) _exit(3);
    if (write_all(sp[1], "K", 1) != 0) _exit(3);
    (void)close(sp[1]);
    if (parent_exit == 1) {
      (void)read_sync_byte(ep[0]);
      (void)close(ep[0]);
      while (orig_ppid > 1 && getppid() == orig_ppid) sleep_for_ms(1);
    }
    uint8_t buf[PROBE_BUF_SIZE];
    memset(buf, 'F', sizeof(buf));
    for (;;) {
      ssize_t put = write(STDOUT_FILENO, buf, sizeof(buf));
      if (put < 0) {
        if (errno == EINTR) continue;
        if (errno == EPIPE) {
          sleep_for_ms(ms);
          (void)close(fd);
          _exit(0);
        }
        _exit(3);
      }
      if (put == 0 || (size_t)put > sizeof(buf)) _exit(3);
    }
  }
  (void)close(sp[1]);
  if (parent_exit == 1) (void)close(ep[0]);
  int ok = read_sync_byte(sp[0]);
  (void)close(sp[0]);
  if (!ok) {
    if (parent_exit == 1) (void)close(ep[1]);
    (void)kill(gc, SIGKILL);
    reap_child(gc);
    return 3;
  }
  (void)close(STDOUT_FILENO);
  if (parent_exit == 1) return 0;
  reap_child(gc);
  return 3;
}

static int cmd_gc_bg_fifo(const char *alive_fifo, const char *stop_fifo,
                          const char *marker, const char *ms_s) {
  uint64_t ms = 0;
  if (!parse_u64(ms_s, &ms) || ms > (uint64_t)INT_MAX) return 2;
  int sp[2];
  if (pipe_above_2(sp) != 0) return 3;
  pid_t gc = fork();
  if (gc < 0) {
    (void)close(sp[0]);
    (void)close(sp[1]);
    return 3;
  }
  if (gc == 0) {
    (void)close(sp[0]);
    (void)close(STDIN_FILENO);
    (void)close(STDOUT_FILENO);
    (void)close(STDERR_FILENO);
    int alive_fd = open_fifo_nb(alive_fifo, O_WRONLY);
    if (alive_fd < 0) _exit(3);
    int stop_fd = open_fifo_nb(stop_fifo, O_RDONLY);
    if (stop_fd < 0) _exit(3);
    if (write_all(sp[1], "K", 1) != 0) _exit(3);
    (void)close(sp[1]);
    struct pollfd pfd;
    pfd.fd = stop_fd;
    pfd.events = POLLIN;
    int prc;
    do {
      pfd.revents = 0;
      prc = poll(&pfd, 1, (int)ms);
    } while (prc < 0 && errno == EINTR);
    if (prc > 0 && (pfd.revents & POLLHUP) != 0) {
      (void)cmd_touch(marker);
    }
    (void)close(stop_fd);
    (void)close(alive_fd);
    _exit(0);
  }
  (void)close(sp[1]);
  int ok = read_sync_byte(sp[0]);
  (void)close(sp[0]);
  if (!ok) {
    reap_child(gc);
    return 3;
  }
  return 0;
}

static int escape_child_pgid(void) {
  int rp[2];
  if (pipe_above_2(rp) != 0) return -1;
  pid_t h = fork();
  if (h < 0) {
    (void)close(rp[0]);
    (void)close(rp[1]);
    return -1;
  }
  if (h == 0) {
    (void)close(rp[1]);
    (void)read_sync_byte(rp[0]);
    (void)close(rp[0]);
    _exit(0);
  }
  (void)close(rp[0]);
  int moved = (setpgid(h, h) == 0 && setpgid(0, h) == 0 && getpgrp() == h);
  (void)close(rp[1]);
  reap_child(h);
  return moved ? 0 : -1;
}

static int write_pid_line(const char *pid_file, pid_t pid, int with_nl) {
  if (pid <= 0) return -1;
  char pbuf[32];
  int n;
  if (with_nl) {
    n = snprintf(pbuf, sizeof(pbuf), "%llu\n", (unsigned long long)pid);
  } else {
    n = snprintf(pbuf, sizeof(pbuf), "%llu", (unsigned long long)pid);
  }
  if (n <= 0 || (size_t)n >= sizeof(pbuf)) return -1;
  int pfd;
  do {
    pfd = open(pid_file, O_WRONLY | O_CREAT | O_EXCL, 0600);
  } while (pfd < 0 && errno == EINTR);
  if (pfd < 0) return -1;
  if (write_all(pfd, pbuf, (size_t)n) != 0) {
    (void)close(pfd);
    (void)unlink(pid_file);
    return -1;
  }
  if (close(pfd) != 0 && errno != EINTR) {
    (void)unlink(pid_file);
    return -1;
  }
  return 0;
}

static int cmd_gc_sleep_fifo(const char *pid_file, const char *fifo,
                             const char *ms_s, const char *pe_s) {
  uint64_t ms = 0;
  if (!parse_u64(ms_s, &ms)) return 2;
  int pe;
  if (strcmp(pe_s, "0") == 0) pe = 0;
  else if (strcmp(pe_s, "1") == 0) pe = 1;
  else return 2;
  if (pe == 1 && fcntl(STDOUT_FILENO, F_GETFD) < 0) return 3;
  int sp[2];
  if (pipe_above_2(sp) != 0) return 3;
  int ep[2] = { -1, -1 };
  if (pe == 1 && pipe_above_2(ep) != 0) {
    (void)close(sp[0]);
    (void)close(sp[1]);
    return 3;
  }
  pid_t orig_ppid = getpid();
  if (orig_ppid <= 0) {
    (void)close(sp[0]);
    (void)close(sp[1]);
    if (pe == 1) {
      (void)close(ep[0]);
      (void)close(ep[1]);
    }
    return 3;
  }
  if (pe == 0) {
    (void)close(STDIN_FILENO);
    (void)close(STDOUT_FILENO);
    (void)close(STDERR_FILENO);
  }
  pid_t gc = fork();
  if (gc < 0) {
    (void)close(sp[0]);
    (void)close(sp[1]);
    if (pe == 1) {
      (void)close(ep[0]);
      (void)close(ep[1]);
    }
    return 3;
  }
  if (gc == 0) {
    (void)close(sp[0]);
    if (pe == 1) {
      (void)close(ep[1]);
      (void)close(STDIN_FILENO);
      (void)close(STDERR_FILENO);
    }
    int fd = open_fifo_nb(fifo, O_WRONLY);
    if (fd < 0) {
      (void)close(sp[1]);
      if (pe == 1) (void)close(ep[0]);
      _exit(3);
    }
    if (write_all(sp[1], "K", 1) != 0) {
      (void)close(fd);
      (void)close(sp[1]);
      if (pe == 1) (void)close(ep[0]);
      _exit(3);
    }
    (void)close(sp[1]);
    if (pe == 1) {
      (void)read_sync_byte(ep[0]);
      (void)close(ep[0]);
      while (orig_ppid > 1 && getppid() == orig_ppid) sleep_for_ms(1);
    }
    if (write_pid_line(pid_file, orig_ppid, 1) != 0) {
      (void)close(fd);
      _exit(3);
    }
    sleep_for_ms(ms);
    (void)close(fd);
    _exit(0);
  }
  (void)close(sp[1]);
  if (pe == 1) (void)close(ep[0]);
  int ok = read_sync_byte(sp[0]);
  (void)close(sp[0]);
  if (!ok) {
    if (pe == 1) (void)close(ep[1]);
    if (gc > 0) (void)kill(gc, SIGKILL);
    reap_child(gc);
    return 3;
  }
  if (pe == 1) {
    (void)close(STDOUT_FILENO);
    return 0;
  }
  int st = 0;
  pid_t wr;
  do {
    wr = waitpid(gc, &st, 0);
  } while (wr < 0 && errno == EINTR);
  return (wr == gc && WIFEXITED(st) && WEXITSTATUS(st) == 0) ? 0 : 3;
}

static int cmd_self_escape_sleep(const char *pid_file, const char *fifo, const char *ms_s) {
  uint64_t ms = 0;
  if (!parse_u64(ms_s, &ms)) return 2;
  if (escape_child_pgid() != 0) return 3;
  pid_t p = getpid();
  if (p <= 0) return 3;
  int fd = open_fifo_nb(fifo, O_WRONLY);
  if (fd < 0) return 3;
  if (write_pid_line(pid_file, p, 1) != 0) {
    (void)close(fd);
    return 3;
  }
  sleep_for_ms(ms);
  (void)close(fd);
  return 0;
}

static int cmd_self_escape_flood(const char *pid_file, const char *fifo, const char *ms_s) {
  uint64_t ms = 0;
  if (!parse_u64(ms_s, &ms)) return 2;
  if (fcntl(STDOUT_FILENO, F_GETFD) < 0) return 3;
  if (ignore_sigpipe() != 0) return 3;
  if (escape_child_pgid() != 0) return 3;
  pid_t p = getpid();
  if (p <= 0) return 3;
  int fd = open_fifo_nb(fifo, O_WRONLY);
  if (fd < 0) return 3;
  if (write_pid_line(pid_file, p, 0) != 0) {
    (void)close(fd);
    return 3;
  }
  uint8_t buf[PROBE_BUF_SIZE];
  memset(buf, 'F', sizeof(buf));
  for (;;) {
    ssize_t put = write(STDOUT_FILENO, buf, sizeof(buf));
    if (put < 0) {
      if (errno == EINTR) continue;
      if (errno == EPIPE) {
        sleep_for_ms(ms);
        (void)close(fd);
        _exit(0);
      }
      (void)unlink(pid_file);
      (void)close(fd);
      _exit(3);
    }
    if (put == 0 || (size_t)put > sizeof(buf)) {
      (void)unlink(pid_file);
      (void)close(fd);
      _exit(3);
    }
  }
}

int main(int argc, char **argv) {
  if (argc < 2) return 2;
  const char *cmd = argv[1];
  if (strcmp(cmd, "echo") == 0) return cmd_echo();
  if (strcmp(cmd, "dup_stdin") == 0 && argc == 3) return cmd_dup_stdin(argv[2]);
  if (strcmp(cmd, "fork_stdin") == 0 && argc == 4) {
    return cmd_fork_stdin(argv[2], argv[3]);
  }
  if (strcmp(cmd, "argv0") == 0) {
    return write_all(STDOUT_FILENO, argv[0], strlen(argv[0])) == 0 ? 0 : 3;
  }
  if (strcmp(cmd, "args") == 0) {
    for (int i = 2; i < argc; i++) {
      if (write_all(STDOUT_FILENO, argv[i], strlen(argv[i]) + 1u) != 0) return 3;
    }
    return 0;
  }
  if (strcmp(cmd, "pwd") == 0) return cmd_pwd();
  if (strcmp(cmd, "env") == 0) return cmd_env();
  if (strcmp(cmd, "dual") == 0 && argc == 4) return cmd_dual(argv[2], argv[3]);
  if (strcmp(cmd, "exit") == 0 && argc == 3) {
    uint64_t code = 0;
    if (!parse_u64(argv[2], &code) || code > 255u) return 2;
    return (int)code;
  }
  if (strcmp(cmd, "sig") == 0 && argc == 3) return cmd_sig(argv[2]);
  if (strcmp(cmd, "sigstate") == 0 && argc == 2) return cmd_sigstate();
  if (strcmp(cmd, "close_stdin_sleep") == 0 && argc == 3) {
    return cmd_close_stdin_sleep(argv[2]);
  }
  if (strcmp(cmd, "close_io_sleep") == 0 && argc == 3) {
    return cmd_close_io_sleep(argv[2]);
  }
  if (strcmp(cmd, "close_out_read_stdin") == 0 && argc == 3) {
    return cmd_close_out_read_stdin(argv[2]);
  }
  if (strcmp(cmd, "flood_while_stdin") == 0) return cmd_flood_while_stdin();
  if (strcmp(cmd, "flood_out") == 0 && argc == 2) return cmd_flood_out();
  if (strcmp(cmd, "touch") == 0 && argc == 3) return cmd_touch(argv[2]);
  if (strcmp(cmd, "touch_dual") == 0 && argc == 5) {
    return cmd_touch_dual(argv[2], argv[3], argv[4]);
  }
  if (strcmp(cmd, "touch_sleep") == 0 && argc == 4) {
    return cmd_touch_sleep(argv[2], argv[3]);
  }
  if (strcmp(cmd, "pgid") == 0 && argc == 2) return cmd_pgid();
  if (strcmp(cmd, "gc_flood_fifo") == 0 && argc == 5) {
    return cmd_gc_flood_fifo(argv[2], argv[3], argv[4]);
  }
  if (strcmp(cmd, "gc_bg_fifo") == 0 && argc == 6) {
    return cmd_gc_bg_fifo(argv[2], argv[3], argv[4], argv[5]);
  }
  if (strcmp(cmd, "gc_sleep_fifo") == 0 && argc == 6) {
    return cmd_gc_sleep_fifo(argv[2], argv[3], argv[4], argv[5]);
  }
  if (strcmp(cmd, "self_escape_sleep") == 0 && argc == 5) {
    return cmd_self_escape_sleep(argv[2], argv[3], argv[4]);
  }
  if (strcmp(cmd, "self_escape_flood") == 0 && argc == 5) {
    return cmd_self_escape_flood(argv[2], argv[3], argv[4]);
  }
  return 2;
}
