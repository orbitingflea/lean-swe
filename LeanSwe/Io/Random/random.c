#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <sys/random.h>
#include <lean/lean.h>

#define RANDOM_BYTES_LIMIT (1ULL << 62)

_Static_assert(sizeof(size_t) >= sizeof(uint64_t), "64-bit size_t");
_Static_assert((uint64_t)SSIZE_MAX >= RANDOM_BYTES_LIMIT, "64-bit ssize_t");

static inline lean_obj_res mk_errno_err(int err) {
    return lean_io_result_mk_error(lean_decode_io_error(err != 0 ? err : EIO, NULL));
}

LEAN_EXPORT lean_obj_res leanswe_random_bytes(b_lean_obj_arg n_obj) {
    if (!lean_is_scalar(n_obj)) {
        return mk_errno_err(EINVAL);
    }
    size_t len = lean_unbox(n_obj);
    if (len >= (size_t)RANDOM_BYTES_LIMIT) {
        return mk_errno_err(EINVAL);
    }
    lean_obj_res arr = lean_alloc_sarray(1, len, len);
    uint8_t *buf = lean_sarray_cptr(arr);
    size_t off = 0;
    while (off < len) {
        size_t rem = len - off;
        ssize_t got = getrandom(buf + off, rem, 0);
        if (got < 0) {
            if (errno == EINTR) {
                continue;
            }
            int err = errno;
            lean_dec_ref(arr);
            return mk_errno_err(err);
        }
        if (got == 0 || (size_t)got > rem) {
            lean_dec_ref(arr);
            return mk_errno_err(EIO);
        }
        off += (size_t)got;
    }
    return lean_io_result_mk_ok(arr);
}
