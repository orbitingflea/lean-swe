#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <sys/random.h>
#include <lean/lean.h>

static inline lean_obj_res mk_errno_err(int err) {
    return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
}

LEAN_EXPORT lean_obj_res leanswe_random_bytes(b_lean_obj_arg n_obj) {
    if (!lean_is_scalar(n_obj)) {
        return mk_errno_err(ENOMEM);
    }
    size_t len = lean_unbox(n_obj);
    if (lean_alloc_sarray_would_overflow(1, len)) {
        return mk_errno_err(ENOMEM);
    }
    lean_obj_res arr = lean_alloc_sarray(1, len, len);
    uint8_t *buf = lean_sarray_cptr(arr);
    size_t off = 0;
    while (off < len) {
        size_t rem = len - off;
        size_t chunk = rem > (size_t)SSIZE_MAX ? (size_t)SSIZE_MAX : rem;
        ssize_t got = getrandom(buf + off, chunk, 0);
        if (got < 0) {
            if (errno == EINTR) {
                continue;
            }
            int err = errno;
            lean_dec_ref(arr);
            return mk_errno_err(err);
        }
        if (got == 0 || (size_t)got > chunk) {
            lean_dec_ref(arr);
            return mk_errno_err(EIO);
        }
        off += (size_t)got;
    }
    return lean_io_result_mk_ok(arr);
}
