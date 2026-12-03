#define _POSIX_C_SOURCE 200809L

#include <lean/lean.h>
#include <stddef.h>
#include <string.h>

extern char **environ;

static lean_obj_res copy_bytes(const char *src, size_t len) {
  lean_obj_res arr = lean_alloc_sarray(1, len, len);
  if (len > 0) memcpy(lean_sarray_cptr(arr), src, len);
  return arr;
}

static const char *split_entry(const char *entry, size_t *klen_out) {
  const char *eq = strchr(entry, '=');
  if (eq == NULL || eq == entry) return NULL;
  *klen_out = (size_t)(eq - entry);
  return eq + 1;
}

LEAN_EXPORT lean_obj_res leanswe_envvars_list(void) {
  lean_obj_res out = lean_mk_empty_array();
  char **env = environ;
  if (env == NULL) return out;
  for (size_t i = 0; env[i] != NULL; i++) {
    size_t klen = 0;
    const char *val = split_entry(env[i], &klen);
    if (val == NULL) continue;
    lean_obj_res pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, copy_bytes(env[i], klen));
    lean_ctor_set(pair, 1, copy_bytes(val, strlen(val)));
    out = lean_array_push(out, pair);
  }
  return out;
}

LEAN_EXPORT lean_obj_res leanswe_envvars_get(b_lean_obj_arg key) {
  size_t klen = lean_sarray_size(key);
  const char *kbuf = (const char *)lean_sarray_cptr(key);
  if (klen == 0 || memchr(kbuf, '\0', klen) != NULL || memchr(kbuf, '=', klen) != NULL) {
    return lean_box(0);
  }
  char **env = environ;
  if (env == NULL) return lean_box(0);
  for (size_t i = 0; env[i] != NULL; i++) {
    size_t elen = 0;
    const char *val = split_entry(env[i], &elen);
    if (val != NULL && elen == klen && memcmp(env[i], kbuf, klen) == 0) {
      lean_obj_res res = lean_alloc_ctor(1, 1, 0);
      lean_ctor_set(res, 0, copy_bytes(val, strlen(val)));
      return res;
    }
  }
  return lean_box(0);
}
