namespace LeanSwe.Io.EnvVars

@[extern "leanswe_envvars_list"]
private opaque rawListEnv : BaseIO (Array (ByteArray × ByteArray))

@[extern "leanswe_envvars_get"]
private opaque rawGetEnv (key : @& ByteArray) : BaseIO (Option ByteArray)

/--
Return valid `(key, value)` entries in order, split at the first `'='`; skips entries without `'='` or with an empty key.

In-process code, such as foreign C or standard library environment setters, must not mutate POSIX
`environ` during the run. Mutation breaks the constant-environment model, and concurrent mutation
risks unsynchronized data races on `environ`.
-/
def listEnv : BaseIO (Array (ByteArray × ByteArray)) := rawListEnv

/--
Return the first value matching `key`, or `none` if absent, empty, or containing `'='`/NUL.

In-process code, such as foreign C or standard library environment setters, must not mutate POSIX
`environ` during the run. Mutation breaks the constant-environment model, and concurrent mutation
risks unsynchronized data races on `environ`.
-/
def getEnv (key : ByteArray) : BaseIO (Option ByteArray) := rawGetEnv key

end LeanSwe.Io.EnvVars
