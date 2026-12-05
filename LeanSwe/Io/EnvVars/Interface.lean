namespace LeanSwe.Io.EnvVars

@[extern "leanswe_envvars_list"]
private opaque rawListEnv : BaseIO (Array (ByteArray × ByteArray))

@[extern "leanswe_envvars_get"]
private opaque rawGetEnv (key : @& ByteArray) : BaseIO (Option ByteArray)

/-- Return valid `(key, value)` entries in order, split at the first `'='`; skips malformed ones. -/
def listEnv : BaseIO (Array (ByteArray × ByteArray)) := rawListEnv

/-- Return the first value matching `key`, or `none` if absent, empty, or containing `'='`/NUL. -/
def getEnv (key : ByteArray) : BaseIO (Option ByteArray) := rawGetEnv key

end LeanSwe.Io.EnvVars
