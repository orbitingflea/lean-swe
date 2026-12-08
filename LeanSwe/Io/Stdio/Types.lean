namespace LeanSwe.Io.Stdio

inductive StdioError where
  | closed
  deriving BEq, DecidableEq, Repr, Inhabited

end LeanSwe.Io.Stdio
