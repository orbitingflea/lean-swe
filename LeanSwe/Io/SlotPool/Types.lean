namespace LeanSwe.Io.SlotPool

inductive SlotPoolError where
  | invalidInput
  | notFound
  | permissionDenied
  | notDir
  | symlinkLoop
  | unsupported
  deriving BEq, DecidableEq, Repr, Inhabited

structure PoolConfig where
  poolDir : ByteArray
  totalSlots : Nat
  pollIntervalMs : Nat := 50
  deriving BEq, DecidableEq, Inhabited

inductive WaitPolicy where
  | noWait
  | waitUpTo (timeoutMs : Nat)
  | waitForever
  deriving BEq, DecidableEq, Repr, Inhabited

inductive LeaseOutcome (α : Type) where
  | leased (slotIndex : Nat) (value : α)
  | noSlot
  deriving BEq, DecidableEq, Repr

end LeanSwe.Io.SlotPool
