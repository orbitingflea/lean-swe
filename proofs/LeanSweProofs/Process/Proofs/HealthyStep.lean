import LeanSwe.LinuxSyscall.Common.Types
import LeanSwe.LinuxSyscall.Process.Types
import LeanSweProofs.LinuxSyscall.Process.Model
import LeanSwe.LinuxSyscall.Files.Types
import LeanSweProofs.LinuxSyscall.Files.Model
import LeanSwe.LinuxSyscall.Process.Interface

namespace LeanSwe.Process.Proofs

open LeanSwe.LinuxSyscall

/-- `Files.assocErase` commutes with value mapping `Prod.map id f`. -/
theorem assocErase_map_val {α β γ : Type} [DecidableEq α]
    (xs : List (α × β)) (f : β → γ) (k : α) :
    LinuxSyscall.Files.assocErase (xs.map fun (a, b) => (a, f b)) k =
      (LinuxSyscall.Files.assocErase xs k).map fun (a, b) => (a, f b) := by
  have hInit : ([] : List (α × γ)) = ([] : List (α × β)).map fun (a, b) => (a, f b) := rfl
  unfold LinuxSyscall.Files.assocErase
  rw [hInit]
  generalize ([] : List (α × β)) = acc
  induction xs generalizing acc with
  | nil =>
    change (List.map (fun (a, b) => (a, f b)) acc).reverse =
      List.map (fun (a, b) => (a, f b)) acc.reverse
    simp [List.map_reverse]
  | cons hd rest ih =>
    rcases hd with ⟨k', v⟩
    simp only [List.map_cons]
    change (if k' == k then (acc.map fun (a, b) => (a, f b)).reverseAux (rest.map fun (a, b) => (a, f b)) else _) =
      List.map (fun (a, b) => (a, f b)) (if k' == k then acc.reverseAux rest else _)
    by_cases hEq : (k' == k) = true
    · simp [hEq, List.reverseAux_eq, List.map_reverse]
    · rw [ite_eq_right hEq, ite_eq_right hEq]
      exact ih ((k', v) :: acc)

/-- `Files.assocSet` commutes with value mapping `Prod.map id f`. -/
theorem assocSet_map_val {α β γ : Type} [DecidableEq α]
    (xs : List (α × β)) (f : β → γ) (k : α) (v : β) :
    LinuxSyscall.Files.assocSet (xs.map fun (a, b) => (a, f b)) k (f v) =
      (LinuxSyscall.Files.assocSet xs k v).map fun (a, b) => (a, f b) := by
  have hInit : ([] : List (α × γ)) = ([] : List (α × β)).map fun (a, b) => (a, f b) := rfl
  unfold LinuxSyscall.Files.assocSet
  rw [hInit]
  generalize ([] : List (α × β)) = acc
  induction xs generalizing acc with
  | nil =>
    change (acc.map fun (a, b) => (a, f b)).reverseAux [(k, f v)] =
      List.map (fun (a, b) => (a, f b)) (acc.reverseAux [(k, v)])
    simp [List.reverseAux_eq, List.map_reverse]
  | cons hd rest ih =>
    rcases hd with ⟨k', v'⟩
    simp only [List.map_cons]
    change (if k' == k then (acc.map fun (a, b) => (a, f b)).reverseAux ((k, f v) :: rest.map fun (a, b) => (a, f b)) else _) =
      List.map (fun (a, b) => (a, f b)) (if k' == k then acc.reverseAux ((k, v) :: rest) else _)
    by_cases hEq : (k' == k) = true
    · simp [hEq, List.reverseAux_eq, List.map_reverse]
    · rw [ite_eq_right hEq, ite_eq_right hEq]
      exact ih ((k', v') :: acc)

/-- Scoped refinement predicate for the `ProcessOpsM` subset (`pipe2`, `waitpid`, `kill`) consumed by `Process.SysBridge`, stated directly against canonical `LinuxSyscall.Process.healthyStep`. -/
structure RefinesHealthyProcOpsAt {S fd : Type}
    (proj : S → LinuxSyscall.Process.HealthyEnv)
    (toHid : fd → LinuxSyscall.Process.HandleId)
    (ops : LinuxSyscall.Process.ProcessOpsM (StateM S) fd) : Prop where
  /-- `pipe2` transitions via canonical `LinuxSyscall.Process.healthyStep`. -/
  pipe2_healthy : ∀ s flags, (proj s).wf = true →
    let r := (ops.pipe2 flags).run s
    LinuxSyscall.Process.healthyStep (proj s) (.pipe2 flags)
      (LinuxSyscall.Process.outcomeOfPiped (r.1.map fun p => (toHid p.1, toHid p.2))) = some (proj r.2)
  /-- `waitpid` transitions via canonical `LinuxSyscall.Process.healthyStep`. -/
  waitpid_healthy : ∀ s pid flags, (proj s).wf = true →
    let r := (ops.waitpid pid flags).run s
    LinuxSyscall.Process.healthyStep (proj s) (.waitpid pid flags)
      (LinuxSyscall.Process.outcomeOfWaited r.1) = some (proj r.2)
  /-- `kill` transitions via canonical `LinuxSyscall.Process.healthyStep`. -/
  kill_healthy : ∀ s target sig, (proj s).wf = true →
    let r := (ops.kill target sig).run s
    LinuxSyscall.Process.healthyStep (proj s) (.kill target sig)
      (LinuxSyscall.Process.outcomeOfUnit r.1) = some (proj r.2)

/-- Scoped refinement predicate for the `FilesOpsM` subset (`close`, `read`, `write`, `fstatat`, `faccessat`, `fcntl`) consumed by `Process.SysBridge`, stated directly against canonical `LinuxSyscall.Files.healthyStep`. -/
structure RefinesHealthyFilesOpsAt {S fd : Type}
    (proj : S → LinuxSyscall.Files.HealthyEnv)
    (toHid : fd → LinuxSyscall.Files.HandleId)
    (ops : LinuxSyscall.Files.FilesOpsM (StateM S) fd) : Prop where
  /-- `close` transitions via canonical `LinuxSyscall.Files.healthyStep` (excluding `EBUSY` and erasing `toHid h` from `fds`). -/
  close_healthy : ∀ s h, (proj s).wf = true →
    let r := (ops.close h).run s
    LinuxSyscall.Files.healthyStep (proj s) (.close (toHid h))
      (LinuxSyscall.Files.outcomeOfUnit r.1) = some (proj r.2)
  /-- `read` transitions via canonical `LinuxSyscall.Files.healthyStep` (permitting short pipe reads `0 ≤ chunk.size ≤ cap`, `EAGAIN`, and bounded `EINTR`). -/
  read_healthy : ∀ s h cap, (proj s).wf = true →
    let r := (ops.read h cap).run s
    LinuxSyscall.Files.healthyStep (proj s) (.read (toHid h) cap)
      (LinuxSyscall.Files.outcomeOfBytes r.1) = some (proj r.2) ∧
    (∀ bs, r.1 = .ok bs → bs.size ≤ cap.toNat)
  /-- `write` transitions via canonical `LinuxSyscall.Files.healthyStep` (permitting short pipe writes `0 ≤ n ≤ data.size`, `EAGAIN`, `EPIPE`, and bounded `EINTR`). -/
  write_healthy : ∀ s h data, (proj s).wf = true →
    let r := (ops.write h data).run s
    LinuxSyscall.Files.healthyStep (proj s) (.write (toHid h) data)
      (LinuxSyscall.Files.outcomeOfU32 r.1) = some (proj r.2) ∧
    (∀ n, r.1 = .ok n → n.toNat ≤ data.size)
  /-- `fstatat` transitions via canonical `LinuxSyscall.Files.healthyStep`. -/
  fstatat_healthy : ∀ s dir path flags, (proj s).wf = true →
    let r := (ops.fstatat dir path flags).run s
    LinuxSyscall.Files.healthyStep (proj s) (.fstatat (dir.map toHid) path flags)
      (LinuxSyscall.Files.outcomeOfStatted r.1) = some (proj r.2)
  /-- `faccessat` transitions via canonical `LinuxSyscall.Files.healthyStep`. -/
  faccessat_healthy : ∀ s dir path mask flags, (proj s).wf = true →
    let r := (ops.faccessat dir path mask flags).run s
    LinuxSyscall.Files.healthyStep (proj s) (.faccessat (dir.map toHid) path mask flags)
      (LinuxSyscall.Files.outcomeOfUnit r.1) = some (proj r.2)
  /-- `fcntl` transitions via canonical `LinuxSyscall.Files.healthyStep`. -/
  fcntl_healthy : ∀ s h cmd, (proj s).wf = true →
    let r := (ops.fcntl h cmd).run s
    LinuxSyscall.Files.healthyStep (proj s) (.fcntl (toHid h) cmd)
      (LinuxSyscall.Files.outcomeOfU32 r.1) = some (proj r.2)

end LeanSwe.Process.Proofs
