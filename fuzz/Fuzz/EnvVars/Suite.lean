import Fuzz.Common.Rng
import Fuzz.Common.Suite
import LeanSwe.Io.EnvVars.Interface
import LeanSweProofs.Io.EnvVars.Model

namespace Fuzz.EnvVars

open Fuzz.Common LeanSwe.Io.EnvVars LeanSweProofs.Io.EnvVars LeanSweProofs.World

@[extern "leanswe_fuzz_exec_env"]
private opaque rawExecEnv (exe seed idx : @& String) (envp : @& Array ByteArray) : IO UInt32

private abbrev Gen := StateM Rng
private def b (s : String) : ByteArray := s.toUTF8
private def mkEntry (k v : ByteArray) : ByteArray := k.push 0x3d ++ v
private def hasPfx (bs pfx : ByteArray) : Bool :=
  bs.size >= pfx.size && bs.extract 0 pfx.size == pfx

private def genBytes (len : Nat) (allowEq : Bool) : Gen ByteArray := do
  let mut out := ByteArray.emptyWithCapacity len
  for _ in [:len] do
    let ascii ← modifyGet Rng.nextBool
    let v ← modifyGet fun r => if ascii then r.nextRange 0x21 0x7e else r.nextRange 0x01 0xff
    out := out.push (if !allowEq && v == 0x3d then 0x5f else v.toUInt8)
  return out

private def genKey : Gen ByteArray := do
  let k ← genBytes (← modifyGet (·.nextRange 1 24)) false
  return if hasPfx k (b "LD_") || hasPfx k (b "GLIBC_") then b "X" ++ k else k

private def genVal : Gen ByteArray := do
  let bkt ← modifyGet (·.nextNat 10)
  let len ←
    if bkt == 0 then pure 0
    else if bkt < 9 then modifyGet (·.nextRange 1 48)
    else modifyGet (·.nextRange 512 4096)
  genBytes len true

private def genRandomCase : Gen (Array ByteArray × Array ByteArray) := do
  let cnt ← modifyGet (·.nextRange 0 24)
  let mut raw : Array ByteArray := #[]
  let mut keys : Array ByteArray := #[]
  let mut bads : Array ByteArray := #[]
  for _ in [:cnt] do
    let kind ← modifyGet (·.nextNat 20)
    if kind < 3 then
      let sub ← modifyGet (·.nextNat 4)
      let bs ← genBytes (sub * 3) (sub == 3)
      let e := match sub with
        | 0 => b ""
        | 1 => b "="
        | 2 => bs
        | _ => b "=" ++ bs
      raw := raw.push e
      bads := bads.push e
    else if kind < 7 && !keys.isEmpty then
      let k ← modifyGet (·.choose keys (b "K"))
      raw := raw.push (mkEntry k (← genVal))
    else
      let k ← genKey
      raw := raw.push (mkEntry k (← genVal))
      keys := keys.push k
  let mut qs : Array ByteArray := #[b "", b "=", ⟨#[0x41, 0, 0x42]⟩]
  for _ in [:5] do
    let pick ← modifyGet (·.nextNat 5)
    let q ←
      if pick < 2 && !keys.isEmpty then modifyGet (·.choose keys (b "K"))
      else if pick == 2 && !keys.isEmpty then do
        let k ← modifyGet (·.choose keys (b "K"))
        let m ← modifyGet (·.nextNat 3)
        pure (match m with | 0 => k.push 0x78 | 1 => k.extract 0 (k.size - 1) | _ => k.push 0)
      else if pick == 3 && !bads.isEmpty then modifyGet (·.choose bads (b "BAD"))
      else do
        let k ← genKey
        pure (if pick == 4 then k.push 0x3d else k)
    qs := qs.push q
  return (raw, qs)

private def buildCase (seed : UInt64) (idx : Nat) : Array ByteArray × Array ByteArray :=
  match idx with
  | 0 => (#[], #[b "", b "PATH", b "=", b "A=B", ⟨#[0x41, 0, 0x42]⟩, ⟨#[0x80, 0xff]⟩])
  | 1 =>
    let raw := #[b "", b "NOEQ", b "=", b "=orphan", b "=a=b", ⟨#[0x80, 0xfe]⟩]
    (raw, raw ++ #[b "orphan", b "a", b "X"])
  | 2 =>
    let bk : ByteArray := ⟨#[0x80, 0xff, 0x01]⟩
    let longKey := b "LONG_ENV_KEY_EXCEEDING_TWENTY_FOUR_BYTES"
    let big := ByteArray.mk (Array.ofFn fun (i : Fin 100000) => ((i.val % 255) + 1).toUInt8)
    let raw := #[b "EMPTY=", b "EQ=a=b=c", b "EQ2==", b "JUNK", b "DUP=first", b "=EMPTYKEY",
      b "DUP=second", b "DUP=", b "K=short", b "KEY=longer", b "LD_FOO=bar", b "=", b "",
      mkEntry longKey (b "longval"), mkEntry bk ⟨#[0xfe, 0xc0, 0xaf, 0x7f]⟩,
      mkEntry bk (b "2"), mkEntry (b "BIG") big]
    let qs := #[b "EMPTY", b "EQ", b "EQ2", b "DUP", b "K", b "KEY", b "KE", b "KEYX",
      b "LD_FOO", longKey, bk, b "BIG", b "JUNK", b "=EMPTYKEY", b "", b "=", b "DUP=first",
      ⟨#[0]⟩, ⟨#[0, 0x4b]⟩, b "DUP" ++ ⟨#[0, 0x78]⟩, b "K" ++ ⟨#[0]⟩, b "MISS"]
    (raw, qs)
  | 3 =>
    let raw := Array.ofFn fun (i : Fin 72) => b s!"MANY_KEY_{i.val}=val_{i.val}"
    let qs := #[b "MANY_KEY_0", b "MANY_KEY_63", b "MANY_KEY_64", b "MANY_KEY_71",
      b "MANY_KEY_72", ⟨#[0]⟩, ⟨#[0, 0x4d]⟩]
    (raw, qs)
  | _ => (genRandomCase.run (Rng.seed (seed ^^^ (idx.toUInt64 * 0x9e3779b97f4a7c15)))).1

private def parseRawEntry (raw : ByteArray) : Option EnvEntry :=
  if raw.data.contains 0 then none
  else match raw.data.findIdx? (· == 0x3d) with
    | none | some 0 => none
    | some eq => some { key := raw.extract 0 eq, value := raw.extract (eq + 1) raw.size }

private def parseRawEnv (raw : Array ByteArray) : Array EnvEntry :=
  raw.filterMap parseRawEntry

private def worldOfRawEnv (raw : Array ByteArray) : LeanSweProofs.World :=
  { procs := ProcsState.single 0 { env := parseRawEnv raw } }

private def check (tag : String) (w : LeanSweProofs.World) (op : Op) (out : Outcome) :
    IO LeanSweProofs.World :=
  match step w op out with
  | some w' => pure w'
  | none => throw (IO.userError s!"envvars model mismatch ({tag})")

def probeMain (args : List String) : IO Unit := do
  let [sStr, iStr] := args | throw (IO.userError s!"expected <seed> <idx>, got {args.length} args")
  let (some sNat, some idx) := (sStr.toNat?, iStr.toNat?)
    | throw (IO.userError s!"invalid args: {sStr} {iStr}")
  if sNat >= UInt64.size then throw (IO.userError s!"seed out of range: {sStr}")
  let (rawEnv, queries) := buildCase sNat.toUInt64 idx
  let mut w := worldOfRawEnv rawEnv
  w ← check s!"seed={sNat} case={idx} list1" w .listEnv (.list (← listEnv))
  for h : i in [0 : queries.size] do
    let q := queries[i]
    w ← check s!"seed={sNat} case={idx} get[{i}]" w (.getEnv q) (.get (← getEnv q))
  discard <| check s!"seed={sNat} case={idx} list2" w .listEnv (.list (← listEnv))

private def runEnvVars (seed : UInt64) (steps : Nat) : IO Unit := do
  let inh ← listEnv
  let mut pw : LeanSweProofs.World :=
    { procs := ProcsState.single 0 { env := inh.map fun (k, v) => ⟨k, v⟩ } }
  pw ← check "parent list" pw .listEnv (.list inh)
  for (k, _) in inh do
    pw ← check "parent get" pw (.getEnv k) (.get (← getEnv k))
  for bad in #[b "", b "=", ⟨#[0]⟩, ⟨#[0, 0x4b]⟩, ⟨#[0x41, 0, 0x42]⟩] do
    pw ← check "parent invalid" pw (.getEnv bad) (.get (← getEnv bad))
  let probe := ((← IO.appDir) / "leanswe-envvars-probe").toString
  for idx in [:4 + (steps + 9) / 10] do
    let code ← rawExecEnv probe (toString seed) (toString idx) (buildCase seed idx).1
    if code != 0 then
      throw (IO.userError s!"seed={seed} case={idx}: probe exit {code}")

def suite : FuzzSuite := { name := "envvars", run := runEnvVars }

end Fuzz.EnvVars
