import LeanSwe.Pure.RegExp.Types

namespace LeanSwe.Pure.RegExp.Impl

inductive Shorthand where
  | digit
  | nonDigit
  | word
  | nonWord
  | space
  | nonSpace
  deriving Inhabited

inductive EscapeAtom where
  | char (c : Char)
  | shorthand (s : Shorthand)

inductive ClassItem where
  | single (c : Char)
  | range (lo hi : Char)
  | shorthand (s : Shorthand)

structure CharClass where
  negated : Bool
  items : List ClassItem

inductive AtomPred where
  | lit (c : Char)
  | anyNonNewline
  | shorthand (s : Shorthand)
  | charClass (cc : CharClass)
  deriving Inhabited

inductive Expr where
  | empty
  | atom (pred : AtomPred)
  | anchorStart
  | anchorEnd
  | seq (lhs rhs : Expr)
  | alt (lhs rhs : Expr)
  | repeat (body : Expr) (min : Nat) (max? : Option Nat)
  deriving Inhabited

structure GroupFrame where
  openIdx : Nat
  altsRev : List (Expr × Nat)
  seqRev : List (Expr × Nat)

inductive Inst where
  | atom (pred : AtomPred)
  | assertStart
  | assertEnd
  | jmp (target : Nat)
  | split (out1 out2 : Nat)
  | accept
  deriving Inhabited

inductive CompileTask where
  | emit (e : Expr)
  | altMid (splitPc : Nat) (rhs : Expr)
  | patchJmp (jmpPc : Nat)
  | patchSplitSecond (splitPc : Nat)
  | emitJmpAndPatchSplit (loopPc splitPc : Nat)
  | startPlus (body : Expr)
  | emitPlusSplit (bodyStart : Nat)
  | repReq (body : Expr) (count : Nat)
  | repOpt (body : Expr) (count : Nat)

def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

def isAsciiWord (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_'

def isAsciiSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 0x0B || c.toNat == 0x0C

def isEscapableMeta (inClass : Bool) (c : Char) : Bool :=
  c == '.' || c == '*' || c == '+' || c == '?' || c == '(' || c == ')' ||
    c == '[' || c == ']' || c == '{' || c == '}' || c == '|' || c == '^' ||
    c == '$' || c == '\\' || (inClass && c == '-')

def scanEscape (cs : Array Char) (escIdx : Nat) (inClass : Bool) :
    Except RegexError (EscapeAtom × Nat) :=
  match cs[escIdx + 1]? with
  | none => .error .unexpectedEof
  | some 'd' => .ok (.shorthand .digit, escIdx + 2)
  | some 'D' => .ok (.shorthand .nonDigit, escIdx + 2)
  | some 'w' => .ok (.shorthand .word, escIdx + 2)
  | some 'W' => .ok (.shorthand .nonWord, escIdx + 2)
  | some 's' => .ok (.shorthand .space, escIdx + 2)
  | some 'S' => .ok (.shorthand .nonSpace, escIdx + 2)
  | some 'n' => .ok (.char '\n', escIdx + 2)
  | some 'r' => .ok (.char '\r', escIdx + 2)
  | some 't' => .ok (.char '\t', escIdx + 2)
  | some c =>
    if isEscapableMeta inClass c then .ok (.char c, escIdx + 2)
    else .error (.invalidEscape escIdx)

def readClassAtom (cs : Array Char) (i openIdx : Nat) : Except RegexError (EscapeAtom × Nat) :=
  match cs[i]? with
  | none => .error (.unclosedClass openIdx)
  | some '\\' => scanEscape cs i true
  | some c => .ok (.char c, i + 1)

def escapeToClassItem : EscapeAtom → ClassItem
  | .char c => .single c
  | .shorthand s => .shorthand s

def parseCharClassGo (cs : Array Char) (openIdx i : Nat) (negated : Bool)
    (acc : List ClassItem) : Nat → Except RegexError (CharClass × Nat)
  | 0 => .error (.unclosedClass openIdx)
  | fuel + 1 =>
    match cs[i]? with
    | none => .error (.unclosedClass openIdx)
    | some ']' =>
      if acc.isEmpty then .error (.emptyClass openIdx)
      else .ok ({ negated, items := acc.reverse }, i + 1)
    | some _ =>
      match readClassAtom cs i openIdx with
      | .error e => .error e
      | .ok (first, next) =>
        if cs[next]? == some '-' then
          match cs[next + 1]? with
          | none => .error (.unclosedClass openIdx)
          | some ']' =>
            .ok ({ negated, items := (.single '-' :: escapeToClassItem first :: acc).reverse }, next + 2)
          | some _ =>
            match first with
            | .shorthand _ => .error (.invalidClass i)
            | .char lo =>
              let hiIdx := next + 1
              match readClassAtom cs hiIdx openIdx with
              | .error e => .error e
              | .ok (.shorthand _, _) => .error (.invalidClass hiIdx)
              | .ok (.char hi, afterHi) =>
                if lo ≤ hi then
                  parseCharClassGo cs openIdx afterHi negated (.range lo hi :: acc) fuel
                else
                  .error (.invalidRange i)
        else
          parseCharClassGo cs openIdx next negated (escapeToClassItem first :: acc) fuel

def parseCharClass (cs : Array Char) (openIdx : Nat) : Except RegexError (CharClass × Nat) :=
  let (negated, start) :=
    if cs[openIdx + 1]? == some '^' then (true, openIdx + 2) else (false, openIdx + 1)
  parseCharClassGo cs openIdx start negated [] (cs.size - start + 1)

def scanBoundDigitsGo (cs : Array Char) (braceIdx i acc count : Nat) :
    Nat → Except RegexError (Nat × Nat × Nat)
  | 0 => .ok (i, acc, count)
  | fuel + 1 =>
    match cs[i]? with
    | some c =>
      if isAsciiDigit c then
        let acc' := acc * 10 + (c.toNat - 0x30)
        if acc' > maxRepetitionCount then .error (.invalidQuantifier braceIdx)
        else scanBoundDigitsGo cs braceIdx (i + 1) acc' (count + 1) fuel
      else
        .ok (i, acc, count)
    | none => .ok (i, acc, count)

def parseBraceQuantifier (cs : Array Char) (braceIdx : Nat) :
    Except RegexError (Nat × Option Nat × Nat) :=
  let start := braceIdx + 1
  match scanBoundDigitsGo cs braceIdx start 0 0 (cs.size - start) with
  | .error e => .error e
  | .ok (j, minVal, minCount) =>
    if minCount == 0 then .error (.invalidQuantifier braceIdx)
    else
      match cs[j]? with
      | some '}' => .ok (minVal, some minVal, j + 1)
      | some ',' =>
        let maxStart := j + 1
        if cs[maxStart]? == some '}' then .ok (minVal, none, maxStart + 1)
        else
          match scanBoundDigitsGo cs braceIdx maxStart 0 0 (cs.size - maxStart) with
          | .error e => .error e
          | .ok (k, maxVal, maxCount) =>
            if maxCount == 0 || cs[k]? != some '}' || minVal > maxVal then
              .error (.invalidQuantifier braceIdx)
            else
              .ok (minVal, some maxVal, k + 1)
      | _ => .error (.invalidQuantifier braceIdx)

def isEmptyExpr : Expr → Bool
  | .empty => true
  | _ => false

def mkSeq (lhs rhs : Expr) : Expr :=
  if isEmptyExpr lhs then rhs
  else if isEmptyExpr rhs then lhs
  else .seq lhs rhs

def mkAlt (lhs rhs : Expr) : Expr :=
  if isEmptyExpr lhs && isEmptyExpr rhs then .empty
  else .alt lhs rhs

def mkRepeat (body : Expr) (min : Nat) (max? : Option Nat) : Expr :=
  if isEmptyExpr body then .empty
  else
    match min, max? with
    | 0, some 0 => .empty
    | 1, some 1 => body
    | _, _ => .repeat body min max?

def addCap (a b : Nat) : Nat :=
  min (maxExpandedNodes + 1) (a + b)

def mulCap (k s : Nat) : Nat :=
  if k == 0 then 0 else min (maxExpandedNodes + 1) (k * s)

def repCount (minVal : Nat) (max? : Option Nat) : Nat :=
  match max? with
  | some maxVal => maxVal
  | none => if minVal == 0 then 1 else minVal

def repCap (bodySize minVal : Nat) (max? : Option Nat) : Nat :=
  addCap 1 (mulCap (repCount minVal max?) bodySize)

def combineSeq (lhs rhs : Expr × Nat) : Expr × Nat :=
  (mkSeq lhs.1 rhs.1, addCap 1 (addCap lhs.2 rhs.2))

def combineAlt (lhs rhs : Expr × Nat) : Expr × Nat :=
  (mkAlt lhs.1 rhs.1, addCap 1 (addCap lhs.2 rhs.2))

def combineRep (body : Expr × Nat) (minVal : Nat) (max? : Option Nat) : Expr × Nat :=
  (mkRepeat body.1 minVal max?, repCap body.2 minVal max?)

def flushLast (seqRev : List (Expr × Nat)) : Option (Expr × Nat) → List (Expr × Nat)
  | none => seqRev
  | some e => e :: seqRev

def foldSeqGo (acc : Expr × Nat) : List (Expr × Nat) → Expr × Nat
  | [] => acc
  | e :: rest => foldSeqGo (combineSeq e acc) rest

def finishSeq (seqRev : List (Expr × Nat)) (lastQuant : Option (Expr × Nat)) : Expr × Nat :=
  match flushLast seqRev lastQuant with
  | [] => (.empty, 1)
  | last :: rest => foldSeqGo last rest

def foldAltGo (acc : Expr × Nat) : List (Expr × Nat) → Expr × Nat
  | [] => acc
  | e :: rest => foldAltGo (combineAlt e acc) rest

def parseLoop (cs : Array Char) (i : Nat) (frames : List GroupFrame)
    (altsRev seqRev : List (Expr × Nat)) (lastQuant : Option (Expr × Nat)) :
    Nat → Except RegexError (Expr × Nat)
  | 0 => .error .unexpectedEof
  | fuel + 1 =>
    match cs[i]? with
    | none =>
      match frames with
      | f :: _ => .error (.unclosedGroup f.openIdx)
      | [] => .ok (foldAltGo (finishSeq seqRev lastQuant) altsRev)
    | some '(' =>
      let frame : GroupFrame := { openIdx := i, altsRev, seqRev := flushLast seqRev lastQuant }
      parseLoop cs (i + 1) (frame :: frames) [] [] none fuel
    | some ')' =>
      match frames with
      | [] => .error (.unmatchedCloseParen i)
      | f :: rest =>
        let groupExpr := foldAltGo (finishSeq seqRev lastQuant) altsRev
        parseLoop cs (i + 1) rest f.altsRev f.seqRev (some groupExpr) fuel
    | some '|' =>
      let branch := finishSeq seqRev lastQuant
      parseLoop cs (i + 1) frames (branch :: altsRev) [] none fuel
    | some '^' =>
      parseLoop cs (i + 1) frames altsRev ((.anchorStart, 1) :: flushLast seqRev lastQuant) none fuel
    | some '$' =>
      parseLoop cs (i + 1) frames altsRev ((.anchorEnd, 1) :: flushLast seqRev lastQuant) none fuel
    | some '.' =>
      parseLoop cs (i + 1) frames altsRev (flushLast seqRev lastQuant) (some (.atom .anyNonNewline, 1)) fuel
    | some '*' =>
      match lastQuant with
      | none => .error (.invalidQuantifier i)
      | some e => parseLoop cs (i + 1) frames altsRev (combineRep e 0 none :: seqRev) none fuel
    | some '+' =>
      match lastQuant with
      | none => .error (.invalidQuantifier i)
      | some e => parseLoop cs (i + 1) frames altsRev (combineRep e 1 none :: seqRev) none fuel
    | some '?' =>
      match lastQuant with
      | none => .error (.invalidQuantifier i)
      | some e => parseLoop cs (i + 1) frames altsRev (combineRep e 0 (some 1) :: seqRev) none fuel
    | some '{' =>
      match lastQuant with
      | none => .error (.invalidQuantifier i)
      | some e =>
        match parseBraceQuantifier cs i with
        | .error err => .error err
        | .ok (minVal, max?, next) =>
          parseLoop cs next frames altsRev (combineRep e minVal max? :: seqRev) none fuel
    | some '}' => .error (.invalidQuantifier i)
    | some '[' =>
      match parseCharClass cs i with
      | .error err => .error err
      | .ok (cc, next) =>
        parseLoop cs next frames altsRev (flushLast seqRev lastQuant) (some (.atom (.charClass cc), 1)) fuel
    | some '\\' =>
      match scanEscape cs i false with
      | .error err => .error err
      | .ok (esc, next) =>
        let pred : AtomPred := match esc with
          | .char c => .lit c
          | .shorthand s => .shorthand s
        parseLoop cs next frames altsRev (flushLast seqRev lastQuant) (some (.atom pred, 1)) fuel
    | some c =>
      parseLoop cs (i + 1) frames altsRev (flushLast seqRev lastQuant) (some (.atom (.lit c), 1)) fuel

def pushInst (progRev : List Inst) (progLen : Nat) (inst : Inst) :
    Except RegexError (List Inst × Nat × Nat) :=
  if progLen < 4 * maxExpandedNodes + 1 then .ok (inst :: progRev, progLen + 1, progLen)
  else .error .patternTooLarge

def applyPatches (arr : Array Inst) : List (Nat × Inst) → Array Inst
  | [] => arr
  | (idx, inst) :: rest => applyPatches (arr.setIfInBounds idx inst) rest

def compileLoop (tasks : List CompileTask) (progRev : List Inst) (progLen : Nat)
    (patches : List (Nat × Inst)) : Nat → Except RegexError (Array Inst)
  | 0 => .error .patternTooLarge
  | fuel + 1 =>
    match tasks with
    | [] =>
      match pushInst progRev progLen .accept with
      | .error e => .error e
      | .ok (progRev', _, _) => .ok (applyPatches progRev'.reverse.toArray patches)
    | task :: rest =>
      match task with
      | .emit .empty => compileLoop rest progRev progLen patches fuel
      | .emit (.atom pred) =>
        match pushInst progRev progLen (.atom pred) with
        | .error e => .error e
        | .ok (pr, pl, _) => compileLoop rest pr pl patches fuel
      | .emit .anchorStart =>
        match pushInst progRev progLen .assertStart with
        | .error e => .error e
        | .ok (pr, pl, _) => compileLoop rest pr pl patches fuel
      | .emit .anchorEnd =>
        match pushInst progRev progLen .assertEnd with
        | .error e => .error e
        | .ok (pr, pl, _) => compileLoop rest pr pl patches fuel
      | .emit (.seq a b) =>
        compileLoop (.emit a :: .emit b :: rest) progRev progLen patches fuel
      | .emit (.alt a b) =>
        match pushInst progRev progLen (.split (progLen + 1) 0) with
        | .error e => .error e
        | .ok (pr, pl, splitPc) =>
          compileLoop (.emit a :: .altMid splitPc b :: rest) pr pl patches fuel
      | .altMid splitPc rhs =>
        match pushInst progRev progLen (.jmp 0) with
        | .error e => .error e
        | .ok (pr, pl, jmpPc) =>
          let patches' := (splitPc, .split (splitPc + 1) pl) :: patches
          compileLoop (.emit rhs :: .patchJmp jmpPc :: rest) pr pl patches' fuel
      | .patchJmp jmpPc =>
        compileLoop rest progRev progLen ((jmpPc, .jmp progLen) :: patches) fuel
      | .patchSplitSecond splitPc =>
        compileLoop rest progRev progLen ((splitPc, .split (splitPc + 1) progLen) :: patches) fuel
      | .emitJmpAndPatchSplit loopPc splitPc =>
        match pushInst progRev progLen (.jmp loopPc) with
        | .error e => .error e
        | .ok (pr, pl, _) =>
          let patches' := (splitPc, .split (splitPc + 1) pl) :: patches
          compileLoop rest pr pl patches' fuel
      | .startPlus body =>
        compileLoop (.emit body :: .emitPlusSplit progLen :: rest) progRev progLen patches fuel
      | .emitPlusSplit bodyStart =>
        match pushInst progRev progLen (.split bodyStart (progLen + 1)) with
        | .error e => .error e
        | .ok (pr, pl, _) => compileLoop rest pr pl patches fuel
      | .emit (.repeat body minVal none) =>
        match minVal with
        | 0 =>
          match pushInst progRev progLen (.split (progLen + 1) 0) with
          | .error e => .error e
          | .ok (pr, pl, splitPc) =>
            compileLoop (.emit body :: .emitJmpAndPatchSplit splitPc splitPc :: rest) pr pl patches fuel
        | m + 1 =>
          let next :=
            if m == 0 then .startPlus body :: rest
            else .repReq body m :: .startPlus body :: rest
          compileLoop next progRev progLen patches fuel
      | .emit (.repeat body minVal (some maxVal)) =>
        let opt := maxVal - minVal
        let afterReq := if opt == 0 then rest else .repOpt body opt :: rest
        let next := if minVal == 0 then afterReq else .repReq body minVal :: afterReq
        compileLoop next progRev progLen patches fuel
      | .repReq _ 0 => compileLoop rest progRev progLen patches fuel
      | .repReq body (n + 1) =>
        let next := if n == 0 then .emit body :: rest else .emit body :: .repReq body n :: rest
        compileLoop next progRev progLen patches fuel
      | .repOpt _ 0 => compileLoop rest progRev progLen patches fuel
      | .repOpt body (n + 1) =>
        match pushInst progRev progLen (.split (progLen + 1) 0) with
        | .error e => .error e
        | .ok (pr, pl, splitPc) =>
          let tail := if n == 0 then rest else .repOpt body n :: rest
          compileLoop (.emit body :: .patchSplitSecond splitPc :: tail) pr pl patches fuel

def compilePattern (pattern : String) : Except RegexError (Array Inst) :=
  let cs := pattern.toList.toArray
  match parseLoop cs 0 [] [] [] none (cs.size + 1) with
  | .error e => .error e
  | .ok (expr, expandedNodes) =>
    if expandedNodes ≤ maxExpandedNodes then
      compileLoop [.emit expr] [] 0 [] (8 * maxExpandedNodes + 1)
    else
      .error .patternTooLarge

def matchShorthand (s : Shorthand) (c : Char) : Bool :=
  match s with
  | .digit => isAsciiDigit c
  | .nonDigit => !isAsciiDigit c
  | .word => isAsciiWord c
  | .nonWord => !isAsciiWord c
  | .space => isAsciiSpace c
  | .nonSpace => !isAsciiSpace c

def matchClassItem (c : Char) : ClassItem → Bool
  | .single x => x == c
  | .range lo hi => lo ≤ c && c ≤ hi
  | .shorthand s => matchShorthand s c

def matchClassItems (c : Char) : List ClassItem → Bool
  | [] => false
  | item :: rest => if matchClassItem c item then true else matchClassItems c rest

def matchPred (pred : AtomPred) (c : Char) : Bool :=
  match pred with
  | .lit x => x == c
  | .anyNonNewline => c != '\n'
  | .shorthand s => matchShorthand s c
  | .charClass cc =>
    let hit := matchClassItems c cc.items
    if cc.negated then !hit else hit

def updateBest (best : Option (Nat × Nat)) (start pos : Nat) : Option (Nat × Nat) :=
  match best with
  | none => some (start, pos)
  | some (bs, be) =>
    if start < bs || (start == bs && pos > be) then some (start, pos) else best

def epsClosureGo (prog : Array Inst) (inputLen pos : Nat)
    (seeds : Array (Nat × Nat)) (seedIdx curStart : Nat)
    (stack : Array Nat) (visited : Array Bool) (out : Array (Nat × Nat))
    (best : Option (Nat × Nat)) : Nat → Array (Nat × Nat) × Option (Nat × Nat)
  | 0 => (out, best)
  | fuel + 1 =>
    if h : stack.size > 0 then
      let pc := stack[stack.size - 1]
      let stack := stack.pop
      match visited[pc]? with
      | some false =>
        let visited := visited.setIfInBounds pc true
        match prog[pc]? with
        | some (.jmp o) =>
          epsClosureGo prog inputLen pos seeds seedIdx curStart (stack.push o) visited out best fuel
        | some (.split o1 o2) =>
          epsClosureGo prog inputLen pos seeds seedIdx curStart ((stack.push o2).push o1) visited out best fuel
        | some .assertStart =>
          let stack := if pos == 0 then stack.push (pc + 1) else stack
          epsClosureGo prog inputLen pos seeds seedIdx curStart stack visited out best fuel
        | some .assertEnd =>
          let stack := if pos == inputLen then stack.push (pc + 1) else stack
          epsClosureGo prog inputLen pos seeds seedIdx curStart stack visited out best fuel
        | some .accept =>
          epsClosureGo prog inputLen pos seeds seedIdx curStart stack visited out (updateBest best curStart pos) fuel
        | some (.atom _) =>
          epsClosureGo prog inputLen pos seeds seedIdx curStart stack visited (out.push (pc, curStart)) best fuel
        | none =>
          epsClosureGo prog inputLen pos seeds seedIdx curStart stack visited out best fuel
      | _ =>
        epsClosureGo prog inputLen pos seeds seedIdx curStart stack visited out best fuel
    else
      match seeds[seedIdx]? with
      | none => (out, best)
      | some (pc, s) =>
        let skip : Bool := match best with
          | some (bs, _) => decide (s > bs)
          | none => false
        if skip then (out, best)
        else epsClosureGo prog inputLen pos seeds (seedIdx + 1) s (stack.push pc) visited out best fuel

def epsClosure (prog : Array Inst) (inputLen pos : Nat)
    (seeds : Array (Nat × Nat)) (best : Option (Nat × Nat)) :
    Array (Nat × Nat) × Option (Nat × Nat) :=
  let visited := Array.replicate prog.size false
  epsClosureGo prog inputLen pos seeds 0 0 #[] visited #[] best (2 * seeds.size + 2 * prog.size + 1)

def stepCharsGo (prog : Array Inst) (c : Char) (maxStart? : Option Nat)
    (states : Array (Nat × Nat)) (i : Nat) (acc : Array (Nat × Nat)) :
    Nat → Array (Nat × Nat)
  | 0 => acc
  | fuel + 1 =>
    match states[i]? with
    | none => acc
    | some (pc, s) =>
      let keep : Bool := match maxStart? with
        | some ms => decide (s ≤ ms)
        | none => true
      if !keep then acc
      else
        let acc := match prog[pc]? with
          | some (.atom pred) => if matchPred pred c then acc.push (pc + 1, s) else acc
          | _ => acc
        stepCharsGo prog c maxStart? states (i + 1) acc fuel

def stepChars (prog : Array Inst) (c : Char) (maxStart? : Option Nat)
    (states : Array (Nat × Nat)) : Array (Nat × Nat) :=
  stepCharsGo prog c maxStart? states 0 #[] states.size

def fullMatchLoop (prog : Array Inst) (input : Array Char) (pos : Nat)
    (seeds : Array (Nat × Nat)) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    let (active, matched?) := epsClosure prog input.size pos seeds none
    match input[pos]? with
    | none => matched?.isSome
    | some c =>
      if active.isEmpty then false
      else
        let nextSeeds := stepChars prog c none active
        if nextSeeds.isEmpty then false
        else fullMatchLoop prog input (pos + 1) nextSeeds fuel

def findFirstLoop (prog : Array Inst) (input : Array Char) (pos : Nat)
    (seeds : Array (Nat × Nat)) (best : Option (Nat × Nat)) : Nat → Option (Nat × Nat)
  | 0 => best
  | fuel + 1 =>
    let (active, best') := epsClosure prog input.size pos seeds best
    match input[pos]? with
    | none => best'
    | some c =>
      let maxStart? := best'.map Prod.fst
      let stepped := stepChars prog c maxStart? active
      let nextSeeds := if best'.isNone then stepped.push (0, pos + 1) else stepped
      if nextSeeds.isEmpty then best'
      else findFirstLoop prog input (pos + 1) nextSeeds best' fuel

def findFirstBounds (prog : Array Inst) (input : Array Char) (startPos : Nat) :
    Option (Nat × Nat) :=
  if startPos > input.size then none
  else findFirstLoop prog input startPos #[(0, startPos)] none (input.size - startPos + 1)

def findAllBoundsGo (prog : Array Inst) (input : Array Char) (startPos : Nat)
    (acc : Array (Nat × Nat)) : Nat → Array (Nat × Nat)
  | 0 => acc
  | fuel + 1 =>
    if startPos > input.size then acc
    else
      match findFirstBounds prog input startPos with
      | none => acc
      | some (s, e) =>
        let nextPos := if s == e then e + 1 else e
        findAllBoundsGo prog input nextPos (acc.push (s, e)) fuel

def findAllBounds (prog : Array Inst) (input : Array Char) : Array (Nat × Nat) :=
  findAllBoundsGo prog input 0 #[] (input.size + 1)

def sliceCharsGo (cs : Array Char) (i : Nat) (acc : String) : Nat → String
  | 0 => acc
  | fuel + 1 =>
    match cs[i]? with
    | none => acc
    | some c => sliceCharsGo cs (i + 1) (acc.push c) fuel

def sliceChars (cs : Array Char) (start stop : Nat) : String :=
  sliceCharsGo cs start "" (stop - start)

def mkSpan (cs : Array Char) (bounds : Nat × Nat) : MatchSpan :=
  { matched := sliceChars cs bounds.1 bounds.2, start := bounds.1, stop := bounds.2 }

def mapSpansGo (cs : Array Char) (bounds : Array (Nat × Nat)) (i : Nat)
    (acc : Array MatchSpan) : Nat → Array MatchSpan
  | 0 => acc
  | fuel + 1 =>
    match bounds[i]? with
    | none => acc
    | some b => mapSpansGo cs bounds (i + 1) (acc.push (mkSpan cs b)) fuel

def splitByGo (cs : Array Char) (bounds : Array (Nat × Nat)) (i cursor : Nat)
    (acc : Array String) : Nat → Array String
  | 0 => acc.push (sliceChars cs cursor cs.size)
  | fuel + 1 =>
    match bounds[i]? with
    | none => acc.push (sliceChars cs cursor cs.size)
    | some (s, e) => splitByGo cs bounds (i + 1) e (acc.push (sliceChars cs cursor s)) fuel

def splitByProg (prog : Array Inst) (cs : Array Char) : Array String :=
  let bounds := findAllBounds prog cs
  splitByGo cs bounds 0 0 #[] bounds.size

def joinWithGo (sep : String) (parts : Array String) (i : Nat) (acc : String) : Nat → String
  | 0 => acc
  | fuel + 1 =>
    match parts[i]? with
    | none => acc
    | some p => joinWithGo sep parts (i + 1) (acc ++ sep ++ p) fuel

def joinWith (sep : String) (parts : Array String) : String :=
  match parts[0]? with
  | none => ""
  | some first => joinWithGo sep parts 1 first (parts.size - 1)

def validate (pattern : String) : Except RegexError Unit :=
  match compilePattern pattern with
  | .error e => .error e
  | .ok _ => .ok ()

def isFullMatch (pattern haystack : String) : Except RegexError Bool :=
  match compilePattern pattern with
  | .error e => .error e
  | .ok prog =>
    let cs := haystack.toList.toArray
    .ok (fullMatchLoop prog cs 0 #[(0, 0)] (cs.size + 1))

def isMatch (pattern haystack : String) : Except RegexError Bool :=
  match compilePattern pattern with
  | .error e => .error e
  | .ok prog =>
    let cs := haystack.toList.toArray
    .ok (findFirstBounds prog cs 0).isSome

def findFirst (pattern haystack : String) : Except RegexError (Option MatchSpan) :=
  match compilePattern pattern with
  | .error e => .error e
  | .ok prog =>
    let cs := haystack.toList.toArray
    .ok ((findFirstBounds prog cs 0).map (mkSpan cs))

def findAll (pattern haystack : String) : Except RegexError (Array MatchSpan) :=
  match compilePattern pattern with
  | .error e => .error e
  | .ok prog =>
    let cs := haystack.toList.toArray
    let bounds := findAllBounds prog cs
    .ok (mapSpansGo cs bounds 0 #[] bounds.size)

def splitBy (pattern haystack : String) : Except RegexError (Array String) :=
  match compilePattern pattern with
  | .error e => .error e
  | .ok prog =>
    let cs := haystack.toList.toArray
    .ok (splitByProg prog cs)

def replaceAll (pattern haystack replacement : String) : Except RegexError String :=
  match compilePattern pattern with
  | .error e => .error e
  | .ok prog =>
    let cs := haystack.toList.toArray
    .ok (joinWith replacement (splitByProg prog cs))

end LeanSwe.Pure.RegExp.Impl
