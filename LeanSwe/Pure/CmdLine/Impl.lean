import LeanSwe.Pure.CmdLine.Types

namespace LeanSwe.Pure.CmdLine.Impl

def isAsciiWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

def isNameChar (c : Char) : Bool :=
  c.toNat != 0 && !isAsciiWs c

def isLongChar (c : Char) : Bool :=
  isNameChar c && c != '='

def isEnvChar (c : Char) : Bool :=
  c.toNat != 0 && c != '='

def validShortChar (c : Char) : Bool :=
  0x21 ≤ c.toNat && c.toNat ≤ 0x7E && c != '-' && c != '='

def allChars (p : Char → Bool) : List Char → Bool
  | [] => true
  | c :: cs => if p c then allChars p cs else false

def validCommandName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => c != '-' && allChars isNameChar (c :: cs)

def startsWithNoDash : List Char → Bool
  | 'n' :: 'o' :: '-' :: _ => true
  | _ => false

def validLongName (kind : ValueKind) (l : String) : Bool :=
  let cs := l.toList
  match cs with
  | [] => false
  | c :: _ =>
    c != '-' &&
    l != "help" &&
    l != "version" &&
    (kind != .bool || !startsWithNoDash cs) &&
    allChars isLongChar cs

def validEnvVar (k : String) : Bool :=
  match k.toList with
  | [] => false
  | cs => allChars isEnvChar cs

def containsStr (target : String) : List String → Bool
  | [] => false
  | s :: rest => if s == target then true else containsStr target rest

def validChoiceList : List String → Bool
  | [] => true
  | s :: rest => !s.isEmpty && !containsStr s rest && validChoiceList rest

def validValueKind : ValueKind → Bool
  | .choice opts =>
    match opts with
    | [] => false
    | _ :: _ => validChoiceList opts
  | _ => true

def asciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 0x20) else c

def asciiLowerGo : List Char → List Char → List Char
  | [], acc => acc.reverse
  | c :: cs, acc => asciiLowerGo cs (asciiLowerChar c :: acc)

def parseBoolStr (s : String) : Option Bool :=
  match asciiLowerGo s.toList [] with
  | ['t', 'r', 'u', 'e'] | ['1'] | ['y', 'e', 's'] | ['o', 'n'] => some true
  | ['f', 'a', 'l', 's', 'e'] | ['0'] | ['n', 'o'] | ['o', 'f', 'f'] => some false
  | _ => none

def parseNatDigits : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc =>
    if '0' ≤ c && c ≤ '9' then
      parseNatDigits cs (acc * 10 + (c.toNat - 0x30))
    else
      none

def parseNatChars : List Char → Option Nat
  | [] => none
  | c :: cs =>
    if '0' ≤ c && c ≤ '9' then
      parseNatDigits cs (c.toNat - 0x30)
    else
      none

def parseIntChars : List Char → Option Int
  | [] => none
  | '-' :: rest =>
    match parseNatChars rest with
    | some n => some (-(Int.ofNat n))
    | none => none
  | cs =>
    match parseNatChars cs with
    | some n => some (Int.ofNat n)
    | none => none

def parseValue (kind : ValueKind) (raw : String) : Option OptValue :=
  match kind with
  | .string => some (.string raw)
  | .bool =>
    match parseBoolStr raw with
    | some b => some (.bool b)
    | none => none
  | .nat =>
    match parseNatChars raw.toList with
    | some n => some (.nat n)
    | none => none
  | .int =>
    match parseIntChars raw.toList with
    | some i => some (.int i)
    | none => none
  | .choice opts =>
    if containsStr raw opts then some (.choice raw) else none

def digitChar (d : Nat) : Char :=
  Char.ofNat (d + 0x30)

def formatNatAux (n : Nat) (acc : List Char) : List Char :=
  if h : n < 10 then
    digitChar n :: acc
  else
    formatNatAux (n / 10) (digitChar (n % 10) :: acc)
termination_by n
decreasing_by
  exact Nat.div_lt_self
    (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 9) (Nat.le_of_not_lt h))
    (Nat.succ_lt_succ (Nat.zero_lt_succ 8))

def formatInt : Int → String
  | .ofNat n => String.ofList (formatNatAux n [])
  | .negSucc k => String.ofList ('-' :: formatNatAux (k + 1) [])

def formatValue : OptValue → String
  | .string s => s
  | .bool true => "true"
  | .bool false => "false"
  | .nat n => String.ofList (formatNatAux n [])
  | .int i => formatInt i
  | .choice s => s

def valueMatchesKind : ValueKind → OptValue → Bool
  | .string, .string _ => true
  | .bool, .bool _ => true
  | .nat, .nat _ => true
  | .int, .int _ => true
  | .choice opts, .choice s => containsStr s opts
  | _, _ => false

def validOpt (opt : OptSpec) : Bool :=
  !opt.name.isEmpty &&
  (opt.long.isSome || opt.short.isSome) &&
  (match opt.long with | none => true | some l => validLongName opt.kind l) &&
  (match opt.short with | none => true | some c => validShortChar c) &&
  validValueKind opt.kind &&
  !(opt.required && opt.default.isSome) &&
  !(opt.repeatable && opt.default.isSome) &&
  (match opt.default with | none => true | some d => (parseValue opt.kind d).isSome) &&
  (match opt.envVar with | none => true | some k => validEnvVar k)

def allValidOpts : List OptSpec → Bool
  | [] => true
  | opt :: rest => validOpt opt && allValidOpts rest

def hasOptName (target : String) : List OptSpec → Bool
  | [] => false
  | opt :: rest => opt.name == target || hasOptName target rest

def optNamesDistinct : List OptSpec → Bool
  | [] => true
  | opt :: rest => !hasOptName opt.name rest && optNamesDistinct rest

def hasLongEq (target : String) : List OptSpec → Bool
  | [] => false
  | opt :: rest => opt.long == some target || hasLongEq target rest

def optLongsDistinct : List OptSpec → Bool
  | [] => true
  | opt :: rest =>
    (match opt.long with | none => true | some l => !hasLongEq l rest) &&
    optLongsDistinct rest

def noNegBoolCollisions (all : List OptSpec) : List OptSpec → Bool
  | [] => true
  | opt :: rest =>
    match opt.kind, opt.long with
    | .bool, some l => !hasLongEq ("no-" ++ l) all && noNegBoolCollisions all rest
    | _, _ => noNegBoolCollisions all rest

def hasShortEq (target : Char) : List OptSpec → Bool
  | [] => false
  | opt :: rest => opt.short == some target || hasShortEq target rest

def optShortsDistinct : List OptSpec → Bool
  | [] => true
  | opt :: rest =>
    (match opt.short with | none => true | some c => !hasShortEq c rest) &&
    optShortsDistinct rest

def optReservedShortsOk (shortHelp hasVersion : Bool) : List OptSpec → Bool
  | [] => true
  | opt :: rest =>
    !(shortHelp && opt.short == some 'h') &&
    !(hasVersion && opt.short == some 'V') &&
    optReservedShortsOk shortHelp hasVersion rest

def hasEnvEq (target : String) : List OptSpec → Bool
  | [] => false
  | opt :: rest => opt.envVar == some target || hasEnvEq target rest

def optEnvVarsDistinct : List OptSpec → Bool
  | [] => true
  | opt :: rest =>
    (match opt.envVar with | none => true | some k => !hasEnvEq k rest) &&
    optEnvVarsDistinct rest

def allGlobal : List OptSpec → Bool
  | [] => true
  | opt :: rest => opt.global && allGlobal rest

def hasSubName (target : String) : List CommandSpec → Bool
  | [] => false
  | sub :: rest => sub.name == target || hasSubName target rest

def subNamesDistinct : List CommandSpec → Bool
  | [] => true
  | sub :: rest => !hasSubName sub.name rest && subNamesDistinct rest

def validArg (arg : ArgSpec) : Bool :=
  !arg.name.isEmpty &&
  validValueKind arg.kind &&
  !((arg.required || arg.variadic) && arg.default.isSome) &&
  (match arg.default with | none => true | some d => (parseValue arg.kind d).isSome)

def hasArgName (target : String) : List ArgSpec → Bool
  | [] => false
  | arg :: rest => arg.name == target || hasArgName target rest

def argNamesDistinct : List ArgSpec → Bool
  | [] => true
  | arg :: rest => !hasArgName arg.name rest && argNamesDistinct rest

def validArgOrder (sawOptional sawVariadic : Bool) : List ArgSpec → Bool
  | [] => true
  | arg :: rest =>
    !sawVariadic &&
    !(arg.required && sawOptional) &&
    validArg arg &&
    validArgOrder (sawOptional || !arg.required) (sawVariadic || arg.variadic) rest

def effectiveVersion (parentVersion nodeVersion : Option String) : Option String :=
  match nodeVersion with
  | some v => some v
  | none => parentVersion

def validNode (inherited : List OptSpec) (effVer : Option String) (node : CommandSpec) : Bool :=
  let visible := inherited ++ node.options
  validCommandName node.name &&
  allValidOpts visible &&
  optNamesDistinct visible &&
  optLongsDistinct visible &&
  noNegBoolCollisions visible visible &&
  optShortsDistinct visible &&
  optReservedShortsOk node.shortHelp (node.shortVersion && effVer.isSome) visible &&
  optEnvVarsDistinct visible &&
  (if node.subcommands.isEmpty then true
   else node.args.isEmpty && allGlobal node.options && subNamesDistinct node.subcommands) &&
  argNamesDistinct node.args &&
  validArgOrder false false node.args

structure ValidateFrame where
  inherited : List OptSpec
  effectiveVersion : Option String
  node : CommandSpec

def pushSubFrames (visible : List OptSpec) (effVer : Option String) :
    List CommandSpec → List ValidateFrame → List ValidateFrame
  | [], acc => acc
  | sub :: rest, acc =>
    pushSubFrames visible effVer rest
      ({ inherited := visible, effectiveVersion := effectiveVersion effVer sub.version, node := sub } :: acc)

private theorem foldl_stackWeight_shift (frames : List ValidateFrame) (init : Nat) :
    frames.foldl (fun acc frame => acc + sizeOf frame.node) init =
      init + frames.foldl (fun acc frame => acc + sizeOf frame.node) 0 := by
  induction frames generalizing init with
  | nil => simp
  | cons f fs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + sizeOf f.node), ih (sizeOf f.node)]
    omega

private theorem pushSubFrames_weight (visible : List OptSpec) (effVer : Option String)
    (subs : List CommandSpec) (acc : List ValidateFrame) :
    (pushSubFrames visible effVer subs acc).foldl (fun a f => a + sizeOf f.node) 0 ≤
      sizeOf subs + acc.foldl (fun a f => a + sizeOf f.node) 0 := by
  induction subs generalizing acc with
  | nil => simp [pushSubFrames]
  | cons s ss ih =>
    simp only [pushSubFrames]
    have h := ih ({ inherited := visible, effectiveVersion := effectiveVersion effVer s.version, node := s } :: acc)
    have hcons :
        ({ inherited := visible, effectiveVersion := effectiveVersion effVer s.version, node := s } :: acc).foldl
          (fun a f => a + sizeOf f.node) 0 =
        sizeOf s + acc.foldl (fun a f => a + sizeOf f.node) 0 := by
      simp only [List.foldl_cons, Nat.zero_add]
      exact foldl_stackWeight_shift acc (sizeOf s)
    rw [hcons] at h
    simp only [List.cons.sizeOf_spec]
    omega

def validateStack (frames : List ValidateFrame) : Bool :=
  match frames with
  | [] => true
  | frame :: rest =>
    if validNode frame.inherited frame.effectiveVersion frame.node then
      let visible := frame.inherited ++ frame.node.options
      validateStack (pushSubFrames visible frame.effectiveVersion frame.node.subcommands rest)
    else
      false
termination_by frames.foldl (fun acc frame => acc + sizeOf frame.node) 0
decreasing_by
  have hpush := pushSubFrames_weight (frame.inherited ++ frame.node.options)
    frame.effectiveVersion frame.node.subcommands rest
  have hcons :
      (frame :: rest).foldl (fun acc f => acc + sizeOf f.node) 0 =
        sizeOf frame.node + rest.foldl (fun acc f => acc + sizeOf f.node) 0 := by
    simp only [List.foldl_cons, Nat.zero_add]
    exact foldl_stackWeight_shift rest (sizeOf frame.node)
  have hsub : sizeOf frame.node.subcommands < sizeOf frame.node := by
    cases frame.node
    simp only [CommandSpec.mk.sizeOf_spec]
    omega
  omega

def validateSpec (spec : CommandSpec) : Except CmdLineError Unit :=
  if validateStack [{ inherited := [], effectiveVersion := spec.version, node := spec }] then
    .ok ()
  else
    .error .invalidSpec

def splitLongEq : List Char → List Char → Option (String × String)
  | [], _ => none
  | '=' :: rest, keyRev => some (String.ofList keyRev.reverse, String.ofList rest)
  | c :: rest, keyRev => splitLongEq rest (c :: keyRev)

def findByLong (key : String) : List OptSpec → Option OptSpec
  | [] => none
  | opt :: rest => if opt.long == some key then some opt else findByLong key rest

def findNegBool (key : String) : List OptSpec → Option OptSpec
  | [] => none
  | opt :: rest =>
    if opt.kind == .bool && !opt.repeatable then
      match opt.long with
      | some l => if "no-" ++ l == key then some opt else findNegBool key rest
      | none => findNegBool key rest
    else
      findNegBool key rest

def findByShort (c : Char) : List OptSpec → Option OptSpec
  | [] => none
  | opt :: rest => if opt.short == some c then some opt else findByShort c rest

def findSubcommand (name : String) : List CommandSpec → Option CommandSpec
  | [] => none
  | sub :: rest => if sub.name == name then some sub else findSubcommand name rest

def lookupRecorded (name : String) : List (String × List OptValue) → Option (List OptValue)
  | [] => none
  | (k, vs) :: rest => if k == name then some vs else lookupRecorded name rest

def recordOptGo (name : String) (val : OptValue) :
    List (String × List OptValue) → List (String × List OptValue) → List (String × List OptValue)
  | [], acc => ((name, [val]) :: acc).reverse
  | (k, vs) :: rest, acc =>
    if k == name then acc.reverse ++ (k, val :: vs) :: rest
    else recordOptGo name val rest ((k, vs) :: acc)

def recordOpt (name : String) (val : OptValue)
    (recorded : List (String × List OptValue)) : List (String × List OptValue) :=
  recordOptGo name val recorded []

def lookupEnv (key : String) : List (String × String) → Option String
  | [] => none
  | (k, v) :: rest => if k == key then some v else lookupEnv key rest

inductive ShortOutcome where
  | help
  | version (v : String)
  | cont (consumedNext : Bool) (recorded : List (String × List OptValue))

def scanShortBundle (chars : List Char) (nextTok? : Option String) (shortHelp : Bool)
    (effVer : Option String) (visible : List OptSpec)
    (recorded : List (String × List OptValue)) : Except CmdLineError ShortOutcome :=
  match chars with
  | [] => .ok (.cont false recorded)
  | c :: rest =>
    if c == 'h' && shortHelp then
      .ok .help
    else match c == 'V', effVer with
    | true, some v => .ok (.version v)
    | _, _ =>
      match findByShort c visible with
      | none => .error (.unknownOption ("-" ++ String.singleton c))
      | some opt =>
        if !opt.repeatable && (lookupRecorded opt.name recorded).isSome then
          .error (.duplicateOption opt.name)
        else if opt.kind == .bool then
          scanShortBundle rest nextTok? shortHelp effVer visible
            (recordOpt opt.name (.bool true) recorded)
        else
          match rest with
          | _ :: _ =>
            let raw := String.ofList rest
            match parseValue opt.kind raw with
            | none => .error (.invalidValue opt.name raw)
            | some v => .ok (.cont false (recordOpt opt.name v recorded))
          | [] =>
            match nextTok? with
            | none => .error (.missingOptionValue opt.name)
            | some raw =>
              match parseValue opt.kind raw with
              | none => .error (.invalidValue opt.name raw)
              | some v => .ok (.cont true (recordOpt opt.name v recorded))

def resolveOptFallback (opt : OptSpec) (acc : List (String × List OptValue)) :
    Except CmdLineError (List (String × List OptValue)) :=
  match opt.default with
  | some d =>
    match parseValue opt.kind d with
    | some v => .ok ((opt.name, [v]) :: acc)
    | none => .error (.invalidValue opt.name d)
  | none =>
    if opt.required then
      .error (.missingOption opt.name)
    else if opt.kind == .bool && !opt.repeatable then
      .ok ((opt.name, [.bool false]) :: acc)
    else
      .ok acc

def resolveOptions (visible : List OptSpec) (recorded : List (String × List OptValue))
    (env : List (String × String)) (acc : List (String × List OptValue)) :
    Except CmdLineError (List (String × List OptValue)) :=
  match visible with
  | [] => .ok acc.reverse
  | opt :: rest =>
    match lookupRecorded opt.name recorded with
    | some vsRev => resolveOptions rest recorded env ((opt.name, vsRev.reverse) :: acc)
    | none =>
      let envVal? :=
        match opt.envVar with
        | none => none
        | some k =>
          match lookupEnv k env with
          | some v => if v.isEmpty then none else some v
          | none => none
      match envVal? with
      | some raw =>
        match parseValue opt.kind raw with
        | some v => resolveOptions rest recorded env ((opt.name, [v]) :: acc)
        | none => .error (.invalidValue opt.name raw)
      | none =>
        match resolveOptFallback opt acc with
        | .ok nextAcc => resolveOptions rest recorded env nextAcc
        | .error e => .error e

def parsePosList (argName : String) (kind : ValueKind) :
    List String → List OptValue → Except CmdLineError (List OptValue)
  | [], acc => .ok acc.reverse
  | raw :: rest, acc =>
    match parseValue kind raw with
    | some v => parsePosList argName kind rest (v :: acc)
    | none => .error (.invalidValue argName raw)

def resolveArgs (specs : List ArgSpec) (positionals : List String)
    (acc : List (String × List OptValue)) :
    Except CmdLineError (List (String × List OptValue)) :=
  match specs with
  | [] =>
    match positionals with
    | [] => .ok acc.reverse
    | tok :: _ => .error (.unexpectedArgument tok)
  | arg :: rest =>
    if arg.variadic then
      match positionals with
      | [] =>
        if arg.required then .error (.missingArgument arg.name)
        else resolveArgs rest [] acc
      | _ :: _ =>
        match parsePosList arg.name arg.kind positionals [] with
        | .error e => .error e
        | .ok vals => resolveArgs rest [] ((arg.name, vals) :: acc)
    else
      match positionals with
      | raw :: more =>
        match parseValue arg.kind raw with
        | none => .error (.invalidValue arg.name raw)
        | some v => resolveArgs rest more ((arg.name, [v]) :: acc)
      | [] =>
        match arg.default with
        | some d =>
          match parseValue arg.kind d with
          | none => .error (.invalidValue arg.name d)
          | some v => resolveArgs rest [] ((arg.name, [v]) :: acc)
        | none =>
          if arg.required then .error (.missingArgument arg.name)
          else resolveArgs rest [] acc

def scan (args : List String) (node : CommandSpec) (inherited : List OptSpec)
    (effVer : Option String) (pathRev : List String) (afterDD : Bool)
    (recorded : List (String × List OptValue)) (posRev : List String)
    (env : List (String × String)) : Except CmdLineError ParseResult :=
  let visible := inherited ++ node.options
  match args with
  | [] =>
    if !node.subcommands.isEmpty then
      .error (.missingArgument node.name)
    else
      match resolveOptions visible recorded env [] with
      | .error e => .error e
      | .ok resolvedOpts =>
        match resolveArgs node.args posRev.reverse [] with
        | .error e => .error e
        | .ok resolvedArgs =>
          .ok (.parsed {
            subcommandPath := pathRev.reverse
            options := resolvedOpts
            args := resolvedArgs
          })
  | tok :: rest =>
    if afterDD then
      if node.subcommands.isEmpty then
        scan rest node inherited effVer pathRev true recorded (tok :: posRev) env
      else
        .error (.unexpectedArgument tok)
    else
      match tok.toList with
      | ['-', '-'] =>
        scan rest node inherited effVer pathRev true recorded posRev env
      | '-' :: '-' :: body =>
        match splitLongEq body [] with
        | some (key, val) =>
          if key == "help" then
            .error (.unexpectedOptionValue "help")
          else if key == "version" then
            if effVer.isSome then .error (.unexpectedOptionValue "version")
            else .error (.unknownOption tok)
          else
            match findByLong key visible with
            | some opt =>
              if opt.kind == .bool && opt.repeatable then
                .error (.unexpectedOptionValue opt.name)
              else if !opt.repeatable && (lookupRecorded opt.name recorded).isSome then
                .error (.duplicateOption opt.name)
              else
                match parseValue opt.kind val with
                | none => .error (.invalidValue opt.name val)
                | some v =>
                  scan rest node inherited effVer pathRev false (recordOpt opt.name v recorded) posRev env
            | none =>
              match findNegBool key visible with
              | some opt => .error (.unexpectedOptionValue opt.name)
              | none => .error (.unknownOption tok)
        | none =>
          let key := String.ofList body
          if key == "help" then
            .ok (.help pathRev.reverse)
          else if key == "version" then
            match effVer with
            | some v => .ok (.version pathRev.reverse v)
            | none => .error (.unknownOption "--version")
          else
            match findByLong key visible with
            | some opt =>
              if !opt.repeatable && (lookupRecorded opt.name recorded).isSome then
                .error (.duplicateOption opt.name)
              else if opt.kind == .bool then
                scan rest node inherited effVer pathRev false
                  (recordOpt opt.name (.bool true) recorded) posRev env
              else
                match rest with
                | [] => .error (.missingOptionValue opt.name)
                | raw :: more =>
                  match parseValue opt.kind raw with
                  | none => .error (.invalidValue opt.name raw)
                  | some v =>
                    scan more node inherited effVer pathRev false
                      (recordOpt opt.name v recorded) posRev env
            | none =>
              match findNegBool key visible with
              | some opt =>
                if (lookupRecorded opt.name recorded).isSome then
                  .error (.duplicateOption opt.name)
                else
                  scan rest node inherited effVer pathRev false
                    (recordOpt opt.name (.bool false) recorded) posRev env
              | none => .error (.unknownOption tok)
      | '-' :: c :: cs =>
        let shortVer := if node.shortVersion then effVer else none
        match scanShortBundle (c :: cs) rest.head? node.shortHelp shortVer visible recorded with
        | .error e => .error e
        | .ok .help => .ok (.help pathRev.reverse)
        | .ok (.version v) => .ok (.version pathRev.reverse v)
        | .ok (.cont false recorded') =>
          scan rest node inherited effVer pathRev false recorded' posRev env
        | .ok (.cont true recorded') =>
          match rest with
          | _ :: more => scan more node inherited effVer pathRev false recorded' posRev env
          | [] => .error (.missingOptionValue "")
      | _ =>
        if node.subcommands.isEmpty then
          scan rest node inherited effVer pathRev false recorded (tok :: posRev) env
        else
          match findSubcommand tok node.subcommands with
          | none => .error (.unknownSubcommand tok)
          | some sub =>
            scan rest sub visible (effectiveVersion effVer sub.version)
              (tok :: pathRev) false recorded posRev env

def parse (spec : CommandSpec) (args : List String) (env : List (String × String)) :
    Except CmdLineError ParseResult :=
  match validateSpec spec with
  | .error e => .error e
  | .ok () => scan args spec [] spec.version [] false [] [] env

def walkSubcommands (path : List String) (inherited : List OptSpec)
    (node : CommandSpec) : Except CmdLineError (List OptSpec × CommandSpec) :=
  match path with
  | [] =>
    if node.subcommands.isEmpty then
      .ok (inherited, node)
    else
      .error (.missingArgument node.name)
  | seg :: rest =>
    match findSubcommand seg node.subcommands with
    | none => .error (.unknownSubcommand seg)
    | some sub =>
      walkSubcommands rest (inherited ++ node.options) sub

def flagToken (opt : OptSpec) : String :=
  match opt.long with
  | some l => "--" ++ l
  | none =>
    match opt.short with
    | some c => "-" ++ String.singleton c
    | none => ""

def defaultIsBoolTrue (opt : OptSpec) : Bool :=
  match opt.default with
  | some d => parseValue .bool d == some (.bool true)
  | none => false

def pushRepeatableBool (optName flag : String) :
    List OptValue → List String → Except CmdLineError (List String)
  | [], acc => .ok acc
  | .bool true :: rest, acc => pushRepeatableBool optName flag rest (flag :: acc)
  | v :: _, _ => .error (.invalidValue optName (formatValue v))

def pushNonBoolOptVals (optName flag : String) (kind : ValueKind) :
    List OptValue → List String → Except CmdLineError (List String)
  | [], acc => .ok acc
  | v :: rest, acc =>
    if valueMatchesKind kind v then
      pushNonBoolOptVals optName flag kind rest (formatValue v :: flag :: acc)
    else
      .error (.invalidValue optName (formatValue v))

def renderOptions (visible : List OptSpec) (entries : List (String × List OptValue))
    (acc : List String) : Except CmdLineError (List String) :=
  match visible with
  | [] =>
    match entries with
    | [] => .ok acc.reverse
    | (k, _) :: _ => .error (.unknownOption k)
  | opt :: restVisible =>
    match entries with
    | (k, vals) :: restEntries =>
      if k == opt.name then
        match vals with
        | [] => .error (.missingOption opt.name)
        | v :: vs =>
          if !opt.repeatable && !vs.isEmpty then
            .error (.duplicateOption opt.name)
          else
            let flag := flagToken opt
            if opt.kind == .bool then
              if opt.repeatable then
                match pushRepeatableBool opt.name flag (v :: vs) acc with
                | .error e => .error e
                | .ok acc' => renderOptions restVisible restEntries acc'
              else
                match v with
                | .bool true => renderOptions restVisible restEntries (flag :: acc)
                | .bool false =>
                  if opt.required || defaultIsBoolTrue opt then
                    match opt.long with
                    | some l => renderOptions restVisible restEntries (("--no-" ++ l) :: acc)
                    | none => .error (.invalidValue opt.name "false")
                  else
                    renderOptions restVisible restEntries acc
                | _ => .error (.invalidValue opt.name (formatValue v))
            else
              match pushNonBoolOptVals opt.name flag opt.kind (v :: vs) acc with
              | .error e => .error e
              | .ok acc' => renderOptions restVisible restEntries acc'
      else if opt.required || opt.default.isSome || (opt.kind == .bool && !opt.repeatable) then
        .error (.missingOption opt.name)
      else
        renderOptions restVisible entries acc
    | [] =>
      if opt.required || opt.default.isSome || (opt.kind == .bool && !opt.repeatable) then
        .error (.missingOption opt.name)
      else
        renderOptions restVisible [] acc

def pushArgVals (argName : String) (kind : ValueKind) :
    List OptValue → List String → Except CmdLineError (List String)
  | [], acc => .ok acc
  | v :: rest, acc =>
    if valueMatchesKind kind v then
      pushArgVals argName kind rest (formatValue v :: acc)
    else
      .error (.invalidValue argName (formatValue v))

def renderPosArgs (specs : List ArgSpec) (entries : List (String × List OptValue))
    (omitted? : Option String) (acc : List String) : Except CmdLineError (List String) :=
  match specs with
  | [] =>
    match entries with
    | [] => .ok acc.reverse
    | (k, _) :: _ => .error (.unexpectedArgument k)
  | arg :: restSpecs =>
    match entries with
    | (k, vals) :: restEntries =>
      if k == arg.name then
        match vals with
        | [] => .error (.missingArgument arg.name)
        | _ :: _ =>
          if !arg.variadic && vals.length != 1 then
            .error (.unexpectedArgument arg.name)
          else
            match omitted? with
            | some missingName =>
              match arg.default with
              | some d =>
                match parseValue arg.kind d with
                | some dv =>
                  if !arg.variadic && vals == [dv] then
                    renderPosArgs restSpecs restEntries (some missingName) acc
                  else
                    .error (.missingArgument missingName)
                | none => .error (.invalidValue arg.name d)
              | none => .error (.missingArgument missingName)
            | none =>
              match pushArgVals arg.name arg.kind vals acc with
              | .error e => .error e
              | .ok acc' => renderPosArgs restSpecs restEntries none acc'
      else if arg.required || arg.default.isSome then
        .error (.missingArgument arg.name)
      else
        let nextOmitted := match omitted? with | some m => some m | none => some arg.name
        renderPosArgs restSpecs entries nextOmitted acc
    | [] =>
      if arg.required || arg.default.isSome then
        .error (.missingArgument arg.name)
      else
        let nextOmitted := match omitted? with | some m => some m | none => some arg.name
        renderPosArgs restSpecs [] nextOmitted acc

def anyStartsWithDash : List String → Bool
  | [] => false
  | s :: rest =>
    match s.toList with
    | '-' :: _ => true
    | _ => anyStartsWithDash rest

def renderArgs (spec : CommandSpec) (cmd : ParsedCmd) : Except CmdLineError (List String) :=
  match validateSpec spec with
  | .error e => .error e
  | .ok () =>
    match walkSubcommands cmd.subcommandPath [] spec with
    | .error e => .error e
    | .ok (inherited, leaf) =>
      match renderOptions (inherited ++ leaf.options) cmd.options [] with
      | .error e => .error e
      | .ok optToks =>
        match renderPosArgs leaf.args cmd.args none [] with
        | .error e => .error e
        | .ok posToks =>
          let sep := if anyStartsWithDash posToks then ["--"] else []
          .ok (cmd.subcommandPath ++ optToks ++ sep ++ posToks)

end LeanSwe.Pure.CmdLine.Impl
