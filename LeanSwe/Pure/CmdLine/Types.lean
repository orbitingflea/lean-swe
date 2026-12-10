namespace LeanSwe.Pure.CmdLine

/-- Supported typed value schemas for CLI options and positional arguments. -/
inductive ValueKind where
  /-- Arbitrary UTF-8 string value. -/
  | string
  /-- ASCII case-insensitive boolean (`true`/`1`/`yes`/`on` or `false`/`0`/`no`/`off`). -/
  | bool
  /-- Non-negative integer formatted as non-empty ASCII decimal digits. -/
  | nat
  /-- Signed integer formatted as an optional leading `-` followed by non-empty ASCII decimal digits. -/
  | int
  /-- Exact string membership within a non-empty list of distinct non-empty choices. -/
  | choice (options : List String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Typed value produced by parsing a CLI option, environment variable, default, or argument. -/
inductive OptValue where
  /-- String value. -/
  | string (val : String)
  /-- Boolean value. -/
  | bool (val : Bool)
  /-- Natural number value. -/
  | nat (val : Nat)
  /-- Signed integer value. -/
  | int (val : Int)
  /-- Matched choice string. -/
  | choice (val : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Declarative specification for a single CLI option flag. -/
structure OptSpec where
  /-- Canonical key stored in `ParsedCmd.options`. -/
  name : String
  /-- Optional long flag name without the leading `--`. -/
  long : Option String := none
  /-- Optional single-character ASCII short flag in byte range `0x21`..`0x7E`, excluding `'-'` and `'='`, without the leading `-`. -/
  short : Option Char := none
  /-- Expected typed value schema. -/
  kind : ValueKind := .string
  /-- Whether a value must be supplied via CLI or environment variable. -/
  required : Bool := false
  /-- Whether multiple CLI occurrences are permitted. -/
  repeatable : Bool := false
  /-- Optional raw default value parsed according to `kind` when omitted on CLI and env. -/
  default : Option String := none
  /-- Optional environment variable consulted when omitted on CLI. -/
  envVar : Option String := none
  /-- Parent commands (with non-empty `subcommands`) must set `global := true` on every local option (all of which propagate to subcommands); has no effect on leaf commands. -/
  global : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Declarative specification for a single positional CLI argument. -/
structure ArgSpec where
  /-- Canonical key stored in `ParsedCmd.args`. -/
  name : String
  /-- Expected typed value schema. -/
  kind : ValueKind := .string
  /-- Whether at least one positional token must be supplied. -/
  required : Bool := true
  /-- Whether this trailing argument consumes all remaining positional tokens. -/
  variadic : Bool := false
  /-- Optional raw default value parsed according to `kind` when omitted. -/
  default : Option String := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Declarative specification for a CLI command or subcommand tree node. -/
structure CommandSpec where
  /-- Command or subcommand token name. -/
  name : String
  /-- Optional version string returned for `--version` or `-V`. -/
  version : Option String := none
  /-- Whether `-h` acts as a shorthand for `--help` on this command. -/
  shortHelp : Bool := true
  /-- Whether `-V` acts as a shorthand for `--version` when an effective version is set. -/
  shortVersion : Bool := true
  /-- Options declared directly on this command. -/
  options : List OptSpec := []
  /-- Positional arguments declared on this command. -/
  args : List ArgSpec := []
  /-- Direct child subcommands dispatched by exact name match. -/
  subcommands : List CommandSpec := []

instance : Inhabited CommandSpec where
  default := { name := "" }

private def commandSpecBeq : CommandSpec → CommandSpec → Bool
  | .mk n1 v1 sh1 sv1 o1 a1 s1, .mk n2 v2 sh2 sv2 o2 a2 s2 =>
    n1 == n2 &&
    v1 == v2 &&
    sh1 == sh2 &&
    sv1 == sv2 &&
    o1 == o2 &&
    a1 == a2 &&
    goList s1 s2
where
  goList : List CommandSpec → List CommandSpec → Bool
    | [], [] => true
    | x :: xs, y :: ys => commandSpecBeq x y && goList xs ys
    | _, _ => false

/-- Structural boolean equality on `CommandSpec`, comparing subcommands in order. -/
instance : BEq CommandSpec where
  beq := commandSpecBeq

private def commandSpecRepr : CommandSpec → Nat → Std.Format
  | .mk n v sh sv o a s, p =>
    Repr.addAppParen
      ("{ name := " ++ repr n ++
        ", version := " ++ repr v ++
        ", shortHelp := " ++ repr sh ++
        ", shortVersion := " ++ repr sv ++
        ", options := " ++ repr o ++
        ", args := " ++ repr a ++
        ", subcommands := [" ++ goList s ++ "] }")
      p
where
  goList : List CommandSpec → Std.Format
    | [] => .nil
    | [x] => commandSpecRepr x 0
    | x :: xs => commandSpecRepr x 0 ++ ", " ++ goList xs

instance : Repr CommandSpec where
  reprPrec := commandSpecRepr

/-- Resolved command invocation produced by `parse` and consumed by `renderArgs`. -/
structure ParsedCmd where
  /-- Matched subcommand token path from the root command (`[]` at the root). -/
  subcommandPath : List String
  /-- Resolved visible options in declaration order. -/
  options : List (String × List OptValue)
  /-- Resolved positional arguments in declaration order. -/
  args : List (String × List OptValue)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Successful outcome returned by `parse`. -/
inductive ParseResult where
  /-- Parsing and value resolution succeeded for a leaf command. -/
  | parsed (cmd : ParsedCmd)
  /-- Help was requested via `--help` or `-h` at `subcommandPath`. -/
  | help (subcommandPath : List String)
  /-- Version was requested via `--version` or `-V` at `subcommandPath`. -/
  | version (subcommandPath : List String) (version : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Error returned by `validateSpec`, `parse`, or `renderArgs`. -/
inductive CmdLineError where
  /-- The `CommandSpec` violates schema validity requirements. -/
  | invalidSpec
  /-- An unrecognized option flag token during `parse`, or an extra or out-of-order trailing option key in `renderArgs`. -/
  | unknownOption (token : String)
  /-- A value-taking option ended without a following argument token. -/
  | missingOptionValue (optionName : String)
  /-- An inline `=` value was supplied to a flag that does not accept one. -/
  | unexpectedOptionValue (optionName : String)
  /-- A non-repeatable option was specified more than once in `parse`, or carried multiple values in `renderArgs`. -/
  | duplicateOption (optionName : String)
  /-- A required option was absent during `parse`, or `renderArgs` received an empty value list or lacked a required, defaulted, or optional non-repeatable boolean entry (including out-of-order entries). -/
  | missingOption (optionName : String)
  /-- A required subcommand or positional argument was missing, or `renderArgs` received an empty value list, lacked a required or defaulted entry (including out-of-order entries), or saw a non-default or variadic entry after an omitted optional positional (reporting the first omitted name). -/
  | missingArgument (argName : String)
  /-- An extra positional token on a leaf command or any token after `--` on a parent command in `parse`, or an extra or out-of-order trailing argument key or multi-value non-variadic entry (reporting `argName`) in `renderArgs`. -/
  | unexpectedArgument (token : String)
  /-- A raw string failed parsing for `name`, or `renderArgs` found a mistyped value, a non-`true` repeatable boolean, or `false` on a short-only required or default-`true` non-repeatable boolean. -/
  | invalidValue (name : String) (raw : String)
  /-- A token did not match any declared subcommand name. -/
  | unknownSubcommand (token : String)
  deriving Repr, BEq, DecidableEq, Inhabited

end LeanSwe.Pure.CmdLine
