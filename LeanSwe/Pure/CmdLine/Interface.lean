import LeanSwe.Pure.CmdLine.Types
import LeanSwe.Pure.CmdLine.Impl

namespace LeanSwe.Pure.CmdLine

/--
Validate `spec` and every nested subcommand against the schema contract, returning `CmdLineError.invalidSpec` when invalid.

Checks command names (non-empty, not starting with `-`, no NUL or whitespace `' '`, `'\t'`, `'\n'`,
`'\r'`), option names (checked only to be non-empty), at least one of `long` or `short`, long flag
syntax (non-empty, not starting with `-`, no `=`, NUL, or whitespace `' '`, `'\t'`, `'\n'`, `'\r'`,
not `"help"` or `"version"`, and not starting with `"no-"` for `.bool` options), ASCII short flags
in byte range `0x21`..`0x7E` (excluding `'-'` and `'='`), non-empty `.choice` lists of distinct
non-empty strings, environment variable names (non-empty, no `=` or NUL), disjointness of `default`
from `required` and `repeatable`, parseability of defaults, visibility uniqueness of `name`, `long`,
`short`, and `envVar` across inherited ancestor options and the node's own options (including
collisions with `"no-<bool>"`, `-h` when `shortHelp` is enabled, and `-V` when `shortVersion` is
enabled with an effective version), parent-command restrictions (commands with subcommands declare
no positional arguments and use distinct subcommand names; all options declared on a command with
subcommands are inherited unconditionally by every nested subcommand), and positional argument
layout (distinct non-empty names, no argument after a `variadic` argument, no `required` argument
after an optional argument, and defaults only on optional non-variadic arguments).
-/
def validateSpec (spec : CommandSpec) : Except CmdLineError Unit :=
  Impl.validateSpec spec

/--
Validate `spec`, scan `args` strictly left to right, and resolve options and positional arguments.

Stops immediately with `ParseResult.help` on `--help` or enabled `-h`, and with
`ParseResult.version` on `--version` or enabled `-V` when an effective version is defined (inherited
from the nearest ancestor when a subcommand sets `version := none`). Before `--`, `--<key>=<val>`
supplies an inline value (rejected with `unexpectedOptionValue` for repeatable `.bool` options,
negated `--no-<bool>` flags, `help`, and enabled `version`), `--<key>` records `.bool true` or
consumes the next token unconditionally, `--no-<bool>` records `.bool false` for non-repeatable
`.bool` options, `-` alone is a literal non-option token, and `-<chars>` scans short flags left to
right using the remaining characters of the same token verbatim (without stripping `=`) or the next
token for value-taking options. `--no-<bool>=<val>` and repeatable `.bool` `--<key>=<val>` return
`unexpectedOptionValue` before duplicate checking; otherwise duplicate checks for non-repeatable
options run immediately upon matching the option, before reading a following value token or parsing
the value. Once `--` appears on a parent command, the next token fails with `unexpectedArgument` and
end-of-input fails with `missingArgument`; on a leaf command, tokens after `--` are collected
literally as positionals.

Resolution emits visible options in declaration order with precedence CLI over the first matching
`env` entry when non-empty (an empty first matching `env` entry shadows later entries for the same
key and falls through; for repeatable `.bool` options, a non-empty `env` value accepts only truthy
boolean literals and returns `invalidValue` on falsy or unrecognized literals), then `default`,
then `missingOption` if `required`, then `[.bool false]` for unset optional non-repeatable
booleans, omitting all other absent options.
-/
def parse (spec : CommandSpec) (args : List String) (env : List (String × String) := []) :
    Except CmdLineError ParseResult :=
  Impl.parse spec args env

/--
Validate `spec` and render a canonical `ParsedCmd` back into argv tokens.

Requires `cmd.subcommandPath` to terminate at a leaf command, `cmd.options` to match visible
declaration order and typing (including defaults and `[.bool false]` entries for unset optional
non-repeatable booleans, non-empty value lists, singletons for non-repeatable options, and only
`.bool true` entries for repeatable booleans), and `cmd.args` to match leaf argument declaration order
and typing (including defaults). For each present positional entry, an empty value list (returning
`missingArgument`) or a multi-element list on a non-variadic argument (returning
`unexpectedArgument`) is rejected before checking an earlier omission. If an optional non-variadic
positional argument is omitted, later present entries are accepted only when they are non-variadic
and carry their parsed default value (in which case no trailing token is emitted), while later
optional entries without defaults may also remain omitted; otherwise `missingArgument` is returned
for the first omitted position. Emits the subcommand path, canonical flags (preferring `--<long>` over
`-<short>`, emitting `--no-<long>` for `false` on required or default-`true` non-repeatable booleans
and failing with `invalidValue` if such an option has no `long` name), `"--"` if and only if any
rendered positional token starts with `-`, and the formatted positional values.
-/
def renderArgs (spec : CommandSpec) (cmd : ParsedCmd) : Except CmdLineError (List String) :=
  Impl.renderArgs spec cmd

end LeanSwe.Pure.CmdLine
