import CRNT.Interop.Analysis

/-!
# The `analyze` executable

A compiled command-line analyzer: it reads a `NetworkData` (or a JSON array of them) from stdin
(or a file via `--input <path>` / positional `<path>`) and writes the corresponding `Analysis`
(or array) as JSON to stdout. Because it runs the *compiled* `NetworkData.analyze`, it produces
structural invariants at native speed with no per-network elaboration — the throughput path for
bulk scoring.

**Trust boundary.** This executable uses compiled evaluation (compiler trust), so it lives outside
the kernel-checked guarantees of the `CRNT` library. The library's `analyze_*_eq` bridges relate each reported
field to its propositional definition; for a kernel-checked certificate of a specific network, use
the codegen contract (`docs/generated-certificates.md`) instead.

Usage:

    echo '{"numSpecies":2,"reactions":[{"source":[1,0],"target":[0,1]},
           {"source":[0,1],"target":[1,0]}]}' | lake exe analyze
    lake exe analyze --pretty --strict network.json
-/

open CRNT
open Lean (Json fromJson? toJson)

private structure CliOptions where
  showHelp : Bool := false
  showVersion : Bool := false
  pretty : Bool := false
  strict : Bool := false
  inputPath : Option System.FilePath := none

private def usage : String :=
  s!"Usage: analyze [OPTIONS] [FILE]

Read a NetworkData JSON object (or JSON array of objects) from FILE or stdin
and write the corresponding Analysis JSON (contract v{analysisVersion}) to stdout.

Options:
  -h, --help          Show this help message and exit
  --version           Print contract version and exit
  --pretty            Pretty-print JSON output
  --strict            Reject reactions whose source/target length != numSpecies
  -i, --input FILE    Read JSON input from FILE instead of stdin"

private def parseArgs : List String → CliOptions → Except String CliOptions
  | [], opts => .ok opts
  | "-h" :: rest, opts | "--help" :: rest, opts =>
      parseArgs rest { opts with showHelp := true }
  | "--version" :: rest, opts =>
      parseArgs rest { opts with showVersion := true }
  | "--pretty" :: rest, opts =>
      parseArgs rest { opts with pretty := true }
  | "--strict" :: rest, opts =>
      parseArgs rest { opts with strict := true }
  | "-i" :: path :: rest, opts | "--input" :: path :: rest, opts =>
      match opts.inputPath with
      | some _ => .error "multiple input files specified"
      | none => parseArgs rest { opts with inputPath := some ⟨path⟩ }
  | "-i" :: [], _ | "--input" :: [], _ =>
      .error "missing file argument for --input"
  | arg :: rest, opts =>
      if arg.startsWith "-" then
        .error s!"unknown option '{arg}'"
      else
        match opts.inputPath with
        | some _ => .error s!"unexpected positional argument '{arg}'"
        | none => parseArgs rest { opts with inputPath := some ⟨arg⟩ }

private def validateStrict (d : NetworkData) : Except String Unit := do
  for h : i in [0:d.reactions.size] do
    let r := d.reactions[i]
    if r.source.size != d.numSpecies then
      throw s!"reaction {i} source length {r.source.size} != numSpecies {d.numSpecies}"
    if r.target.size != d.numSpecies then
      throw s!"reaction {i} target length {r.target.size} != numSpecies {d.numSpecies}"

private def analyzeOne (strict : Bool) (jn : Json) : Except String Json := do
  let d ← fromJson? (α := NetworkData) jn
  if strict then
    validateStrict d
  pure (toJson d.analyze)

/-- Analyze one network, or each element of a JSON array of networks. -/
def analyzeJson (j : Json) (strict : Bool := false) : Except String Json :=
  match j.getArr? with
  | .ok arr => do
      let outs ← arr.mapM (analyzeOne strict)
      pure (Json.arr outs)
  | .error _ => analyzeOne strict j

def main (args : List String) : IO Unit := do
  let opts ← match parseArgs args {} with
    | .ok o => pure o
    | .error e =>
        IO.eprintln s!"analyze: {e}\n{usage}"
        IO.Process.exit 2
  if opts.showHelp then
    IO.println usage
    return
  if opts.showVersion then
    IO.println s!"crnt-lean analyze (contract v{analysisVersion})"
    return
  let input ← match opts.inputPath with
    | some p => IO.FS.readFile p
    | none => (← IO.getStdin).readToEnd
  match Json.parse input >>= (fun j => analyzeJson j opts.strict) with
  | .ok out =>
      IO.println (if opts.pretty then out.pretty else out.compress)
  | .error e =>
      IO.eprintln s!"analyze: invalid NetworkData JSON: {e}"
      IO.Process.exit 1
