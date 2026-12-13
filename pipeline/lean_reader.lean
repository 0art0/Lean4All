/- The Lean-reader conformance test of the rocq4all dialect (export/FORMAT.md,
   section 5), run by run_tests.sh when Lean and lean4export are available.
   It imports lean4export's own reader (Export/Parse.lean, compiled by
   run_tests.sh) and runs with `lean --run lean_reader.lean MODE ARGS`:

   - `read FILE`: `Export.parseStream` on FILE; prints `PARSED n` (n
     constants) and exits 0, or `FAILED message` and exits 1;
   - `conform FILE OUT`, for a file FILE of the rocq4all dialect: Lean's
     reader must read
     * OUT.prefix, the meta line and the lines of FILE before its first
       Rocq-only record (a Rocq-only top-level tag, or an `ie` record with
       a Rocq-only tag), and
     * OUT.shared, the meta line and every shared record of FILE (`in`,
       `il`, `ie` with a tag Lean knows) that does not refer to a dropped
       expression, that is every record that a Lean reader reads with its
       Lean meaning, with the extra inner keys (`relevance`, `ind`,
       `npars`) that it must ignore;
     and it must fail on FILE itself with "Unknown export object" (at the
     first Rocq-only record).  Prints `ok: ...` and exits 0, or `FAIL: ...`
     and exits 1. -/
import Export.Parse
open Lean

def rocqOnlyTags : List String :=
  ["prop", "ind", "construct", "natLit", "uint63Lit", "floatLit", "primStringLit",
   "cast", "case", "fix", "cofix", "unsupported",
   "univs", "retro", "rconst", "rinductive"]

def idKeys : List String := ["in", "il", "ie"]

/-- The fields of `ie` records that refer to other expressions. -/
def exprRefs : String → List String
  | "app" => ["fn", "arg"]
  | "lam" | "forallE" => ["type", "body"]
  | "letE" => ["type", "value", "body"]
  | "proj" => ["struct"]
  | "mdata" => ["expr"]
  | _ => []

structure Record where
  idKey : Option (String × Nat)
  tag : String
  payload : Json

def record (line : String) : Except String Record := do
  let .obj obj ← Json.parse line | throw "not an object"
  let kv := obj.toList
  let ids := kv.filter (idKeys.contains ·.1)
  let tags := kv.filter (!idKeys.contains ·.1)
  let [(tag, payload)] := tags | throw "not exactly one tag"
  match ids with
  | [] => return { idKey := none, tag, payload }
  | [(k, .num n)] =>
    match n.mantissa.toNat? with
    | some i => if n.exponent == 0 then return { idKey := some (k, i), tag, payload }
                else throw "bad id"
    | none => throw "bad id"
  | _ => throw "bad id key"

def rocqOnly (r : Record) : Bool := rocqOnlyTags.contains r.tag

def refsOf (r : Record) : List Nat :=
  (exprRefs r.tag).filterMap fun k =>
    match r.payload.getObjVal? k with
    | .ok (.num n) => n.mantissa.toNat?
    | _ => none

def lines (path : String) : IO (Array String) := do
  return (← IO.FS.lines path).filter (!·.isEmpty)

def writeLines (out : String) (ls : Array String) : IO Unit :=
  IO.FS.writeFile out (String.join (ls.toList.map (· ++ "\n")))

/-- Lean's reader on a file: the number of constants, or the error. -/
def readFile (path : String) : IO (Except String Nat) := do
  let h ← IO.FS.Handle.mk path .read
  try
    let env ← Export.parseStream (IO.FS.Stream.ofHandle h)
    return .ok env.constOrder.size
  catch e =>
    return .error (toString e)

def prefixLines (ls : Array String) : Except String (Array String) := do
  let mut kept := #[]
  for l in ls[1:] do
    let r ← (record l).mapError (s!"{·}: {l}")
    if rocqOnly r then break
    kept := kept.push l
  return ls[:1].toArray ++ kept

def sharedLines (ls : Array String) : Except String (Array String) := do
  let mut kept := #[]
  let mut dropped : Std.HashSet Nat := {}
  for l in ls[1:] do
    let r ← (record l).mapError (s!"{·}: {l}")
    if r.idKey.isNone || rocqOnly r || (refsOf r).any dropped.contains then
      if let some ("ie", i) := r.idKey then dropped := dropped.insert i
    else
      kept := kept.push l
  return ls[:1].toArray ++ kept

def main (args : List String) : IO UInt32 := do
  match args with
  | ["read", path] =>
    match ← readFile path with
    | .ok n => IO.println s!"PARSED {n}"; return 0
    | .error e => IO.println s!"FAILED {e}"; return 1
  | ["conform", path, out] =>
    let ls ← lines path
    let (.ok pre, .ok shared) := (prefixLines ls, sharedLines ls)
      | IO.println "FAIL: not a file of records"; return 1
    writeLines s!"{out}.prefix" pre
    writeLines s!"{out}.shared" shared
    let mut ok := true
    let mut report := ""
    -- The prefix before the first Rocq-only record and the shared records
    -- read with their Lean meaning.
    for (label, file, n) in [("prefix", s!"{out}.prefix", pre.size - 1),
                             ("shared", s!"{out}.shared", shared.size - 1)] do
      match ← readFile file with
      | .ok _ => report := report ++ s!"{label} {n} read, "
      | .error e => ok := false; report := report ++ s!"{label} {n} FAILED ({e}), "
    -- The full file fails cleanly at a Rocq-only record.
    match ← readFile path with
    | .ok _ => ok := false; report := report ++ "full file read (expected a failure)"
    | .error e =>
      if e.startsWith "Unknown export object" then report := report ++ s!"full: {e}"
      else ok := false; report := report ++ s!"full FAILED otherwise ({e})"
    IO.println s!"{if ok then "ok" else "FAIL"}: {report}"
    return if ok then 0 else 1
  | _ =>
    IO.eprintln "usage: lean --run lean_reader.lean (read FILE | conform FILE OUT)"
    return 3
