import Lean
/-!
# Declaration map: every QPLean declaration and what it uses

    lake env lean --run docs/assets/DeclMap.lean > docs/assets/declmap.json

Loads the built library and writes, for every declaration a reader could name, its module, its
kind (theorem, def, type) and the QPLean declarations its statement and proof use. Compiler
leftovers (`match_1`, `_proof_1`, `eq_1`, recursors, constructors, field projections) are folded
into the declaration they belong to, so an edge means "this mentions that". `declmap.py` draws
the map from the JSON; `pipeline/theorems.py` lists what each theorem rests on.
-/
open Lean

/-- Suffixes Lean adds to auxiliary declarations; such a declaration belongs to its prefix. -/
def auxSuffix (s : String) : Bool :=
  s.startsWith "_" || s.startsWith "match_" || s.startsWith "eq_" || s.startsWith "proof_" ||
  ["rec", "recOn", "casesOn", "below", "brecOn", "ibelow", "binductionOn", "noConfusion",
   "noConfusionType", "induct", "inj", "injEq", "sizeOf_spec", "ctorIdx", "toCtorIdx", "eq_def",
   "unfold", "fun_cases", "mutual_induct", "ofNat", "toNat", "ofNat_ctorIdx", "ctorElim",
   "ctorElimType", "elim"].contains s

def inLib (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  let m := env.header.moduleNames[idx.toNat]!
  if (`QPLean).isPrefixOf m then some m else none

/-- The reader-facing declaration a constant belongs to, if it is one of ours. -/
partial def owner (env : Environment) (n : Name) : Option Name := do
  let _ ← inLib env n
  match n with
  | .str p s =>
    -- derived and hand-written instances (Repr, BEq, Decidable …) are plumbing, not content
    if n.components.any (·.toString.startsWith "inst") then none
    if auxSuffix s || n.isInternal then return (← owner env p)
    match env.find? n with
    | some (.ctorInfo c) => owner env c.induct
    | some _ =>
      if let some info := env.getProjectionFnInfo? n then
        if let some (.ctorInfo c) := env.find? info.ctorName then return (← owner env c.induct)
      return n
    | none => none
  | _ => none

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .inductInfo _ => "type"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "def"
  | _ => "def"

def jstr (s : String) : String := (Json.str s).compress

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `QPLean }] {} (trustLevel := 1024) (loadExts := false)
  -- group every constant under its owner, collecting what the group uses
  let mut uses : Std.HashMap Name NameSet := {}
  let mut kind : Std.HashMap Name String := {}
  for (n, ci) in env.constants.map₁.toList do
    let some o := owner env n | continue
    if o == n then kind := kind.insert n (kindOf ci)
    let mut s := uses.getD o {}
    for d in ci.getUsedConstantsAsSet do
      if let some od := owner env d then
        if od != o then s := s.insert od
    uses := uses.insert o s
  let mut out := #[]
  for (n, s) in uses.toList do
    let some k := kind.get? n | continue
    let some m := inLib env n | continue
    let deps := ((s.toList.filter (kind.contains ·)).map (·.toString)).toArray.qsort (· < ·)
      |>.toList.map jstr
    out := out.push <| Prod.mk n.toString s!"\{\"name\":{jstr n.toString},\"module\":{jstr m.toString},\"kind\":{jstr k},\"uses\":[{",".intercalate deps}]}"
  -- sorted by name, so two runs on the same library give the same file
  let lines := (out.qsort (fun a b => a.1 < b.1)).toList.map (·.2)
  IO.println ("[\n" ++ ",\n".intercalate lines ++ "\n]")
