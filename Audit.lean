/-
  Audit: print the axioms used by every theorem declared in the Simd0772Lean modules.
  CI compares the number of audit lines with the number of theorem declarations.
-/
import Lean
import Simd0772Lean

open Lean

def isOurs (m : Name) : Bool :=
  m == `Simd0772Lean || (`Simd0772Lean).isPrefixOf m

run_cmd Lean.Elab.Command.liftTermElabM do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if ci matches .thmInfo _ then
      if let some idx := env.getModuleIdxFor? n then
        let modName := env.header.moduleNames[idx.toNat]!
        if isOurs modName && !n.isInternal then
          names := names.push n
  let sorted := names.qsort (fun a b => a.toString < b.toString)
  for n in sorted do
    let axs ← collectAxioms n
    let axs := axs.qsort (fun a b => a.toString < b.toString)
    if axs.isEmpty then
      IO.println s!"{n} does not depend on any axioms"
    else
      IO.println s!"{n} depends on axioms: {axs.toList}"
