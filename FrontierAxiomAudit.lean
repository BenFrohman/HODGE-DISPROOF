/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Lean
import HodgeFrontier.LefschetzDecomposition
import HodgeFrontier.ProjectiveSpace

/-!
# FrontierAxiomAudit

Axiom report for `HodgeFrontier`. Run: `lake env lean FrontierAxiomAudit.lean`.
Prints `#print axioms`-equivalent output for every theorem in `HodgeFrontier.*` and fails if
any declaration depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`.
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods : Array Name := #[
    `HodgeFrontier.LefschetzDecomposition,
    `HodgeFrontier.ProjectiveSpace]
  let required : List Name := [
    ``HodgeFrontier.LefschetzDecomposition.mem_primitiveSpace_iff_ker_Lam,
    ``HodgeFrontier.LefschetzDecomposition.lefschetz_step_exists_unique,
    ``HodgeFrontier.LefschetzDecomposition.lefschetz_primitive_decomposition_neg,
    ``HodgeFrontier.LefschetzDecomposition.lefschetz_primitive_decomposition_pos,
    ``HodgeFrontier.LefschetzDecomposition.hodge_reduces_to_primitive_of_sl2,
    ``HodgeFrontier.ProjectiveSpace.CPn_hodge_all_degrees,
    ``HodgeFrontier.ProjectiveSpace.CPn_no_graded_disproof,
    ``HodgeFrontier.ProjectiveSpace.CPn_hHL,
    ``HodgeFrontier.ProjectiveSpace.CPn_hHLam,
    ``HodgeFrontier.ProjectiveSpace.CPn_hLLam,
    ``HodgeFrontier.ProjectiveSpace.CPn_deg0_injective]
  for n in required do
    unless env.contains n do throwError m!"Missing frontier theorem: {n}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut rows : Array String := #[]
  let mut bad : Array String := #[]
  let mut nDecl := 0
  for mod in mods do
    let some idx := env.getModuleIdx? mod | throwError m!"Module not loaded: {mod}"
    for n in (env.header.moduleData[idx.toNat]!).constNames do
      if n.isInternal then continue
      let some ci := env.find? n | continue
      nDecl := nDecl + 1
      let axs ← liftCoreM (Lean.collectAxioms n)
      for a in axs do
        unless allowed.contains a do bad := bad.push s!"{n} uses {a}"
      if ci matches .thmInfo _ then
        let ax := ", ".intercalate ((axs.toList.map toString).toArray.qsort (· < ·)).toList
        rows := rows.push s!"AXROW | `{n}` | `{mod}` | {if ax.isEmpty then "(none)" else ax} |"
  for r in rows.qsort (· < ·) do
    logInfo r
  logInfo s!"AXSUMMARY {rows.size} theorems, {nDecl} declarations in HodgeFrontier; nonstandard: {bad.size}"
  unless bad.isEmpty do
    throwError m!"FrontierAxiomAudit FAIL:\n{"\n".intercalate bad.toList}"
