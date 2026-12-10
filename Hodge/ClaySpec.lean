/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Hodge.GeometricHost

/-!
# Clay-level disproof specification

The geometric Σ-tuple

    ⟨ X_smooth, γ_Hdg, λ z h. false_of_geometric_miss h ⟩

This file names that tuple. It supplies no geometric inhabitant. The structure itself is
inhabited by labelled rational data that has nothing to do with the variety the label names
(`Hodge.InterfaceObstructions.clayDisproofTerm_interface_inhabited`), so an inhabitant is not a
counterexample to the Hodge conjecture.
-/

namespace Hodge
namespace Geometric

/-- Specification-only packaging of a Clay-level counterexample term.
The `presentation` of `X` is still a string in this interface;
Mathlib 4.22 does not supply schemes or a Jacobian criterion.
Nothing ties `C` to the cohomology, the Chow group or the cycle-class map of `X`, so this structure
is inhabited by arbitrary labelled data
(`Hodge.InterfaceObstructions.clayDisproofTerm_interface_inhabited`). That inhabitant is not a
counterexample; no inhabitant whose `C` is the geometric cycle-class map of a variety is given. -/
structure ClayDisproofTerm where
  X        : SmoothComplexProj
  k        : ℕ
  C        : CycleClassData X k
  γ_Hdg    : C.H2k
  γ_isHodge : γ_Hdg ∈ C.hdg
  false_of_geometric_miss :
    ∀ z : C.CH, C.cl z = γ_Hdg → False

def ClayDisproofTerm.toPred (T : ClayDisproofTerm) :
    isGeometricDisproof T.C T.γ_Hdg :=
  ⟨T.γ_isHodge, T.false_of_geometric_miss⟩

-- Open status (prose, not a theorem): no term whose `CycleClassData` is the geometric cycle-class map
-- of a smooth complex projective variety is supplied.

end Geometric
end Hodge
