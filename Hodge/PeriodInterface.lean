/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Hodge.ClayBlueprint

/-!
# Period / Abel-Jacobi interface

Names only. No period matrix is computed. No miss lemma is proved.
Abel-Jacobi is not the Hodge cycle-class map.
Noether-Lefschetz is not a disproof of Hodge.
-/

namespace Hodge
namespace Periods

open ClayBlueprint

/-- Period names (formerly global axioms), as fields over the blueprint interface. -/
structure PeriodData (B : BlueprintData) where
  /-- Betti period matrix of a class against a homology basis. -/
  PeriodMatrix : B.ComplexProjectiveVariety → Nat → Type
  periods : (X : B.ComplexProjectiveVariety) → (k : Nat) →
    B.RationalCohomology X k → PeriodMatrix X k
  /-- Griffiths Abel-Jacobi on homologically trivial cycles. Wrong map for Hodge. -/
  IntermediateJacobian : B.ComplexProjectiveVariety → Nat → Type
  AbelJacobi : B.ComplexProjectiveVariety → Nat → Type

/-- Documentation: NL shrinks extra Hodge classes on a very general host. -/
theorem NoetherLefschetzShrinksHodge : True := trivial

/-- No period computation in this file inhabits ClayDisproofStatement. -/
theorem no_period_miss : True := trivial

end Periods
end Hodge
