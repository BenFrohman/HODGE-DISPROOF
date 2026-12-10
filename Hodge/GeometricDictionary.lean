/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

/-!
# Geometric dictionary for the Datum fields

Replace the mock modules by Clay-shaped names:

* `Z`  ← `CH^k(X)_Q`
* `V`  ← `H^{2k}(X, Q)`
* `N`  ← off-diagonal Hodge summands
* `cl` ← geometric cycle-class map

These are opaque placeholders. Mathlib 4.22 does not implement them.
No inhabitant of a geometric disproof is supplied.
-/

namespace Hodge
namespace GeometricDictionary

/-- Nonsingular complex projective variety. Not constructed. -/
opaque Variety : Type

/-- Rational Chow group of codimension `k`. Replaces mock `Z`. -/
opaque Chow (X : Variety) (k : Nat) : Type

/-- Rational Betti cohomology `H^{2k}(X, Q)`. Replaces mock `V`. -/
opaque Betti (X : Variety) (k : Nat) : Type

/-- Off-diagonal Hodge pieces. Replaces mock `N`. -/
opaque OffDiagonal (X : Variety) (k : Nat) : Type

/-- Geometric cycle-class map. Replaces mock `D.cl`. -/
opaque cl (X : Variety) (k : Nat) : Chow X k → Betti X k

/-- Projection off `H^{k,k}`. Replaces mock `D.obstruction`. -/
opaque obstruction (X : Variety) (k : Nat) : Betti X k → OffDiagonal X k

/-- Hodge classes `H^{2k}(X,Q) ∩ H^{k,k}(X)`. -/
opaque isHodgeClass (X : Variety) (k : Nat) : Betti X k → Prop

/-- Clay Hodge on one host: every Hodge class is algebraic. -/
def ClayHodge (X : Variety) (k : Nat) : Prop :=
  ∀ γ : Betti X k, isHodgeClass X k γ → ∃ z : Chow X k, cl X k z = γ

/-- Geometric Σ-sentence. No inhabitant is supplied here. The dictionary's types and maps are
`opaque`, and nothing in this file proves this statement or its negation. -/
def ClayDisproofStatement : Prop :=
  ∃ (X : Variety) (k : Nat) (γ : Betti X k),
    isHodgeClass X k γ ∧ ∀ z : Chow X k, cl X k z = γ → False

-- Status (prose, not a theorem): the dictionary above is the statement; nothing is proved here.

/-!
## Sharp Threshold Boundary: Graded Weil Interface vs. Algebraic Geometry

(Documentation only. This legacy file is not built by lake and is not covered by the kernel
certificate; its `opaque` names are placeholders. The theorems cited here live in the built module
`Hodge/WeilInterface.lean`.)

The graded interface `Hodge.Interface.GradedCycleData` has five field groups: the fundamental
class (`fundClass`, `cl_fund_ne_zero`); the hyperplane class and Lefschetz maps (`hyperplane`,
`L_H`, `L_CH`, `cl_comm_L`); Poincaré duality (`trace`, `poincare`, `poincare_nondeg`); hard
Lefschetz and its inverse in low degree (`hard_lefschetz`, `lefschetz_inv_le_one`, assumed); and
degree 0 / Lefschetz (1,1) (`hodge_deg0`, `lefschetz_1_1`, assumed).

* Eliminated regime: `dim ≤ 3`, or `k ≤ 1`, or `k ≥ dim - 1`
  (`Hodge.Interface.low_dim_disproof_isEmpty`, `Hodge.Interface.min_counterexample_bounds`). There a
  Hodge class is forced to be algebraic only within the interface, given its assumed fields.
* Minimal surviving threshold: `dim = 4`, `k = 2`
  (`Hodge.Interface.fourfold_codim2_inhabited_under_weil_axioms`, a non-geometric model, not a
  variety and not a Hodge counterexample).
* Geometric gap: the interface is only the linear-algebraic shadow. Real `CH^k(X)` (cycles modulo
  rational equivalence), singular `H^{2k}(X(ℂ), ℚ)` and the geometric cycle class map are omitted.
  Closing the gap needs a `GradedCycleData` instantiated from actual algebraic geometry, which is
  not provided. The rational Hodge conjecture remains open.
-/

end GeometricDictionary
end Hodge
