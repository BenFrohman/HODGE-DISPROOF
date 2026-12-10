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

end GeometricDictionary
end Hodge
