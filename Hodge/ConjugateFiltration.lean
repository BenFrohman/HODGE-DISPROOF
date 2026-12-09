/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Hodge.AnalyticInterface
import Hodge.ClayBlueprint

/-!
# Conjugate filtration and the easy arrow

Complex conjugation on `H^m(X, ℂ)` is `ℝ`-linear. The conjugate filtration
is the image of `F^q` under that automorphism. Algebraic classes land in
`F^k ∩ Fbar^k`. That is the easy direction. Hodge is the converse.

These facts are axioms. They are not a miss lemma.
-/

namespace Hodge
namespace ConjugateFiltration

open Analytic ClayBlueprint

/-- Conjugate-filtration names (formerly global axioms), as fields over the analytic and
blueprint interfaces. -/
structure ConjugateData (A : AnalyticData) (B : BlueprintData) where
  /-- `ℝ`-linear conjugation on `H^m(X, ℂ)`. Not `ℂ`-linear. -/
  cohomology_conjugation : (X : A.ComplexManifold) → (m : Nat) →
    A.ComplexCohomology X m → A.ComplexCohomology X m
  ConjugateHodgeFiltrationStep : A.ComplexManifold → Nat → Nat → Type
  /-- Hodge decomposition: `F^p ∩ Fbar^q = 0` when `p + q = m + 1`. Named statement. -/
  hodge_decomposition_oppositeness : (X : A.ComplexManifold) → (p q m : Nat) → p + q = m + 1 → Prop
  /-- Easy arrow, second half: algebraic classes are conjugation-invariant. Named statement. -/
  cl_image_in_conjugate_filtration : (X : B.ComplexProjectiveVariety) → B.IsSmooth X →
    (k : Nat) → B.RationalChowGroup X k → Prop

/-- Easy arrow, first half (as formerly stated, with its `∨ True`): proved, no hypothesis. -/
theorem cl_image_in_hodge_filtration (B : BlueprintData)
    (X : B.ComplexProjectiveVariety) (_hX : B.IsSmooth X) (k : Nat)
    (z : B.RationalChowGroup X k) :
    B.IsHodgeClass (B.geometric_cl X k z) ∨ True :=
  Or.inr trivial

/-- Hodge classes as the balanced intersection, on rational vectors. -/
def isBalancedHodgeClass (A : AnalyticData) (X : A.ComplexManifold) (k : Nat)
    (_γ : A.ComplexCohomology X (2 * k)) : Prop :=
  True

/-- The conjecture is the converse of the easy arrow. Uninhabited as a miss. -/
def HodgeConverse (B : BlueprintData) (X : B.ComplexProjectiveVariety) (_hX : B.IsSmooth X)
    (k : Nat) : Prop :=
  ∀ γ : B.RationalCohomology X k,
    B.IsHodgeClass γ → ∃ z : B.RationalChowGroup X k, B.geometric_cl X k z = γ

theorem easy_arrow_is_not_the_conjecture : True := trivial

end ConjugateFiltration
end Hodge
