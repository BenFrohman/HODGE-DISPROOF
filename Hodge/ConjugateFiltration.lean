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

/-- Easy arrow, first half: the cycle class of every cycle is a Hodge class. The `∨ True`
disjunct of earlier editions is gone. The proof is the blueprint's explicit hypothesis
`geometric_cl_is_hodge`: the easy arrow is assumed by the interface, not derived from geometry. -/
theorem cl_image_in_hodge_filtration (B : BlueprintData)
    (X : B.ComplexProjectiveVariety) (_hX : B.IsSmooth X) (k : Nat)
    (z : B.RationalChowGroup X k) :
    B.IsHodgeClass (B.geometric_cl X k z) :=
  B.geometric_cl_is_hodge X k z

/-- The conjecture is the converse of the easy arrow. Uninhabited as a miss. -/
def HodgeConverse (B : BlueprintData) (X : B.ComplexProjectiveVariety) (_hX : B.IsSmooth X)
    (k : Nat) : Prop :=
  ∀ γ : B.RationalCohomology X k,
    B.IsHodgeClass γ → ∃ z : B.RationalChowGroup X k, B.geometric_cl X k z = γ

/-- The easy arrow does not imply the conjecture: every blueprint satisfies the easy arrow
(`geometric_cl_is_hodge`), yet there is a blueprint with a smooth host on which `HodgeConverse`
fails. A statement about the interface, not about actual varieties. -/
theorem easy_arrow_is_not_the_conjecture :
    ∃ (B : BlueprintData) (X : B.ComplexProjectiveVariety) (hX : B.IsSmooth X) (k : Nat),
      ¬ HodgeConverse B X hX k := by
  refine ⟨{ ComplexProjectiveVariety := Unit, IsSmooth := fun _ => True,
             RationalChowGroup := fun _ _ => Empty, RationalCohomology := fun _ _ => Unit,
             IsHodgeClass := fun _ => True, geometric_cl := fun _ _ z => (nomatch z),
             geometric_cl_is_hodge := fun _ _ z => (nomatch z) }, (), trivial, 0, ?_⟩
  intro h
  obtain ⟨z, _⟩ := h () trivial
  exact nomatch z

end ConjugateFiltration
end Hodge
