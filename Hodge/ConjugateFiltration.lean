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

/-- The linear-algebra core of the easy arrow: in weight `2k`, `F^k ∩ conj(F^k) = H^{k,k}`.
A class of `H^{2k}(X, ℂ) = ⊕_{p+q=2k} H^{p,q}` is given by its components `c p ∈ H^{p,2k-p}`
(in a common carrier `W`). If the class lies in the Hodge filtration step `F^k` (NAMED HYPOTHESIS
`cl_in_F`: `c p = 0` for `p < k`) and is fixed by complex conjugation, which exchanges `H^{p,q}` and
`H^{q,p}` (NAMED HYPOTHESIS `cl_conj_invariant`: `c (2k - p) = conj (c p)`), then every component
other than `(k,k)` vanishes. For the cycle class of an algebraic cycle on a smooth projective variety
both hypotheses are classical theorems of Hodge theory that Mathlib does not contain; this theorem is
the derivation from them, proved for every carrier and every conjugation with `conj 0 = 0`. -/
theorem cl_image_in_hodge_filtration {W : Type} [Zero W] (conj : W → W) (conj_zero : conj 0 = 0)
    (k : Nat) (c : Nat → W)
    (cl_in_F : ∀ p, p < k → c p = 0)
    (cl_conj_invariant : ∀ p, p ≤ 2 * k → c (2 * k - p) = conj (c p)) :
    ∀ p, p ≤ 2 * k → p ≠ k → c p = 0 := by
  intro p hp hne
  by_cases hlt : p < k
  · exact cl_in_F p hlt
  · have hq : 2 * k - p < k := by omega
    have h := cl_conj_invariant (2 * k - p) (by omega)
    rw [cl_in_F (2 * k - p) hq, conj_zero] at h
    have hpp : 2 * k - (2 * k - p) = p := by omega
    rw [hpp] at h
    exact h

/-- The conjecture is the converse of the easy arrow, stated on one host of a blueprint. It is not
proved here for any blueprint. `easy_arrow_is_not_the_conjecture` below shows that it fails on some
blueprint, so a miss does exist at the interface level; that blueprint is not a variety, and this is
not a counterexample to the Hodge conjecture. -/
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
