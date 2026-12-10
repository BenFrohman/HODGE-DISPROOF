/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Hodge.AnalyticInterface
import Hodge.ClayBlueprint

/-!
# Hard Lefschetz and primitive decomposition

On a compact Kaehler manifold of dimension `n`, wedging with the Kaehler
class `ω ∈ H^{1,1}` gives `L : H^m → H^{m+2}`. Hard Lefschetz says
`L^{n-m} : H^m ≃ H^{2n-m}` for `m ≤ n`. Primitive cohomology is
`ker(L^{n-m+1})`. The Lefschetz decomposition is
`H^m ≃ ⊕_r L^r P^{m-2r}`.

These are theorems of Kaehler geometry. They are why Hodge holds in
dimension `≤ 3` (with Lefschetz (1,1)). They do not inhabit a miss lemma
in dimension 4.
-/

namespace Hodge
namespace HardLefschetz

open Analytic

/-- Hard Lefschetz names (formerly global axioms), as fields over the analytic interface.
Prop-valued fields are named statements, not proved theorems. -/
structure LefschetzData (A : AnalyticData) where
  KahlerForm : (X : A.ComplexManifold) → A.ComplexCohomology X 2
  lefschetz_operator : (X : A.ComplexManifold) → (m : Nat) →
    A.ComplexCohomology X m → A.ComplexCohomology X (m + 2)
  lefschetz_iterated : (X : A.ComplexManifold) → (m r : Nat) →
    A.ComplexCohomology X m → A.ComplexCohomology X (m + 2 * r)
  /-- `L^{n-m} : H^m ≃ H^{2n-m}` when `m ≤ n`. -/
  hard_lefschetz_isomorphism : (X : A.ComplexManifold) → (n m : Nat) → A.dim X = n → m ≤ n → Prop
  /-- `L(F^p H^m) ⊆ F^{p+1} H^{m+2}`. -/
  lefschetz_filtration_compatibility : A.ComplexManifold → Nat → Nat → Prop
  /-- `P^m = ker(L^{n-m+1})`. -/
  PrimitiveCohomology : A.ComplexManifold → Nat → Type
  PrimitiveComponent : A.ComplexManifold → Nat → Nat → Type
  /-- `H^m ≃ ⊕_r L^r P^{m-2r}`. -/
  lefschetz_primitive_decomposition : A.ComplexManifold → Nat → Prop

open ClayBlueprint in
/-- Hodge in dimension `≤ 3`, conditional on three NAMED HYPOTHESES (not proved in Lean):
* `degree_zero`: Hodge classes in `H^0` are algebraic;
* `lefschetz_one_one`: Lefschetz (1,1), Hodge classes in `H^2` are algebraic;
* `hard_lefschetz_high`: Hodge classes in `H^{2k}` with `k ≥ n - 1` are algebraic (`k = n - 1` by
  hard Lefschetz and Lefschetz (1,1), `k = n` by point classes, `k > n` because `H^{2k} = 0`).
These are classical theorems of complex geometry; Mathlib does not contain them, and they are not
proved here. The Lean content is that for `n ≤ 3` every degree `k` is covered: `k ≤ 1` or
`n ≤ k + 1`. `Hodge.LowDimensionCores` proves the parts of the three hypotheses that Mathlib can state
(locally constant functions and connected components; the exponential sequence on germs; hard
Lefschetz for an `sl₂`-triple); the paper lists what is still missing. -/
theorem low_dimension_is_not_a_counterexample_host (B : BlueprintData)
    (dim : B.ComplexProjectiveVariety → Nat)
    (degree_zero : ∀ X (hX : B.IsSmooth X), ClayHodge B X hX 0)
    (lefschetz_one_one : ∀ X (hX : B.IsSmooth X), ClayHodge B X hX 1)
    (hard_lefschetz_high : ∀ X (hX : B.IsSmooth X) (k : Nat), dim X ≤ k + 1 → ClayHodge B X hX k) :
    ∀ X (hX : B.IsSmooth X), dim X ≤ 3 → ∀ k, ClayHodge B X hX k := by
  intro X hX hdim k
  match k with
  | 0 => exact degree_zero X hX
  | 1 => exact lefschetz_one_one X hX
  | k + 2 => exact hard_lefschetz_high X hX (k + 2) (by omega)

end HardLefschetz
end Hodge
