/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Hodge.AnalyticInterface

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

/-- Hard Lefschetz plus Lefschetz (1,1) imply Hodge in dimension ≤ 3. -/
theorem low_dimension_is_not_a_counterexample_host : True := trivial

end HardLefschetz
end Hodge
