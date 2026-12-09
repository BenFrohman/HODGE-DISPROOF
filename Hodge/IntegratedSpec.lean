/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Hodge.ClayBlueprint

/-!
# Integrated geometric specification

Structure-shaped names for a manifold, Hodge filtration, Lefschetz data,
and Chow system. No geometric witness for `ClayHodgeConjectureDisproof` is supplied.

This is not a Mathlib construction. The imports
`Mathlib.Geometry.Manifold.Complex`, `ModelWithCorners.extI`,
`HasExtChartedSpace`, and `IsLinearEquivalence` from the draft do not
exist as written. Dummy vector spaces can still carry dummy Lefschetz
isomorphisms, so Hard Lefschetz is not a gadget firewall.

`cl_in_F` / `cl_in_Fbar` is the easy arrow. Hodge is the converse.
A Clay host must be *projective*, not merely compact Kähler (Voisin).
`γ` must come from `H^{2k}(X, Q)`, not only `H^{2k}(X, C)`.
-/

set_option autoImplicit false

namespace Hodge
namespace IntegratedSpec

open ClayBlueprint

structure SmoothComplexManifold where
  n : Nat
  carrier : Type

structure HodgeTheory (M : SmoothComplexManifold) where
  H : Nat → Type
  F : Nat → Nat → Type
  conj : ∀ m, H m → H m

structure PolarizedKaehler (M : SmoothComplexManifold) (HT : HodgeTheory M) where
  L : ∀ m, HT.H m → HT.H (m + 2)
  hard_lefschetz : Prop

structure TranscendentalChowSystem (M : SmoothComplexManifold) (HT : HodgeTheory M) where
  CH : Nat → Type
  cl : ∀ k, CH k → HT.H (2 * k)
  cl_in_F : Prop
  cl_in_Fbar : Prop

/-- A parameterized miss specification. Projectivity and rational Hodge membership
are explicit inputs, not facts established by the carrier-only structures above. -/
def ClayHodgeConjectureDisproof
    (isProjective : SmoothComplexManifold → Prop)
    (isRationalHodge22 : (M : SmoothComplexManifold) → (HT : HodgeTheory M) → HT.H 4 → Prop) : Prop :=
  ∃ (M : SmoothComplexManifold) (HT : HodgeTheory M)
    (_PKS : PolarizedKaehler M HT) (TCS : TranscendentalChowSystem M HT)
    (γ : HT.H 4),
      M.n = 4 ∧ isProjective M ∧ isRationalHodge22 M HT γ ∧
        ∀ z : TCS.CH 2, TCS.cl 2 z ≠ γ

/-- A nonprojective package cannot witness this target. -/
theorem no_disproof_without_projectivity
    (isProjective : SmoothComplexManifold → Prop)
    (isRationalHodge22 : (M : SmoothComplexManifold) → (HT : HodgeTheory M) → HT.H 4 → Prop)
    (h : ∀ M, ¬ isProjective M) :
    ¬ ClayHodgeConjectureDisproof isProjective isRationalHodge22 := by
  rintro ⟨M, _, _, _, _, _, hproj, _⟩
  exact h M hproj

-- Open status (prose, not a theorem): no geometric witness of `ClayHodgeConjectureDisproof`
-- is supplied; the rational Hodge conjecture remains OPEN.

end IntegratedSpec
end Hodge
