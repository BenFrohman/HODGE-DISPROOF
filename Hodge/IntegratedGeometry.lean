/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Hodge.HardLefschetz

/-!
# Integrated geometric pack (specification)

Bundles the structures a Clay-level term would have to supply:
manifold, Hodge filtration, polarization, Chow + `cl`.

This file does **not** inhabit the pack. It does not block `zeroCycle`
by Hard Lefschetz: `L` acts on cohomology, `cl` acts on Chow. An
isomorphism `L^{n-m}` does not force `cl` to be nonzero.
-/

set_option autoImplicit false

namespace Hodge
namespace Integrated

open Analytic

/-- Carrier + dimension. Not a scheme. -/
structure SmoothComplexManifold where
  n : Nat
  carrier : Type

structure HodgeTheory (M : SmoothComplexManifold) where
  H : Nat → Type
  F_ok : Prop
  conj_ok : Prop
  graded_ok : Prop

structure PolarizedKaehler (M : SmoothComplexManifold) (HT : HodgeTheory M) where
  hard_lefschetz : Prop
  primitive_ok : Prop

structure ChowSystem (M : SmoothComplexManifold) (HT : HodgeTheory M) where
  easy_arrow : Prop   -- existing interface condition, not a proof of geometry
  CH : Nat → Type
  cl : (k : Nat) → CH k → HT.H (2 * k)

/-- Parameterized target, requiring all conditions rather than an `∧ True` placeholder.
The carrier-only structures still need an independently constructed geometric realization. -/
def ClayHodgeConjectureDisproof
    (isProjective : SmoothComplexManifold → Prop)
    (isRationalHodge22 : (M : SmoothComplexManifold) → (HT : HodgeTheory M) → HT.H 4 → Prop) : Prop :=
  ∃ (M : SmoothComplexManifold) (HT : HodgeTheory M)
    (_PK : PolarizedKaehler M HT) (CS : ChowSystem M HT) (γ : HT.H 4),
      M.n = 4 ∧ isProjective M ∧ isRationalHodge22 M HT γ ∧ CS.easy_arrow ∧
        ∀ z : CS.CH 2, CS.cl 2 z ≠ γ

-- Open status (prose, not a theorem): no geometric witness of `ClayHodgeConjectureDisproof`
-- is supplied; the rational Hodge conjecture remains OPEN.

/-- Hard Lefschetz does not refute a zero cycle-class map: there is a package with an invertible
`L : H^m → H^{m+2}` (two-sided inverse in every degree) whose cycle-class map is identically the
zero class and misses a class `γ ≠ 0` of `H^4`. `L` acts on cohomology and `cl` on Chow groups, so
invertibility of `L` does not force `cl` to be nonzero. A statement about the interface. -/
theorem L_iso_does_not_block_cl_zero :
    ∃ (M : SmoothComplexManifold) (HT : HodgeTheory M) (CS : ChowSystem M HT)
      (L : ∀ m, HT.H m → HT.H (m + 2)) (Linv : ∀ m, HT.H (m + 2) → HT.H m)
      (zero : ∀ m, HT.H m) (γ : HT.H 4),
      (∀ m x, Linv m (L m x) = x) ∧ (∀ m y, L m (Linv m y) = y) ∧
      (∀ k z, CS.cl k z = zero (2 * k)) ∧ γ ≠ zero 4 ∧ ∀ z : CS.CH 2, CS.cl 2 z ≠ γ := by
  refine ⟨⟨4, Unit⟩, ⟨fun _ => Bool, True, True, True⟩, ⟨True, fun _ => Unit, fun _ _ => false⟩,
    fun _ b => b, fun _ b => b, fun _ => false, true,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, Bool.noConfusion, fun _ h => Bool.noConfusion h⟩

end Integrated
end Hodge
