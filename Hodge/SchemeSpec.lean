/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

/-!
# Scheme-shaped fourfold specification

Target interface if Mathlib schemes are used as the host type.
This file does **not** import Mathlib algebraic geometry: those module
paths and names (`IsProjective`, `SmoothDimension`, `Scheme.Spec` of
`ℂ`) are not assumed to exist as written.

No `ConcreteClayFourfold`. No miss axiom. No theorem that Hodge is false.
-/

set_option autoImplicit false

namespace Hodge
namespace SchemeSpec

/-- Placeholder scheme names (formerly global axioms), as fields. -/
structure SchemeData where
  Scheme : Type
  IsProjectiveOverC : Scheme → Prop
  IsSmooth : Scheme → Prop
  IsDimension : Scheme → Nat → Prop

structure RealProjectiveFourfold (S : SchemeData) where
  X : S.Scheme
  is_projective : S.IsProjectiveOverC X
  is_smooth : S.IsSmooth X
  is_fourfold : S.IsDimension X 4

/-- Cohomology and Chow names (formerly global axioms), as fields. -/
structure CohomologyData (S : SchemeData) where
  SingularCohomologyQ : RealProjectiveFourfold S → Nat → Type
  SingularCohomologyC : RealProjectiveFourfold S → Nat → Type
  HodgeSubspace_2_2 : RealProjectiveFourfold S → Type
  PrimitiveCohomologyQ_4 : RealProjectiveFourfold S → Type
  ChowGroupSurfacesQ : RealProjectiveFourfold S → Type
  cycle_class_map : RealProjectiveFourfold S → Type
  isPrimitiveHodge22 : (F : RealProjectiveFourfold S) → SingularCohomologyQ F 4 → Prop

variable (S : SchemeData) (C : CohomologyData S)

/-- A cycle-class map must actually be supplied; the legacy `cycle_class_map`
Type field does not specify a function and is not used by this target. -/
def ClayFourfoldDisproofOnSchemes
    (cl : (F : RealProjectiveFourfold S) → C.ChowGroupSurfacesQ F → C.SingularCohomologyQ F 4) :
    Prop :=
  ∃ (F : RealProjectiveFourfold S) (γ : C.SingularCohomologyQ F 4),
    C.isPrimitiveHodge22 F γ ∧ ∀ z : C.ChowGroupSurfacesQ F, cl F z ≠ γ

theorem no_disproof_of_surjective
    (cl : (F : RealProjectiveFourfold S) → C.ChowGroupSurfacesQ F → C.SingularCohomologyQ F 4)
    (h : ∀ F γ, ∃ z, cl F z = γ) : ¬ ClayFourfoldDisproofOnSchemes S C cl := by
  rintro ⟨F, γ, _, hmiss⟩
  obtain ⟨z, hz⟩ := h F γ
  exact hmiss z hz

-- Legacy metadata tautology: not a proof of a disproof or of uninhabitedness.
theorem ClayFourfoldDisproofOnSchemes_unfilled : True := trivial

-- Legacy metadata tautology: not a proof of a disproof or of uninhabitedness.
theorem no_miss_axiom : True := trivial

end SchemeSpec
end Hodge
