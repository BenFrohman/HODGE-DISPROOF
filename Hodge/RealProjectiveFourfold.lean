/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

/-!
# Scheme-shaped fourfold spec

Intended domain of a Clay term: a projective scheme over `ℂ`, smooth of
dimension 4, with Betti `H^4(-,ℚ)`, primitive `(2,2)` classes, Chow `CH²`,
and geometric `cl`.

Mathlib 4.22 has schemes. It does not construct singular cohomology of a
complex projective fourfold or `cl_X`.

This file names the spec. It does **not** declare `ConcreteClayFourfold`,
`γ_clay`, or `false_of_geometric_miss_on_host`. It does **not** prove
`rational_hodge_conjecture_is_false`.
-/

set_option autoImplicit false

namespace Hodge
namespace RealFourfoldSpec

/-- Placeholder scheme names (formerly global axioms), as fields. Not Mathlib schemes. -/
structure SchemeData where
  Scheme : Type
  IsProjective : Scheme → Prop
  IsSmooth : Scheme → Prop
  dimension4 : Scheme → Prop
  overComplex : Scheme → Prop

structure RealProjectiveFourfold (S : SchemeData) where
  X : S.Scheme
  projective : S.IsProjective X
  smooth : S.IsSmooth X
  fourfold : S.dimension4 X
  complex : S.overComplex X

/-- Cohomology and Chow names on such fourfolds (formerly global axioms), as fields. -/
structure CohomologyData (S : SchemeData) where
  SingularCohomologyQ : RealProjectiveFourfold S → Nat → Type
  Hodge22 : RealProjectiveFourfold S → Type
  Primitive4 : RealProjectiveFourfold S → Type
  ChowSurfacesQ : RealProjectiveFourfold S → Type
  cycle_class : (F : RealProjectiveFourfold S) → ChowSurfacesQ F → SingularCohomologyQ F 4

variable (S : SchemeData) (C : CohomologyData S)

def ClayFourfoldMiss (F : RealProjectiveFourfold S) (γ : C.SingularCohomologyQ F 4) : Prop :=
  ∀ z : C.ChowSurfacesQ F, C.cycle_class F z = γ → False

/-- Parameterized specification: the caller must identify rational (2,2) classes.
No geometric witness or interpretation of the interface fields is supplied. -/
def RationalHodgeConjectureIsFalse
    (isHodge22 : (F : RealProjectiveFourfold S) → C.SingularCohomologyQ F 4 → Prop) : Prop :=
  ∃ (F : RealProjectiveFourfold S) (γ : C.SingularCohomologyQ F 4),
    isHodge22 F γ ∧ ClayFourfoldMiss S C F γ

theorem no_disproof_without_hodge_classes
    (isHodge22 : (F : RealProjectiveFourfold S) → C.SingularCohomologyQ F 4 → Prop)
    (h : ∀ F γ, ¬ isHodge22 F γ) : ¬ RationalHodgeConjectureIsFalse S C isHodge22 := by
  rintro ⟨F, γ, hγ, _⟩
  exact h F γ hγ

-- Open status (prose, not a theorem): `RationalHodgeConjectureIsFalse` is not proved here
-- for any geometric interpretation; the rational Hodge conjecture remains OPEN.

end RealFourfoldSpec
end Hodge
