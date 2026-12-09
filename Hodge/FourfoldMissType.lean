/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Std.Internal.Rat

/-!
# Fourfold miss type

`rational_hodge_conjecture_is_false` is the claim that some fourfold
carries a Hodge class that is not a rational combination of surface
classes. The type is written. The constructor is not.

No geometric witness is supplied. This is not a proof that the abstract type is uninhabited.
-/

set_option autoImplicit false

namespace Hodge
namespace FourfoldMiss

open Std.Internal (Rat)

/-- Fourfold miss-type names (formerly global axioms), as fields. -/
structure FourfoldData where
  SmoothProjFourfold : Type
  HodgeClass : SmoothProjFourfold → Type
  Surface : SmoothProjFourfold → Type
  cycleClass : (X : SmoothProjFourfold) → Surface X → HodgeClass X
  HodgeClassAdd : (X : SmoothProjFourfold) → HodgeClass X → HodgeClass X → HodgeClass X
  HodgeClassSmul : (X : SmoothProjFourfold) → Rat → HodgeClass X → HodgeClass X

variable (D : FourfoldData)

/-- Finite rational combinations, with an explicitly supplied zero class.
The existing operations remain abstract; no geometric realization is asserted. -/
def surfaceCombination (zeroClass : (X : D.SmoothProjFourfold) → D.HodgeClass X)
    (X : D.SmoothProjFourfold) : List (Rat × D.Surface X) → D.HodgeClass X
  | [] => zeroClass X
  | (a, z) :: zs => D.HodgeClassAdd X (D.HodgeClassSmul X a (D.cycleClass X z))
      (surfaceCombination zeroClass X zs)

def rational_hodge_conjecture_is_false
    (zeroClass : (X : D.SmoothProjFourfold) → D.HodgeClass X) : Prop :=
  ∃ (X : D.SmoothProjFourfold) (γ : D.HodgeClass X),
    ∀ zs : List (Rat × D.Surface X), surfaceCombination D zeroClass X zs ≠ γ

/-- The interface alone constructs no miss: there is a filling of `FourfoldData` (one fourfold,
one surface) and a zero class for which `rational_hodge_conjecture_is_false` is false, because every
class is the empty rational combination. So no term of that type can be built from the interface
fields alone. A statement about the interface, not about actual fourfolds. -/
theorem no_constructor :
    ∃ (D : FourfoldData) (zeroClass : (X : D.SmoothProjFourfold) → D.HodgeClass X),
      ¬ rational_hodge_conjecture_is_false D zeroClass := by
  refine ⟨{ SmoothProjFourfold := Unit, HodgeClass := fun _ => Unit, Surface := fun _ => Unit,
             cycleClass := fun _ _ => (), HodgeClassAdd := fun _ _ _ => (),
             HodgeClassSmul := fun _ _ _ => () }, fun _ => (), ?_⟩
  rintro ⟨X, γ, h⟩
  cases γ
  exact h [] rfl

end FourfoldMiss
end Hodge
