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

-- Legacy metadata tautology: not a proof of a disproof or of uninhabitedness.
theorem no_constructor : True := trivial

end FourfoldMiss
end Hodge
