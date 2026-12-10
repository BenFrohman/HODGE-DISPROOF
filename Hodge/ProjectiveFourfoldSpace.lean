/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Std.Internal.Rat

/-!
# Linear fourfold filter (insufficient)

`Nontrivial V` and two distinct Hodge classes do **not** kill `zeroCycle`.
`Rat` is nontrivial. `0` and `1` can both lie in `ker 0`.

No `X_clay_fourfold : ∀ Z V N, ProjectiveFourfoldSpace`.
No `false_of_primitive_geometric_miss` axiom.
No `global_case_closed`.
-/

set_option autoImplicit false

namespace Hodge
namespace FourfoldFilter

open Std.Internal (Rat)

structure ProjectiveFourfoldSpace (Z V N : Type) where
  cl : Z → V
  isHodge : V → Prop
  two_classes : Prop   -- intended: ∃ v1 v2, v1 ≠ v2 in Hodge classes
  nontrivial_V : Prop

/-- Primitivity is a supplied predicate; no geometric Lefschetz interpretation is assumed. -/
def IsPrimitiveHodgeClass {Z V N : Type}
    (D : ProjectiveFourfoldSpace Z V N) (isPrimitive : V → Prop) (γ : V) : Prop :=
  D.isHodge γ ∧ isPrimitive γ

/-- Abstract nonsurjectivity target only: these carriers do not construct a variety. -/
def ClayFourfoldDisproofStatement : Prop :=
  ∃ (Z V N : Type) (D : ProjectiveFourfoldSpace Z V N) (γ : V),
    D.isHodge γ ∧ ∀ z : Z, D.cl z ≠ γ

-- Open status (prose, not a theorem): there is no `global_case_closed`; the fourfold case is OPEN.

/-- The filter "V nontrivial with two distinct Hodge classes" does not exclude a miss: over the
rationals (`Std.Internal.Rat`) with `cl = 0` and Hodge classes `ker obs` for `obs = 0` (all of `V`), the classes `0`
and `1` are distinct Hodge classes, `cl` is identically `0`, and the Hodge class `1` is missed. -/
theorem nontrivial_does_not_kill_Rat :
    ∃ D : ProjectiveFourfoldSpace Rat Rat Rat,
      (∃ v₁ v₂ : Rat, v₁ ≠ v₂ ∧ D.isHodge v₁ ∧ D.isHodge v₂) ∧ (∀ z, D.cl z = 0) ∧
        ∃ γ : Rat, D.isHodge γ ∧ ∀ z, D.cl z ≠ γ := by
  -- Hodge classes are the kernel of the zero obstruction `obs = fun _ => 0`, i.e. all of `V`.
  refine ⟨{ cl := fun _ => 0, isHodge := fun v => (fun _ : Rat => (0 : Rat)) v = 0,
             two_classes := ∃ v₁ v₂ : Rat, v₁ ≠ v₂, nontrivial_V := (0 : Rat) ≠ 1 },
    ⟨0, 1, by decide, rfl, rfl⟩, fun _ => rfl, 1, rfl, fun _ h => ?_⟩
  have h01 : (0 : Rat) ≠ 1 := by decide
  exact h01 h

end FourfoldFilter
end Hodge
