/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Hodge.GeometricHost

/-!
# Field-1 label for the Fermat quintic fourfold

    X_5 = V(x0^5 + x1^5 + x2^5 + x3^5 + x4^5 + x5^5) ⊂ P^5

This is a `SmoothComplexProj` filing card. It is not a scheme,
not `cl_{X_5}`, and not a miss term.

Do not use the name `T_F` for this host: that name is already
`CycleSection.construct` in BenFrohman/HODGE.

The non-homogeneous expression `∑ x_i^5 - 5 ∏ x_i` is not this host
and is not a projective hypersurface in `P^5`.

Algebra for `G` and the Jacobian lives in BenFrohman/HODGE,
`Hodge/FermatQuintic.lean`. AMV: Hodge holds on this named host.
-/

namespace Hodge
namespace Geometric

def X5 : SmoothComplexProj :=
  ⟨"X_5", 4,
    "G = x0^5 + x1^5 + x2^5 + x3^5 + x4^5 + x5^5 in P^5"⟩

theorem X5_dim : X5.dim = 4 := rfl

theorem X5_name : X5.name = "X_5" := rfl

/-- `X5` is only a label: the interface leaves its cycle-class data free. For `k = 2` there is
`CycleClassData X5 2` satisfying the Hodge statement (`cl = id` on `ℚ`, `Hdg = ℚ`) and there is
`CycleClassData X5 2` refuting it (`cl = 0`, `Hdg = ℚ`). Neither is the geometric cycle-class map of
the Fermat quintic fourfold, which is not supplied. -/
theorem X5_is_a_label :
    (∃ C : CycleClassData X5 2, C.HodgeConjecture) ∧
      ∃ C : CycleClassData X5 2, ¬ C.HodgeConjecture := by
  refine ⟨⟨{ CH := ℚ, H2k := ℚ, cl := LinearMap.id, hdg := ⊤,
              cl_isHodge := fun _ => Submodule.mem_top }, fun v _ => ⟨v, rfl⟩⟩,
          ⟨{ CH := ℚ, H2k := ℚ, cl := 0, hdg := ⊤,
              cl_isHodge := fun _ => Submodule.mem_top }, fun h => ?_⟩⟩
  obtain ⟨z, hz⟩ := h (Submodule.mem_top : (1 : ℚ) ∈ (⊤ : Submodule ℚ ℚ))
  simp at hz

/-- Illegal product host is not registered. -/
def illegalProductPresentation : String :=
  "sum x_i^5 - 5 prod x_i  (degrees 5 and 6; not projective in P^5)"

theorem X5_is_not_the_illegal_product :
    X5.presentation ≠ illegalProductPresentation := by decide +kernel

end Geometric
end Hodge
