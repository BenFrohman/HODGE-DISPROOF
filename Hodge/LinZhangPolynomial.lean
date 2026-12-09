/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Hodge.LinZhang
import Hodge.ClayBlueprint

/-!
# Variable count for the split polynomial

`f_b` lives in `2m+2` variables. Named, not an `MVPolynomial` object
(this lake project does not import that module).
-/

namespace Hodge
namespace LinZhangPoly

def nVars (m : Nat) : Nat := 2 * m + 2

theorem nVars_fourfold : nVars 2 = 6 := rfl

/-- Ambient projective space is `P^{2m+1}`. -/
def ambientDim (m : Nat) : Nat := 2 * m + 1

theorem ambient_fourfold : ambientDim 2 = 5 := rfl

open ClayBlueprint in
/-- Conditional on the NAMED HYPOTHESIS `corollary_1_2` (Lin-Zhang, arXiv:2609.03784v1, Cor. 1.2:
every rational Hodge class on a very general split hypersurface `X_b` is algebraic; cited, not
proved in Lean), no member of the family, placed in a blueprint by `ι`, carries a miss: there is no
smooth `ι x`, degree `k` and Hodge class `γ` missed by the cycle-class map. -/
theorem miss_blocked_if_corollary (B : BlueprintData) (Z : LinZhang.LinZhangData)
    (p : LinZhang.SplitParams) (ι : Z.SplitHypersurface p → B.ComplexProjectiveVariety)
    (corollary_1_2 : ∀ x (hX : B.IsSmooth (ι x)) (k : Nat), ClayHodge B (ι x) hX k) :
    ¬ ∃ (x : Z.SplitHypersurface p) (_ : B.IsSmooth (ι x)) (k : Nat)
        (γ : B.RationalCohomology (ι x) k),
        B.IsHodgeClass γ ∧ ∀ z, B.geometric_cl (ι x) k z ≠ γ := by
  rintro ⟨x, hX, k, γ, hγ, hmiss⟩
  obtain ⟨z, hz⟩ := corollary_1_2 x hX k γ hγ
  exact hmiss z hz

end LinZhangPoly
end Hodge
