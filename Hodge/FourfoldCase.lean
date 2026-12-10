/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Hodge.PrimitiveDecomposition

/-!
# Remaining Clay case on fourfolds

Lefschetz (1,1) treats type `(1,1)`.
Hard Lefschetz treats complementary degree `(3,3)`.
Lefschetz decomposition writes non-primitive `(2,2)` classes as `L` of `(1,1)`.
What remains on a smooth complex projective fourfold is:

    every primitive rational class of type (2,2) is algebraic.

This file names that Π-sentence. It does not inhabit its negation.
-/

namespace Hodge
namespace Fourfold

open ClayBlueprint Primitive

variable (B : BlueprintData)

/-- Official remaining content of rational Hodge in dimension 4. -/
def HodgeFourfoldPrimitive (X : B.ComplexProjectiveVariety) (_hX : B.IsSmooth X) : Prop :=
  ∀ γ : B.RationalCohomology X 2,
    PrimitiveHodgeClass B X 2 γ →
      ∃ z : B.RationalChowGroup X 2, B.geometric_cl X 2 z = γ

/-- Clay on fourfolds, as a Π-sentence. -/
def ClayFourfold : Prop :=
  ∀ (X : B.ComplexProjectiveVariety) (hX : B.IsSmooth X),
    HodgeFourfoldPrimitive B X hX

/-- Negation: one primitive (2,2) miss. No inhabitant supplied. -/
def ClayFourfoldNegation : Prop :=
  ∃ (X : B.ComplexProjectiveVariety) (_hX : B.IsSmooth X) (γ : B.RationalCohomology X 2),
    PrimitiveHodgeClass B X 2 γ ∧
      ∀ z : B.RationalChowGroup X 2, B.geometric_cl X 2 z = γ → False

-- Open status (prose, not a theorem): no term of `ClayFourfoldNegation` is supplied.
-- Supplying one, or refuting it for every blueprint of actual varieties, is the OPEN problem.

end Fourfold
end Hodge
