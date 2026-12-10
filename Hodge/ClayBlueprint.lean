/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

/-!
# Axiomatic blueprint of the Clay sentence

Geometric placeholders. Not constructions. Not a disproof.

Do **not** add a global axiom
`false_of_geometric_miss : geometric_cl z = γ → False`.
That axiom would assert that *no* Hodge class is algebraic, on every host,
and would inhabit the Σ-sentence by fiat. It is unsound.
-/

namespace Hodge
namespace ClayBlueprint

/-- The Clay blueprint interface as one structure (formerly global axioms). The only
Prop-proof field is `geometric_cl_is_hodge`, an explicit hypothesis, not a proved theorem. -/
structure BlueprintData where
  ComplexProjectiveVariety : Type
  IsSmooth : ComplexProjectiveVariety → Prop
  /-- Z: rational Chow group `CH^k(X)_Q`. -/
  RationalChowGroup : ComplexProjectiveVariety → Nat → Type
  /-- V: rational singular cohomology `H^{2k}(X, Q)`. -/
  RationalCohomology : ComplexProjectiveVariety → Nat → Type
  IsHodgeClass : {X : ComplexProjectiveVariety} → {k : Nat} → RationalCohomology X k → Prop
  /-- Geometric cycle-class map. Opaque. Does not reduce to 0 or id. -/
  geometric_cl : (X : ComplexProjectiveVariety) → (k : Nat) →
    RationalChowGroup X k → RationalCohomology X k
  /-- Algebraic classes are Hodge (the easy direction). Explicit hypothesis. -/
  geometric_cl_is_hodge : ∀ (X : ComplexProjectiveVariety) (k : Nat) (z : RationalChowGroup X k),
    IsHodgeClass (geometric_cl X k z)

variable (B : BlueprintData)

/-- Clay Π-sentence on one smooth host. -/
def ClayHodge (X : B.ComplexProjectiveVariety) (_hX : B.IsSmooth X) (k : Nat) : Prop :=
  ∀ gamma : B.RationalCohomology X k,
    B.IsHodgeClass gamma → ∃ z : B.RationalChowGroup X k, B.geometric_cl X k z = gamma

/-- Geometric Σ-sentence. No inhabitant supplied. -/
def ClayDisproofStatement : Prop :=
  ∃ (X : B.ComplexProjectiveVariety) (_hX : B.IsSmooth X) (k : Nat)
    (gamma : B.RationalCohomology X k),
      B.IsHodgeClass gamma ∧
        ∀ z : B.RationalChowGroup X k, B.geometric_cl X k z = gamma → False

-- Open status (prose, not a theorem): no geometric constructor is supplied. A future term would have to supply
-- X, smoothness, a Hodge class, and a host-specific miss lemma, not a global axiom of False.

/-- No interface-free gadget inhabits the blueprint target uniformly: there is a blueprint (one
smooth host, every class algebraic) on which `ClayDisproofStatement` is false. In particular the
sentinel `zeroCycle`, which is not a `ComplexProjectiveVariety`, does not make the target hold for
every blueprint. This is a statement about the interface, not about actual varieties. -/
theorem gadget_does_not_unify : ∃ B : BlueprintData, ¬ ClayDisproofStatement B := by
  refine ⟨{ ComplexProjectiveVariety := Unit, IsSmooth := fun _ => True,
             RationalChowGroup := fun _ _ => Unit, RationalCohomology := fun _ _ => Unit,
             IsHodgeClass := fun _ => True, geometric_cl := fun _ _ _ => (),
             geometric_cl_is_hodge := fun _ _ _ => trivial }, ?_⟩
  rintro ⟨_, _, _, γ, _, hmiss⟩
  cases γ
  exact hmiss () rfl

end ClayBlueprint
end Hodge
