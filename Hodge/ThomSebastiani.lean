/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Hodge.LinZhang
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Kronecker

/-!
# Thom–Sebastiani names (Lin–Zhang literature)

Rank-one factorizations `L_r = (ℓ_r, h_r)` and tensors
`E_I = L_0 ⊔ ⋯ ⊔ L_m` are how Lin–Zhang generate algebraic classes
on their split family. Named here. Not constructed. Not a miss.
-/

namespace Hodge
namespace ThomSebastiani

structure RankOneFactorization where
  d : Nat

open Matrix Kronecker

/-- The first differential of the tensor product of two matrix factorizations. -/
def tensorD {R : Type*} [CommRing R] {n m : Type*} [DecidableEq n] [DecidableEq m]
    (A₁ B₁ : Matrix n n R) (A₂ B₂ : Matrix m m R) : Matrix ((n × m) ⊕ (n × m)) ((n × m) ⊕ (n × m)) R :=
  fromBlocks (A₁ ⊗ₖ (1 : Matrix m m R)) ((1 : Matrix n n R) ⊗ₖ A₂)
    (-((1 : Matrix n n R) ⊗ₖ B₂)) (B₁ ⊗ₖ (1 : Matrix m m R))

/-- The second differential of the tensor product of two matrix factorizations. -/
def tensorE {R : Type*} [CommRing R] {n m : Type*} [DecidableEq n] [DecidableEq m]
    (A₁ B₁ : Matrix n n R) (A₂ B₂ : Matrix m m R) : Matrix ((n × m) ⊕ (n × m)) ((n × m) ⊕ (n × m)) R :=
  fromBlocks (B₁ ⊗ₖ (1 : Matrix m m R)) (-((1 : Matrix n n R) ⊗ₖ A₂))
    ((1 : Matrix n n R) ⊗ₖ B₂) (A₁ ⊗ₖ (1 : Matrix m m R))

/-- Thom-Sebastiani for matrix factorizations: if `(A₁, B₁)` is a matrix factorization of `f` and
`(A₂, B₂)` one of `g` over a commutative ring, then the tensor product `(tensorD, tensorE)` is a
matrix factorization of `f + g`. Applied repeatedly to rank-one factorizations `L_r = (ℓ_r, h_r)`
it gives the tensors `E_I = L_0 ⊗ ⋯ ⊗ L_m` of the Lin-Zhang construction. -/
theorem thom_sebastiani_tensor {R : Type*} [CommRing R] {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (f g : R) (A₁ B₁ : Matrix n n R) (A₂ B₂ : Matrix m m R)
    (h₁ : A₁ * B₁ = f • (1 : Matrix n n R)) (h₁' : B₁ * A₁ = f • (1 : Matrix n n R))
    (h₂ : A₂ * B₂ = g • (1 : Matrix m m R)) (h₂' : B₂ * A₂ = g • (1 : Matrix m m R)) :
    tensorD A₁ B₁ A₂ B₂ * tensorE A₁ B₁ A₂ B₂ = (f + g) • (1 : Matrix _ _ R) ∧
      tensorE A₁ B₁ A₂ B₂ * tensorD A₁ B₁ A₂ B₂ = (f + g) • (1 : Matrix _ _ R) := by
  have key : ∀ (X : Matrix n n R) (Y : Matrix m m R),
      (X ⊗ₖ (1 : Matrix m m R)) * ((1 : Matrix n n R) ⊗ₖ Y) =
        ((1 : Matrix n n R) ⊗ₖ Y) * (X ⊗ₖ (1 : Matrix m m R)) := by
    intro X Y
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
  have one1 : ∀ (X Y : Matrix n n R), (X ⊗ₖ (1 : Matrix m m R)) * (Y ⊗ₖ (1 : Matrix m m R)) =
      (X * Y) ⊗ₖ (1 : Matrix m m R) := by
    intro X Y; rw [← mul_kronecker_mul, Matrix.mul_one]
  have one2 : ∀ (X Y : Matrix m m R), ((1 : Matrix n n R) ⊗ₖ X) * ((1 : Matrix n n R) ⊗ₖ Y) =
      (1 : Matrix n n R) ⊗ₖ (X * Y) := by
    intro X Y; rw [← mul_kronecker_mul, Matrix.mul_one]
  have hsum : (f + g) • (1 : Matrix ((n × m) ⊕ (n × m)) ((n × m) ⊕ (n × m)) R) =
      fromBlocks ((f • (1 : Matrix n n R)) ⊗ₖ (1 : Matrix m m R) + (1 : Matrix n n R) ⊗ₖ (g • (1 : Matrix m m R)))
        0 0 ((f • (1 : Matrix n n R)) ⊗ₖ (1 : Matrix m m R) + (1 : Matrix n n R) ⊗ₖ (g • (1 : Matrix m m R))) := by
    rw [smul_kronecker, kronecker_smul, one_kronecker_one, ← add_smul, ← fromBlocks_one,
      fromBlocks_smul, smul_zero]
  constructor
  · rw [tensorD, tensorE, fromBlocks_multiply, hsum]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, one1, one2, h₁, h₁', h₂, h₂', key]
    abel_nf
  · rw [tensorD, tensorE, fromBlocks_multiply, hsum]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, one1, one2, h₁, h₁', h₂, h₂', key]
    abel_nf

-- Literature status (prose, not theorems): on the Lin-Zhang family the paper claims these classes
-- exhaust Hdg, which is not a miss; outside that family the fourfold miss is OPEN.

end ThomSebastiani
end Hodge
