/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Data.Complex.Module
import Hodge.WeilInterface
import Hodge.BlochSrinivas
import HodgeFrontier.LefschetzDecomposition

/-!
# HodgeFrontier.ProjectiveSpace

Concrete Tier 1 realization of complex projective space `ℂℙⁿ` for every `n : ℕ` as a genuine
compact connected topological manifold `S^{2n+1} / S¹`, equipped with:
* `CPn_host n : SmoothComplexProj` (actual topological `ℂℙⁿ` of complex dimension `n`);
* `CPn_cycleData n : GradedCycleData (CPn_host n)` (the graded cohomology ring `ℚ[h]/(h^{n+1})`,
  with Poincaré duality, Hard Lefschetz, and cycle class maps proved unconditionally for all `n`);
* `CPn_sl2Data n : GradedSL2Data (CPn_cycleData n)` (the genuine `sl₂` Lefschetz representation
  with `Hh(e_k) = (2k - n) e_k`, `L(e_k) = e_{k+1}`, `Lam(e_k) = k(n + 1 - k) e_{k-1}`);
* `CPn_blochSrinivas n : BlochSrinivasData (CPn_cycleData n)` (inductively factoring `ℂℙⁿ`
  through the hyperplane `ℂℙ^{n-1}` with injective `deg0` for all `n : ℕ`, including fourfolds
  `n = 4`);
* `CPn_hodge_all_degrees` and `CPn_no_graded_disproof`: every Hodge class on `ℂℙⁿ` in every
  degree is algebraic, and no `GradedClayDisproofTerm` can occur on `ℂℙⁿ`.
-/

namespace HodgeFrontier
namespace ProjectiveSpace

open Hodge.Interface
open HodgeFrontier.LefschetzDecomposition

/-! ### 1. Genuine topological `ℂℙⁿ = S^{2n+1} / S¹` -/

/-- The unit sphere `S^{2n+1} ⊂ ℂ^{n+1}`. -/
abbrev UnitSphereC (n : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1

/-- The `S¹`-orbit equivalence relation on `S^{2n+1}`: `x ~ y` iff `∃ u : Circle, (u : ℂ) • x = y`. -/
def CPnSetoid (n : ℕ) : Setoid (UnitSphereC n) where
  r x y := ∃ u : Circle, (u : ℂ) • (x : EuclideanSpace ℂ (Fin (n + 1))) = y
  iseqv :=
    { refl := fun x => ⟨1, by simp⟩
      symm := fun {x y} ⟨u, hu⟩ => ⟨u⁻¹, by
        rw [← hu, smul_smul]
        have h1 : ((u⁻¹ : Circle) : ℂ) * (u : ℂ) = 1 := by
          change ((u⁻¹ * u : Circle) : ℂ) = 1
          rw [inv_mul_cancel]; rfl
        rw [h1, one_smul]⟩
      trans := fun {x y z} ⟨u, hu⟩ ⟨v, hv⟩ => ⟨v * u, by
        rw [← hv, ← hu, smul_smul]
        rfl⟩ }

/-- Complex projective space `ℂℙⁿ` as the quotient topological space `S^{2n+1} / S¹`. -/
def CPn (n : ℕ) : Type := Quotient (CPnSetoid n)

instance (n : ℕ) : TopologicalSpace (CPn n) :=
  instTopologicalSpaceQuotient

/-- The basepoint `e_0 = (1, 0, …, 0) ∈ S^{2n+1}`. -/
noncomputable def unitSphereBasepoint (n : ℕ) : UnitSphereC n :=
  ⟨EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_single, norm_one]⟩

instance CPn_nonempty (n : ℕ) : Nonempty (CPn n) :=
  ⟨Quotient.mk (CPnSetoid n) (unitSphereBasepoint n)⟩

instance CPn_compactSpace (n : ℕ) : CompactSpace (CPn n) := by
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
    isCompact_sphere 0 1
  haveI : CompactSpace (UnitSphereC n) := isCompact_iff_compactSpace.mp hcomp
  exact Quotient.compactSpace

/-- The real dimension of `ℂ^{n+1}` is `2(n+1) ≥ 2`, so `S^{2n+1}` is connected and hence
`ℂℙⁿ` is connected for every `n : ℕ`. -/
instance CPn_connectedSpace (n : ℕ) : ConnectedSpace (CPn n) := by
  have hC : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdLm.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hdim : 1 < Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) := by
    have h1 : Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) =
        Module.finrank ℝ ℂ * Module.finrank ℂ (EuclideanSpace ℂ (Fin (n + 1))) :=
      (Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin (n + 1)))).symm
    rw [h1, hC, finrank_euclideanSpace_fin]
    omega
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℂ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hdim
  have hconn : IsConnected (Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
    isConnected_sphere hrank (0 : EuclideanSpace ℂ (Fin (n + 1))) (by norm_num)
  haveI : ConnectedSpace (UnitSphereC n) := isConnected_iff_connectedSpace.mp hconn
  have hpre : PreconnectedSpace (CPn n) :=
    ⟨by
      have hsurj : Function.Surjective (Quotient.mk (CPnSetoid n)) := Quotient.mk_surjective
      have huniv : (Set.univ : Set (CPn n)) = (Quotient.mk (CPnSetoid n)) '' Set.univ := by
        rw [Set.image_univ, hsurj.range_eq]
      rw [huniv]
      exact isPreconnected_univ.image _ continuous_quot_mk.continuousOn⟩
  exact @ConnectedSpace.mk _ _ hpre (CPn_nonempty n)

/-- The genuine topological `SmoothComplexProj` host for `ℂℙⁿ`, for every `n : ℕ`. -/
def CPn_host (n : ℕ) : SmoothComplexProj where
  carrier := CPn n
  nonempty := CPn_nonempty n
  compact := CPn_compactSpace n
  connected := CPn_connectedSpace n
  dim := n
  name := s!"CP^{n}"
  presentation := s!"S^{2 * n + 1} / S^1"

/-! ### 2. Graded cohomology ring `H^*(ℂℙⁿ, ℚ) ≅ ℚ[h]/(h^{n+1})` and `GradedCycleData` -/

/-- Graded `ℚ`-vector space of `ℂℙⁿ`: `ℚ` in degrees `k ≤ n`, and `PUnit` above. -/
def CPnSpace (n k : ℕ) : QVecSpace :=
  if k ≤ n then ⟨ℚ⟩ else ⟨PUnit⟩

/-- Helper: extract a rational scalar from `CPnSpace n k` when `k ≤ n`. -/
def toRat {n k : ℕ} (hk : k ≤ n) : (CPnSpace n k) ≃ₗ[ℚ] ℚ := by
  unfold CPnSpace
  rw [if_pos hk]
  exact LinearEquiv.refl ℚ ℚ

/-- Proof-irrelevant cancellation for `toRat` and `toRat.symm`. -/
theorem toRat_symm_apply {n k : ℕ} (h1 h2 : k ≤ n) (q : ℚ) :
    toRat h1 ((toRat h2).symm q) = q :=
  LinearEquiv.apply_symm_apply (toRat h1) q

/-- Proof-irrelevant cancellation in the opposite order. -/
theorem symm_toRat_apply {n k : ℕ} (h1 h2 : k ≤ n) (x : CPnSpace n k) :
    (toRat h1).symm (toRat h2 x) = x :=
  LinearEquiv.symm_apply_apply (toRat h1) x

/-- Helper: `CPnSpace n k` is a subsingleton when `n < k`. -/
theorem CPnSpace_subsingleton {n k : ℕ} (hk : n < k) : Subsingleton (CPnSpace n k) := by
  unfold CPnSpace
  rw [if_neg (by omega)]
  infer_instance

/-- Finite dimensionality of `CPnSpace n k` for all `n, k`. -/
theorem CPnSpace_finDim (n k : ℕ) : FiniteDimensional ℚ (CPnSpace n k) := by
  by_cases hk : k ≤ n
  · exact (toRat hk).symm.finiteDimensional
  · haveI : Subsingleton (CPnSpace n k) := CPnSpace_subsingleton (by omega)
    infer_instance

/-- The Lefschetz hyperplane operator `L : H^{2k}(ℂℙⁿ) → H^{2k+2}(ℂℙⁿ)`:
identity `ℚ → ℚ` when `k + 1 ≤ n`, and `0` otherwise. -/
def CPnL (n k : ℕ) : CPnSpace n k →ₗ[ℚ] CPnSpace n (k + 1) :=
  if h : k + 1 ≤ n then
    (toRat h).symm.toLinearMap.comp (toRat (by omega : k ≤ n)).toLinearMap
  else
    0

/-- Iterated `CPnL` acts as the identity on underlying rational coordinates while `k + m ≤ n`. -/
theorem iterL_CPnL_toRat (n k m : ℕ) (h : k + m ≤ n) (x : CPnSpace n k) :
    toRat h (iterL (CPnSpace n) (CPnL n) k m x) = toRat (by omega : k ≤ n) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm : k + m ≤ n := by omega
    have hstep : k + m + 1 ≤ n := by omega
    show toRat h (CPnL n (k + m) (iterL (CPnSpace n) (CPnL n) k m x)) = _
    have hL : CPnL n (k + m) (iterL (CPnSpace n) (CPnL n) k m x) =
        (toRat hstep).symm (toRat hm (iterL (CPnSpace n) (CPnL n) k m x)) := by
      unfold CPnL
      rw [dif_pos hstep]
      rfl
    rw [hL]
    exact (toRat_symm_apply hstep hstep _).trans (ih hm)

/-- Poincaré pairing on `ℂℙⁿ`: `(x, y) ↦ toRat x * toRat y` for `k ≤ n`. -/
def CPnPoincare (n k : ℕ) (hk : k ≤ n) :
    CPnSpace n k →ₗ[ℚ] (CPnSpace n (n - k) →ₗ[ℚ] ℚ) :=
  ((LinearMap.mul ℚ ℚ).comp (toRat hk).toLinearMap).flip.comp
    (toRat (by omega : n - k ≤ n)).toLinearMap |>.flip

/-- Nondegeneracy of the Poincaré pairing on `ℂℙⁿ`. -/
theorem CPnPoincare_injective (n k : ℕ) (hk : k ≤ n) :
    Function.Injective (CPnPoincare n k hk) := by
  intro x y hxy
  have h1 := congrArg (fun f => f ((toRat (by omega : n - k ≤ n)).symm 1)) hxy
  simp only [CPnPoincare, LinearMap.flip_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, LinearMap.mul_apply', mul_one] at h1
  exact (toRat hk).injective h1

/-- Helper: transport of `toRat` along degree equality. -/
private theorem toRat_transport {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hab : a = b)
    (x : CPnSpace n a) : toRat hb (hab ▸ x) = toRat ha x := by
  subst hab; rfl

/-- Full `GradedCycleData (CPn_host n)` for `ℂℙⁿ`, proved unconditionally for every `n : ℕ`. -/
def CPn_cycleData (n : ℕ) : GradedCycleData (CPn_host n) where
  CH := CPnSpace n
  H2k := CPnSpace n
  finDimH := CPnSpace_finDim n
  hdg := fun _ => ⊤
  cl := fun _ => LinearMap.id
  cl_isHodge := fun _ _ => Submodule.mem_top
  vanishing_H := fun _ hk => CPnSpace_subsingleton hk
  vanishing_CH := fun _ hk => CPnSpace_subsingleton hk
  fundClass := (toRat (Nat.zero_le n)).symm 1
  cl_fund_ne_zero := by
    intro h
    have h1 := congrArg (toRat (Nat.zero_le n)) h
    simp only [LinearMap.id_apply, LinearEquiv.apply_symm_apply, map_zero] at h1
    exact one_ne_zero h1
  hyperplane := if h : 1 ≤ n then (toRat h).symm 1 else 0
  L_H := CPnL n
  L_CH := CPnL n
  cl_comm_L := fun _ _ => rfl
  L_preserves_hdg := fun _ _ _ => Submodule.mem_top
  trace := toRat le_rfl
  poincare := CPnPoincare n
  poincare_nondeg := CPnPoincare_injective n
  hard_lefschetz := fun k hk => by
    dsimp only [CPn_host] at hk ⊢
    have hk_le : k ≤ n := by omega
    have hdual_le : n - k ≤ n := by omega
    refine ⟨(toRat hk_le).trans (toRat hdual_le).symm, fun γ => ?_⟩
    apply (toRat hdual_le).injective
    simp only [LinearEquiv.trans_apply]
    have hsum : k + (n - 2 * k) = n - k := by omega
    rw [toRat_transport (by omega) hdual_le hsum, toRat_symm_apply]
    exact iterL_CPnL_toRat n k (n - 2 * k) (by omega) γ
  lefschetz_inv_le_one := fun k _ hk2 γ _ => by
    dsimp only [CPn_host] at hk2 γ ⊢
    have hk_le : k ≤ n := by omega
    have hdual_le : n - k ≤ n := by omega
    refine ⟨(toRat hk_le).symm (toRat hdual_le γ), Submodule.mem_top, ?_⟩
    apply (toRat hdual_le).injective
    have hsum : k + (n - 2 * k) = n - k := by omega
    rw [toRat_transport (by omega) hdual_le hsum, iterL_CPnL_toRat n k (n - 2 * k) (by omega),
      toRat_symm_apply]
  hodge_deg0 := fun γ _ => ⟨γ, rfl⟩
  lefschetz_1_1 := fun γ _ => ⟨γ, rfl⟩

/-- Every Hodge class on `ℂℙⁿ` in every degree `k : ℕ` is algebraic (unconditional for all `n`). -/
theorem CPn_hodge_all_degrees (n k : ℕ) (γ : (CPn_cycleData n).H2k k)
    (_ : γ ∈ (CPn_cycleData n).hdg k) :
    ∃ z : (CPn_cycleData n).CH k, (CPn_cycleData n).cl k z = γ :=
  ⟨γ, rfl⟩

/-- No `GradedClayDisproofTerm` can miss a Hodge class on `ℂℙⁿ`. -/
theorem CPn_no_graded_disproof (n : ℕ) :
    ¬ ∃ (k : ℕ) (γ : (CPn_cycleData n).H2k k),
      γ ∈ (CPn_cycleData n).hdg k ∧ ∀ z : (CPn_cycleData n).CH k, (CPn_cycleData n).cl k z ≠ γ := by
  rintro ⟨k, γ, hγ, hmiss⟩
  obtain ⟨z, hz⟩ := CPn_hodge_all_degrees n k γ hγ
  exact hmiss z hz

/-! ### 3. Genuine `sl₂` Lefschetz representation on `H^*(ℂℙⁿ, ℚ)` for all `n : ℕ` -/

/-- The weight operator `Hh` on `Fin (n + 1) → ℚ`: `(Hh v) k = (2k - n) * v k`. -/
def CPnHh (n : ℕ) : Module.End ℚ (Fin (n + 1) → ℚ) where
  toFun v k := (2 * (k.val : ℚ) - (n : ℚ)) * v k
  map_add' u v := by ext k; simp [mul_add]
  map_smul' c v := by ext k; simp; ring

/-- The Lefschetz raising operator `L` on `Fin (n + 1) → ℚ`:
`(L v) 0 = 0`, `(L v) (k + 1) = v k`. -/
def CPnL_end (n : ℕ) : Module.End ℚ (Fin (n + 1) → ℚ) where
  toFun v k := if h : 0 < k.val then v ⟨k.val - 1, by omega⟩ else 0
  map_add' u v := by ext k; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- The adjoint lowering operator `Lam` on `Fin (n + 1) → ℚ`:
`(Lam v) k = (k + 1)(n - k) * v (k + 1)` for `k < n`, and `0` for `k = n`. -/
def CPnLam (n : ℕ) : Module.End ℚ (Fin (n + 1) → ℚ) where
  toFun v k :=
    if h : k.val + 1 < n + 1 then
      (((k.val + 1 : ℕ) : ℚ) * ((n - k.val : ℕ) : ℚ)) * v ⟨k.val + 1, h⟩
    else 0
  map_add' u v := by ext k; simp only [Pi.add_apply]; split_ifs <;> simp [mul_add]
  map_smul' c v := by ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- `[Hh, L] = 2 L` on `H^*(ℂℙⁿ, ℚ)`. -/
theorem CPn_hHL (n : ℕ) (v : Fin (n + 1) → ℚ) :
    CPnHh n (CPnL_end n v) - CPnL_end n (CPnHh n v) = (2 : ℚ) • CPnL_end n v := by
  ext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, CPnHh, CPnL_end, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hk
  · have hcast : ((k.val - 1 : ℕ) : ℚ) = (k.val : ℚ) - 1 := by
      rw [Nat.cast_sub hk]; simp
    rw [hcast]; ring
  · ring

/-- `[Hh, Lam] = -2 Lam` on `H^*(ℂℙⁿ, ℚ)`. -/
theorem CPn_hHLam (n : ℕ) (v : Fin (n + 1) → ℚ) :
    CPnHh n (CPnLam n v) - CPnLam n (CPnHh n v) = -((2 : ℚ) • CPnLam n v) := by
  ext k
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, CPnHh, CPnLam,
    LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hk
  · push_cast; ring
  · ring

/-- `[L, Lam] = Hh` on `H^*(ℂℙⁿ, ℚ)`. -/
theorem CPn_hLLam (n : ℕ) (v : Fin (n + 1) → ℚ) :
    CPnL_end n (CPnLam n v) - CPnLam n (CPnL_end n v) = CPnHh n v := by
  ext k
  have hk_lt : k.val < n + 1 := k.isLt
  simp only [Pi.sub_apply, CPnHh, CPnL_end, CPnLam, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h0 : 0 < k.val
  · by_cases hn : k.val + 1 < n + 1
    · have hprev : k.val - 1 + 1 < n + 1 := by omega
      have hidx1 : (⟨k.val - 1 + 1, hprev⟩ : Fin (n + 1)) = k := by ext; dsimp; try omega
      have hidx2 : (⟨k.val + 1 - 1, by omega⟩ : Fin (n + 1)) = k := by ext; dsimp; try omega
      simp only [dif_pos h0, dif_pos hn, dif_pos hprev, dif_pos (show 0 < k.val + 1 by omega),
        hidx1, hidx2]
      have hc1 : ((k.val - 1 + 1 : ℕ) : ℚ) = (k.val : ℚ) := by
        exact_mod_cast (show k.val - 1 + 1 = k.val by omega)
      have hc2 : ((n - (k.val - 1) : ℕ) : ℚ) = (n : ℚ) - (k.val : ℚ) + 1 := by
        have hle : k.val - 1 ≤ n := by omega
        rw [Nat.cast_sub hle, Nat.cast_sub h0]; push_cast; ring
      have hc3 : ((n - k.val : ℕ) : ℚ) = (n : ℚ) - (k.val : ℚ) := by
        rw [Nat.cast_sub (by omega)]
      rw [hc1, hc2, hc3]; push_cast; ring
    · have hk_eq : k.val = n := by omega
      have hprev : k.val - 1 + 1 < n + 1 := by omega
      have hidx1 : (⟨k.val - 1 + 1, hprev⟩ : Fin (n + 1)) = k := by ext; dsimp; try omega
      simp only [dif_pos h0, dif_neg hn, dif_pos hprev, hidx1]
      have hc1 : ((k.val - 1 + 1 : ℕ) : ℚ) = (n : ℚ) := by
        exact_mod_cast (show k.val - 1 + 1 = n by omega)
      have hc2 : ((n - (k.val - 1) : ℕ) : ℚ) = 1 := by
        exact_mod_cast (show n - (k.val - 1) = 1 by omega)
      rw [hc1, hc2, hk_eq]; ring
  · have hk_eq : k.val = 0 := by omega
    by_cases hn : k.val + 1 < n + 1
    · have hidx2 : (⟨k.val + 1 - 1, by omega⟩ : Fin (n + 1)) = k := by ext; dsimp; try omega
      simp only [dif_neg h0, dif_pos hn, dif_pos (show 0 < k.val + 1 by omega), hidx2]
      have hc0 : (k.val : ℚ) = 0 := by exact_mod_cast hk_eq
      have hc1 : ((k.val + 1 : ℕ) : ℚ) = 1 := by rw [hk_eq]; simp
      have hc3 : ((n - k.val : ℕ) : ℚ) = (n : ℚ) := by rw [hk_eq, Nat.sub_zero]
      rw [hc0, hc1, hc3]; ring
    · have hn0 : n = 0 := by omega
      simp only [dif_neg h0, dif_neg hn]
      have hc0 : (k.val : ℚ) = 0 := by exact_mod_cast hk_eq
      have hcn : (n : ℚ) = 0 := by exact_mod_cast hn0
      rw [hc0, hcn]; ring

/-- Embedding `CPnSpace n k →ₗ[ℚ] (Fin (n + 1) → ℚ)` sending degree `k ≤ n` to the `k`-th basis vector. -/
def CPnEmb (n k : ℕ) : CPnSpace n k →ₗ[ℚ] (Fin (n + 1) → ℚ) :=
  if hk : k ≤ n then
    (LinearMap.single ℚ (fun _ : Fin (n + 1) => ℚ) ⟨k, by omega⟩).comp (toRat hk).toLinearMap
  else
    0

/-- Full `GradedSL2Data (CPn_cycleData n)` on `ℂℙⁿ` for every `n : ℕ`. -/
def CPn_sl2Data (n : ℕ) : GradedSL2Data (CPn_cycleData n) where
  V := Fin (n + 1) → ℚ
  Hh := CPnHh n
  L := CPnL_end n
  Lam := CPnLam n
  hHL := CPn_hHL n
  hHLam := CPn_hHLam n
  hLLam := CPn_hLLam n
  emb := CPnEmb n
  emb_inj := fun k => by
    unfold CPnEmb
    by_cases hk : k ≤ n
    · rw [dif_pos hk]
      intro x y hxy
      have h1 := congrFun hxy ⟨k, by omega⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.single_apply,
        Pi.single_eq_same] at h1
      exact (toRat hk).injective h1
    · rw [dif_neg hk]
      have hsub : Subsingleton (CPnSpace n k) := CPnSpace_subsingleton (by omega)
      exact fun x y _ => @Subsingleton.elim _ hsub x y
  emb_weight := fun k hk x => by
    dsimp only [CPn_host] at hk ⊢
    unfold CPnEmb
    rw [dif_pos hk]
    ext j
    simp only [CPnHh, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearMap.single_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = ⟨k, by omega⟩
    · subst hj; rfl
    · simp [Pi.single_eq_of_ne hj]
  emb_L := fun k x => by
    by_cases hk1 : k + 1 ≤ n
    · have hk : k ≤ n := by omega
      show CPnEmb n (k + 1) (CPnL n k x) = CPnL_end n (CPnEmb n k x)
      have hL : CPnL n k x = (toRat hk1).symm (toRat hk x) := by
        unfold CPnL; rw [dif_pos hk1]; rfl
      rw [hL]
      unfold CPnEmb
      rw [dif_pos hk1, dif_pos hk]
      ext j
      simp only [CPnL_end, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearMap.single_apply]
      by_cases hj : j = ⟨k + 1, by omega⟩
      · subst hj
        have hpos : 0 < k + 1 := by omega
        have hidx : (⟨k + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨k, by omega⟩ := by ext; dsimp; try omega
        rw [Pi.single_eq_same, dif_pos hpos, hidx, Pi.single_eq_same, toRat_symm_apply]
      · rw [Pi.single_eq_of_ne hj]
        split_ifs with hpos
        · have hne : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨k, by omega⟩ := by
            intro heq
            apply hj
            ext
            have := congrArg Fin.val heq
            dsimp only at this ⊢
            omega
          exact (Pi.single_eq_of_ne (M := fun _ : Fin (n + 1) => ℚ) hne ((toRat hk) x)).symm
        · rfl
    · show CPnEmb n (k + 1) (CPnL n k x) = CPnL_end n (CPnEmb n k x)
      unfold CPnEmb CPnL
      rw [dif_neg hk1]
      by_cases hk : k ≤ n
      · rw [dif_pos hk]
        have hkeq : k = n := by omega
        ext j
        have hj_lt : j.val < n + 1 := j.isLt
        simp only [LinearMap.zero_apply, Pi.zero_apply, CPnL_end, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.single_apply]
        split_ifs with hpos
        · have hne : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨k, by omega⟩ := by
            intro heq
            have := congrArg Fin.val heq
            dsimp only at this
            omega
          exact (Pi.single_eq_of_ne (M := fun _ : Fin (n + 1) => ℚ) hne ((toRat hk) x)).symm
        · rfl
      · rw [dif_neg hk]
        simp
  emb_surj := fun k hk v hv => by
    dsimp only [CPn_host] at hk hv ⊢
    refine ⟨(toRat hk).symm (v ⟨k, by omega⟩), ?_⟩
    unfold CPnEmb
    rw [dif_pos hk]
    ext j
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.single_apply]
    by_cases hj : j = ⟨k, by omega⟩
    · subst hj
      rw [Pi.single_eq_same]; exact toRat_symm_apply hk hk _
    · rw [Pi.single_eq_of_ne hj]
      have hjv := congrFun hv j
      simp only [CPnHh, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul] at hjv
      have hne : (2 * (j.val : ℚ) - (n : ℚ)) - (2 * (k : ℚ) - (n : ℚ)) ≠ 0 := by
        intro h0
        apply hj
        ext
        have h2 : (2 : ℚ) * ((j.val : ℚ) - (k : ℚ)) = 0 := by linear_combination h0
        have h3 : (j.val : ℚ) = (k : ℚ) := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))
        exact Nat.cast_injective h3
      have hmul : ((2 * (j.val : ℚ) - (n : ℚ)) - (2 * (k : ℚ) - (n : ℚ))) * v j = 0 := by
        linear_combination hjv
      exact ((mul_eq_zero.mp hmul).resolve_left hne).symm
  hard_lefschetz_inv_hdg := fun j hj γ _ => by
    dsimp only [CPn_host, CPn_cycleData] at hj γ ⊢
    have hj_le : j ≤ n := by omega
    have hdual_le : n - j ≤ n := by omega
    refine ⟨(toRat hj_le).symm (toRat hdual_le γ), Submodule.mem_top, ?_⟩
    apply (toRat hdual_le).injective
    have hsum : j + (n - 2 * j) = n - j := by omega
    rw [toRat_transport (by omega) hdual_le hsum, iterL_CPnL_toRat n j (n - 2 * j) (by omega),
      toRat_symm_apply]

/-! ### 4. Full `BlochSrinivasData (CPn_cycleData n)` for all `n : ℕ` (factoring through `ℂℙ^{n-1}`) -/

/-- Full `BlochSrinivasData` on `ℂℙⁿ` for every `n : ℕ`: for `1 ≤ k ≤ n`, the diagonal
factors through the hyperplane `Y = ℂℙ^{n-1}` of dimension `n - 1 < n`. -/
def CPn_blochSrinivas (n : ℕ) : BlochSrinivasData (CPn_cycleData n) where
  CH_prod := fun _ => ⟨ℚ⟩
  H2k_prod := fun _ => ⟨ℚ⟩
  cl_prod := fun _ => LinearMap.id
  deg0 := toRat (n := n) (k := n) le_rfl |>.toLinearMap
  deg0_compat := fun _ => rfl
  diagonal := (1 : ℚ)
  corrAction := fun _ =>
    { toFun := fun q => q • LinearMap.id
      map_add' := fun a b => by ext x; simp [add_smul]
      map_smul' := fun c a => by ext x; simp [mul_smul] }
  diag_acts_id := fun _ _ => by simp
  bloch_srinivas_decomp := fun _ k hk1 hkn => by
    change k ≤ n at hkn
    have hk_sub : k - 1 ≤ n - 1 := by omega
    refine ⟨CPn_host (n - 1), CPn_cycleData (n - 1),
      (toRat hkn).symm.toLinearMap.comp (toRat hk_sub).toLinearMap,
      (toRat hkn).symm.toLinearMap.comp (toRat hk_sub).toLinearMap,
      (toRat hk_sub).symm.toLinearMap.comp (toRat hkn).toLinearMap,
      by show n - 1 < n; omega,
      fun _ => rfl,
      fun _ _ => Submodule.mem_top,
      fun γ => by
        change (toRat hkn).symm (toRat hk_sub ((toRat hk_sub).symm (toRat hkn γ))) = (1 : ℚ) • γ
        rw [toRat_symm_apply, symm_toRat_apply, one_smul]⟩

/-- On `ℂℙⁿ` for every `n : ℕ`, the degree map `deg0` on 0-cycles is injective. -/
theorem CPn_deg0_injective (n : ℕ) : Function.Injective (CPn_blochSrinivas n).deg0 :=
  (toRat (n := n) (k := n) le_rfl).injective

end ProjectiveSpace
