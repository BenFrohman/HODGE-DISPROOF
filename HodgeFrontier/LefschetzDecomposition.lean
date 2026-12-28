/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Hodge.LowDimensionCores
import Hodge.WeilInterface

/-!
# HodgeFrontier.LefschetzDecomposition

Unconditional proof of the Lefschetz Primitive Decomposition Theorem from an `sl₂`-triple
`(Hh, L, Lam)` on a finite-dimensional vector space `V` over a field `K` of characteristic `0`,
extending `Hodge.LowDimensionCores.hard_lefschetz_of_sl2`.

Main results proved with zero `sorry` and only standard axioms:
* `primitiveSpace`: the primitive subspace `P(-k) := E(-k) ∩ ker(L^{k+1})`.
* `mem_primitiveSpace_iff_ker_Lam`: on `E(-k)`, `L^{k+1} v = 0 ↔ Lam v = 0`.
* `lefschetz_step_exists_unique`: every `v ∈ E(-k)` decomposes uniquely as `v = p + L u` with
  `p ∈ primitiveSpace Hh L k` and `u ∈ E(-(k+2))`.
* `lefschetz_step_equiv`: the explicit `K`-linear isomorphism
  `(primitiveSpace Hh L k × E(-(k+2))) ≃ₗ[K] E(-k)`.
* `lefschetz_primitive_decomposition_neg`: every `v ∈ E(-k)` has a unique finite decomposition
  `v = ∑ r : Fin R, (L ^ r) (p r)` with `p r ∈ primitiveSpace Hh L (k + 2 * r)`.
* `lefschetz_primitive_decomposition_pos`: every `w ∈ E(k)` has a unique finite decomposition
  `w = ∑ r : Fin R, (L ^ (k + r)) (p r)` with `p r ∈ primitiveSpace Hh L (k + 2 * r)`.
* `hodge_reduces_to_primitive_of_sl2`: on a `GradedCycleData` equipped with a compatible
  `sl₂` Lefschetz action whose inverse Hard Lefschetz isomorphism preserves `hdg`, algebraicity
  of all primitive Hodge classes in degrees `2k ≤ dim` implies algebraicity of every Hodge class
  in every degree `k ≤ dim`.
-/

namespace HodgeFrontier
namespace LefschetzDecomposition

open scoped BigOperators
open Hodge.LowDimensionCores

section SL2Primitive

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (Hh L Lam : Module.End K V)

/-- The primitive subspace of weight `-k`: `E(-k) ∩ ker(L^{k+1})`. -/
def primitiveSpace (k : ℕ) : Submodule K V :=
  Module.End.eigenspace Hh (-(k : K)) ⊓ LinearMap.ker (L ^ (k + 1))

/-- Membership characterization of `primitiveSpace`. -/
theorem mem_primitiveSpace_iff {k : ℕ} {v : V} :
    v ∈ primitiveSpace Hh L k ↔ Hh v = (-(k : K)) • v ∧ (L ^ (k + 1)) v = 0 := by
  simp [primitiveSpace, LinearMap.mem_ker]

/-- `L^t` eventually annihilates every eigenvector of `Hh` in finite dimension. -/
theorem L_pow_eventually_zero [CharZero K] [FiniteDimensional K V]
    (hHL : ∀ v, Hh (L v) - L (Hh v) = (2 : K) • L v)
    {μ : K} {v : V} (hv : Hh v = μ • v) :
    ∃ t : ℕ, (L ^ t) v = 0 := by
  have sHLam : ∀ w, (-Hh) (L w) - L ((-Hh) w) = -((2 : K) • L w) := by
    intro w; have := hHL w; simp only [LinearMap.neg_apply, map_neg]
    linear_combination (norm := module) -this
  have hv' : (-Hh) v = (-μ) • v := by
    rw [LinearMap.neg_apply, hv, neg_smul]
  exact Lam_pow_eventually_zero (-Hh) L sHLam hv'

/-- On `E(-k)`, a vector is killed by `L^{k+1}` if and only if it is killed by `Lam`. -/
theorem mem_primitiveSpace_iff_ker_Lam [CharZero K] [FiniteDimensional K V]
    (hHL : ∀ v, Hh (L v) - L (Hh v) = (2 : K) • L v)
    (hHLam : ∀ v, Hh (Lam v) - Lam (Hh v) = -((2 : K) • Lam v))
    (hLLam : ∀ v, L (Lam v) - Lam (L v) = Hh v)
    {k : ℕ} {v : V} (hv : Hh v = (-(k : K)) • v) :
    v ∈ primitiveSpace Hh L k ↔ Lam v = 0 := by
  rw [mem_primitiveSpace_iff]
  constructor
  · rintro ⟨_, hLk1⟩
    have hu : Hh (Lam v) = (-((k + 2 : ℕ) : K)) • Lam v := by
      rw [weight_shift_Lam Hh Lam hHLam hv]; push_cast; ring_nf
    obtain ⟨t, ht⟩ := Lam_pow_eventually_zero Hh Lam hHLam hu
    have hc := Lam_L_pow_commutator Hh L Lam hHL hLLam hv (k + 1)
    have hLk2 : (L ^ (k + 2)) v = 0 := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ', Module.End.mul_apply, hLk1, map_zero]
    rw [hLk2, hLk1, map_zero, smul_zero, sub_zero] at hc
    exact L_pow_injective_on_weight Hh L Lam hHL hHLam hLLam t (k + 2) (Lam v) hu ht (k + 2) le_rfl hc.symm
  · intro hLam
    refine ⟨hv, ?_⟩
    set w := (L ^ (k + 1)) v
    have hw : Hh w = ((k + 2 : ℕ) : K) • w := by
      dsimp only [w]
      rw [weight_shift_L Hh L hHL hv (k + 1)]
      congr 1; push_cast; ring
    have hLam_w : Lam w = 0 := by
      have hc := Lam_L_pow_commutator Hh L Lam hHL hLLam hv k
      rw [hLam, map_zero, zero_sub] at hc
      have hcoef : ((k : K) + 1) * (-(k : K) + (k : K)) = 0 := by ring
      rw [hcoef, zero_smul, neg_zero] at hc
      exact hc
    obtain ⟨t, ht⟩ := L_pow_eventually_zero Hh L hHL hw
    suffices ∀ m : ℕ, (L ^ m) w = 0 → w = 0 from this t ht
    intro m
    induction m with
    | zero => intro h0; simpa using h0
    | succ m ih =>
      intro hm
      have hc := Lam_L_pow_commutator Hh L Lam hHL hLLam hw m
      rw [hLam_w, map_zero, zero_sub, hm, map_zero] at hc
      have hc' : (((m : K) + 1) * (((k + 2 : ℕ) : K) + (m : K))) • (L ^ m) w = 0 := by
        simpa using hc.symm
      have hcoef : ((m : K) + 1) * (((k + 2 : ℕ) : K) + (m : K)) ≠ 0 := by
        refine mul_ne_zero (Nat.cast_add_one_ne_zero m) ?_
        have hcast : ((k + 2 : ℕ) : K) + (m : K) = ((k + 2 + m : ℕ) : K) := by push_cast; ring
        rw [hcast]
        exact Nat.cast_ne_zero.mpr (by omega)
      exact ih ((smul_eq_zero.mp hc').resolve_left hcoef)

/-- `L` maps `E(-(k+2))` into `E(-k)`. -/
theorem L_maps_neg_weight [CharZero K] (hHL : ∀ v, Hh (L v) - L (Hh v) = (2 : K) • L v)
    (k : ℕ) {u : V} (hu : u ∈ Module.End.eigenspace Hh (-((k + 2 : ℕ) : K))) :
    L u ∈ Module.End.eigenspace Hh (-(k : K)) := by
  rw [Module.End.mem_eigenspace_iff] at hu ⊢
  have h1 := weight_shift_L Hh L hHL hu 1
  simp only [pow_one, Nat.cast_one, mul_one] at h1
  rw [h1]
  congr 1
  push_cast
  ring

/-- One-step Lefschetz decomposition: every `v ∈ E(-k)` decomposes uniquely as `v = p + L u`
with `p ∈ primitiveSpace Hh L k` and `u ∈ E(-(k+2))`. -/
theorem lefschetz_step_exists_unique [CharZero K] [FiniteDimensional K V]
    (hHL : ∀ v, Hh (L v) - L (Hh v) = (2 : K) • L v)
    (hHLam : ∀ v, Hh (Lam v) - Lam (Hh v) = -((2 : K) • Lam v))
    (hLLam : ∀ v, L (Lam v) - Lam (L v) = Hh v)
    (k : ℕ) {v : V} (hv : v ∈ Module.End.eigenspace Hh (-(k : K))) :
    ∃! pu : primitiveSpace Hh L k × Module.End.eigenspace Hh (-((k + 2 : ℕ) : K)),
      (pu.1 : V) + L (pu.2 : V) = v := by
  obtain ⟨e, he⟩ := hard_lefschetz_of_sl2 Hh L Lam hHL hHLam hLLam (k + 2)
  have hLk1_mem : (L ^ (k + 1)) v ∈ Module.End.eigenspace Hh ((k + 2 : ℕ) : K) := by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [weight_shift_L Hh L hHL hv (k + 1)]
    congr 1; push_cast; ring
  let u : Module.End.eigenspace Hh (-((k + 2 : ℕ) : K)) := e.symm ⟨(L ^ (k + 1)) v, hLk1_mem⟩
  have hu_eq : (L ^ (k + 2)) (u : V) = (L ^ (k + 1)) v := by
    have h1 := he u
    have h2 : e u = ⟨(L ^ (k + 1)) v, hLk1_mem⟩ := e.apply_symm_apply _
    rw [h2] at h1
    exact h1.symm
  have hLu_mem : L (u : V) ∈ Module.End.eigenspace Hh (-(k : K)) :=
    L_maps_neg_weight Hh L hHL k u.2
  have hp_mem : v - L (u : V) ∈ primitiveSpace Hh L k := by
    rw [mem_primitiveSpace_iff]
    refine ⟨?_, ?_⟩
    · exact Module.End.mem_eigenspace_iff.mp (Submodule.sub_mem _ hv hLu_mem)
    · have hpow : (L ^ (k + 1 + 1)) (u : V) = (L ^ (k + 2)) (u : V) := rfl
      rw [map_sub, ← Module.End.mul_apply, ← pow_succ, hpow, hu_eq, sub_self]
  refine ⟨(⟨v - L (u : V), hp_mem⟩, u), by simp, ?_⟩
  rintro ⟨⟨p', hp'⟩, ⟨u', hu'⟩⟩ hsum
  dsimp only at hsum
  have hdiff : (L ^ (k + 2)) (u' - (u : V)) = 0 := by
    rw [map_sub, hu_eq]
    have h1 : (L ^ (k + 1)) (p' + L u') = (L ^ (k + 1)) v := congrArg (L ^ (k + 1)) hsum
    have hpow' : (L ^ (k + 1 + 1)) u' = (L ^ (k + 2)) u' := rfl
    rw [map_add, (mem_primitiveSpace_iff Hh L).mp hp' |>.2, zero_add,
      ← Module.End.mul_apply, ← pow_succ, hpow'] at h1
    exact sub_eq_zero.mpr h1
  have hu_sub : (⟨u', hu'⟩ : Module.End.eigenspace Hh (-((k + 2 : ℕ) : K))) = u := by
    apply e.injective
    apply Subtype.ext
    rw [he, he]
    rw [map_sub] at hdiff
    exact sub_eq_zero.mp hdiff
  have hu_val : u' = (u : V) := congrArg Subtype.val hu_sub
  have hp_val : p' = v - L (u : V) := by
    rw [← hsum, hu_val, add_sub_cancel_right]
  ext
  · exact hp_val
  · exact hu_val

/-- The one-step Lefschetz decomposition as an explicit `K`-linear equivalence
`(primitiveSpace Hh L k × E(-(k+2))) ≃ₗ[K] E(-k)`. -/
noncomputable def lefschetz_step_equiv [CharZero K] [FiniteDimensional K V]
    (hHL : ∀ v, Hh (L v) - L (Hh v) = (2 : K) • L v)
    (hHLam : ∀ v, Hh (Lam v) - Lam (Hh v) = -((2 : K) • Lam v))
    (hLLam : ∀ v, L (Lam v) - Lam (L v) = Hh v)
    (k : ℕ) :
    (primitiveSpace Hh L k × Module.End.eigenspace Hh (-((k + 2 : ℕ) : K))) ≃ₗ[K]
      Module.End.eigenspace Hh (-(k : K)) := by
  let f : primitiveSpace Hh L k × Module.End.eigenspace Hh (-((k + 2 : ℕ) : K)) →ₗ[K]
      Module.End.eigenspace Hh (-(k : K)) :=
    { toFun := fun pu => ⟨(pu.1 : V) + L (pu.2 : V),
        Submodule.add_mem _ pu.1.2.1 (L_maps_neg_weight Hh L hHL k pu.2.2)⟩
      map_add' := fun x y => by ext; simp [map_add]; abel
      map_smul' := fun c x => by ext; simp [map_smul] }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    have hv : (x.1 : V) + L (x.2 : V) = (y.1 : V) + L (y.2 : V) := congrArg Subtype.val hxy
    have huniq := lefschetz_step_exists_unique Hh L Lam hHL hHLam hLLam k
      (Submodule.add_mem _ y.1.2.1 (L_maps_neg_weight Hh L hHL k y.2.2))
    exact huniq.unique hv rfl
  · intro v
    obtain ⟨pu, hpu, _⟩ := lefschetz_step_exists_unique Hh L Lam hHL hHLam hLLam k v.2
    exact ⟨pu, Subtype.ext hpu⟩

/-- In finite dimension, there is a uniform bound `M : ℕ` above which every negative integer
weight space `E(-m)` (`m ≥ M`) is zero. -/
theorem exists_neg_weight_vanishing [CharZero K] [FiniteDimensional K V] :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → Module.End.eigenspace Hh (-(m : K)) = ⊥ := by
  classical
  have hfin : Set.Finite {m : ℕ | Module.End.HasEigenvalue Hh (-(m : K))} := by
    refine (Module.End.finite_hasEigenvalue Hh).preimage ?_
    intro a _ b _ h
    exact Nat.cast_injective (neg_inj.mp h)
  refine ⟨hfin.toFinset.sup id + 1, fun m hm => ?_⟩
  by_contra hne
  have heig : Module.End.HasEigenvalue Hh (-(m : K)) := hne
  have hmem : m ∈ hfin.toFinset := hfin.mem_toFinset.mpr heig
  have hle : m ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
  omega

/-- Full iterated Lefschetz Primitive Decomposition on negative weight spaces `E(-k)`:
for any bound `R` with `E(-(k + 2R)) = ⊥`, every `v ∈ E(-k)` decomposes uniquely as
`v = ∑ r : Fin R, (L ^ r) (p r)` with `p r ∈ primitiveSpace Hh L (k + 2 * r)`. -/
theorem lefschetz_primitive_decomposition_neg_of_bound [CharZero K] [FiniteDimensional K V]
    (hHL : ∀ v, Hh (L v) - L (Hh v) = (2 : K) • L v)
    (hHLam : ∀ v, Hh (Lam v) - Lam (Hh v) = -((2 : K) • Lam v))
    (hLLam : ∀ v, L (Lam v) - Lam (L v) = Hh v) :
    ∀ R k : ℕ, Module.End.eigenspace Hh (-((k + 2 * R : ℕ) : K)) = ⊥ →
    ∀ v ∈ Module.End.eigenspace Hh (-(k : K)),
      ∃! p : Fin R → V,
        (∀ r : Fin R, p r ∈ primitiveSpace Hh L (k + 2 * r.val)) ∧
        v = ∑ r : Fin R, (L ^ r.val) (p r) := by
  intro R
  induction R with
  | zero =>
    intro k hbot v hv
    simp only [mul_zero, add_zero] at hbot
    have hv0 : v = 0 := by rw [hbot] at hv; exact hv
    refine ⟨Fin.elim0, ⟨fun r => Fin.elim0 r, by simp [hv0]⟩, fun q _ => funext fun r => Fin.elim0 r⟩
  | succ R ih =>
    intro k hbot v hv
    obtain ⟨⟨p0, u⟩, hpu, huniq_step⟩ :=
      lefschetz_step_exists_unique Hh L Lam hHL hHLam hLLam k hv
    have hbot' : Module.End.eigenspace Hh (-(((k + 2) + 2 * R : ℕ) : K)) = ⊥ := by
      have heq : (k + 2) + 2 * R = k + 2 * (R + 1) := by omega
      rw [heq]; exact hbot
    obtain ⟨q, ⟨hq_prim, hq_sum⟩, huniq_tail⟩ := ih (k + 2) hbot' u.1 u.2
    let p : Fin (R + 1) → V := Fin.cases (p0 : V) q
    have hp_prim : ∀ r : Fin (R + 1), p r ∈ primitiveSpace Hh L (k + 2 * r.val) := by
      intro r
      refine Fin.cases ?_ ?_ r
      · simp [p]
      · intro j
        have heq : k + 2 * (j.val + 1) = (k + 2) + 2 * j.val := by omega
        simpa [p, heq] using hq_prim j
    have hp_sum : v = ∑ r : Fin (R + 1), (L ^ r.val) (p r) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Module.End.one_apply, p, Fin.cases_zero, Fin.cases_succ,
        Fin.val_succ]
      have htail : ∑ r : Fin R, (L ^ (r.val + 1)) (q r) = L (∑ r : Fin R, (L ^ r.val) (q r)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pow_succ', Module.End.mul_apply]
      rw [htail, ← hq_sum, hpu]
    refine ⟨p, ⟨hp_prim, hp_sum⟩, ?_⟩
    rintro p' ⟨hp'_prim, hp'_sum⟩
    have hp'0_mem : p' 0 ∈ primitiveSpace Hh L k := by simpa using hp'_prim 0
    let q' : Fin R → V := fun r => p' r.succ
    have hq'_prim : ∀ r : Fin R, q' r ∈ primitiveSpace Hh L ((k + 2) + 2 * r.val) := by
      intro r
      have heq : (k + 2) + 2 * r.val = k + 2 * (r.val + 1) := by omega
      rw [heq]; exact hp'_prim r.succ
    have hq'_mem : ∑ r : Fin R, (L ^ r.val) (q' r) ∈ Module.End.eigenspace Hh (-((k + 2 : ℕ) : K)) := by
      refine Submodule.sum_mem _ fun r _ => ?_
      rw [Module.End.mem_eigenspace_iff]
      have hqr : Hh (q' r) = (-(((k + 2) + 2 * r.val : ℕ) : K)) • q' r :=
        Module.End.mem_eigenspace_iff.mp (hq'_prim r).1
      rw [weight_shift_L Hh L hHL hqr r.val]
      congr 1; push_cast; ring
    have hp'_step : p' 0 + L (∑ r : Fin R, (L ^ r.val) (q' r)) = v := by
      rw [hp'_sum, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Module.End.one_apply, Fin.val_succ, q']
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_succ', Module.End.mul_apply]
    have hstep_eq : ((⟨p' 0, hp'0_mem⟩ : primitiveSpace Hh L k),
        (⟨∑ r : Fin R, (L ^ r.val) (q' r), hq'_mem⟩ :
          Module.End.eigenspace Hh (-((k + 2 : ℕ) : K)))) = (p0, u) :=
      huniq_step _ hp'_step
    have hp0_eq : p' 0 = (p0 : V) := congrArg (fun x => (x.1 : V)) hstep_eq
    have hu_eq : ∑ r : Fin R, (L ^ r.val) (q' r) = (u : V) :=
      congrArg (fun x => (x.2 : V)) hstep_eq
    have hq_eq : q' = q := huniq_tail q' ⟨hq'_prim, hu_eq.symm⟩
    funext r
    refine Fin.cases ?_ ?_ r
    · simpa [p] using hp0_eq
    · intro j
      simpa [p, q'] using congrFun hq_eq j

/-- Full Lefschetz Primitive Decomposition on negative weight spaces `E(-k)` (with an
automatically chosen uniform finite bound `R`). -/
theorem lefschetz_primitive_decomposition_neg [CharZero K] [FiniteDimensional K V]
    (hHL : ∀ v, Hh (L v) - L (Hh v) = (2 : K) • L v)
    (hHLam : ∀ v, Hh (Lam v) - Lam (Hh v) = -((2 : K) • Lam v))
    (hLLam : ∀ v, L (Lam v) - Lam (L v) = Hh v) :
    ∃ R : ℕ, ∀ k : ℕ, ∀ v ∈ Module.End.eigenspace Hh (-(k : K)),
      ∃! p : Fin R → V,
        (∀ r : Fin R, p r ∈ primitiveSpace Hh L (k + 2 * r.val)) ∧
        v = ∑ r : Fin R, (L ^ r.val) (p r) := by
  obtain ⟨M, hM⟩ := exists_neg_weight_vanishing Hh
  exact ⟨M, fun k v hv =>
    lefschetz_primitive_decomposition_neg_of_bound Hh L Lam hHL hHLam hLLam M k
      (hM (k + 2 * M) (by omega)) v hv⟩

/-- Full Lefschetz Primitive Decomposition on positive weight spaces `E(k)`:
every `w ∈ E(k)` decomposes uniquely as `w = ∑ r : Fin R, (L ^ (k + r)) (p r)`
with `p r ∈ primitiveSpace Hh L (k + 2 * r)`. -/
theorem lefschetz_primitive_decomposition_pos [CharZero K] [FiniteDimensional K V]
    (hHL : ∀ v, Hh (L v) - L (Hh v) = (2 : K) • L v)
    (hHLam : ∀ v, Hh (Lam v) - Lam (Hh v) = -((2 : K) • Lam v))
    (hLLam : ∀ v, L (Lam v) - Lam (L v) = Hh v) :
    ∃ R : ℕ, ∀ k : ℕ, ∀ w ∈ Module.End.eigenspace Hh (k : K),
      ∃! p : Fin R → V,
        (∀ r : Fin R, p r ∈ primitiveSpace Hh L (k + 2 * r.val)) ∧
        w = ∑ r : Fin R, (L ^ (k + r.val)) (p r) := by
  obtain ⟨R, hR⟩ := lefschetz_primitive_decomposition_neg Hh L Lam hHL hHLam hLLam
  refine ⟨R, fun k w hw => ?_⟩
  obtain ⟨e, he⟩ := hard_lefschetz_of_sl2 Hh L Lam hHL hHLam hLLam k
  let v := e.symm ⟨w, hw⟩
  have hv_eq : (L ^ k) (v : V) = w := by
    have h1 := he v
    have h2 : e v = ⟨w, hw⟩ := e.apply_symm_apply _
    rw [h2] at h1
    exact h1.symm
  obtain ⟨p, ⟨hp_prim, hp_sum⟩, huniq⟩ := hR k v.1 v.2
  have hw_sum : w = ∑ r : Fin R, (L ^ (k + r.val)) (p r) := by
    rw [← hv_eq, hp_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pow_add, Module.End.mul_apply]
  refine ⟨p, ⟨hp_prim, hw_sum⟩, ?_⟩
  rintro q ⟨hq_prim, hq_sum⟩
  apply huniq q
  refine ⟨hq_prim, ?_⟩
  have hq_mem : ∑ r : Fin R, (L ^ r.val) (q r) ∈ Module.End.eigenspace Hh (-(k : K)) := by
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [Module.End.mem_eigenspace_iff]
    have hqr : Hh (q r) = (-((k + 2 * r.val : ℕ) : K)) • q r :=
      Module.End.mem_eigenspace_iff.mp (hq_prim r).1
    rw [weight_shift_L Hh L hHL hqr r.val]
    congr 1; push_cast; ring
  have hL_eq : (L ^ k) (∑ r : Fin R, (L ^ r.val) (q r)) = (L ^ k) (v : V) := by
    rw [hv_eq, hq_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pow_add, Module.End.mul_apply]
  have hsub : (⟨∑ r : Fin R, (L ^ r.val) (q r), hq_mem⟩ :
      Module.End.eigenspace Hh (-(k : K))) = v := by
    apply e.injective
    apply Subtype.ext
    rw [he, he]
    exact hL_eq
  exact (congrArg Subtype.val hsub).symm

end SL2Primitive

section GradedReduction

open Hodge.Interface

/-- A `GradedCycleData` equipped with a compatible finite-dimensional `sl₂` Lefschetz action
on a total cohomology space `V` whose inverse Hard Lefschetz isomorphisms preserve `hdg`. -/
structure GradedSL2Data {X : SmoothComplexProj} (C : GradedCycleData X) where
  V : Type
  [addV : AddCommGroup V]
  [modV : Module ℚ V]
  [finV : FiniteDimensional ℚ V]
  Hh : Module.End ℚ V
  L : Module.End ℚ V
  Lam : Module.End ℚ V
  hHL : ∀ v, Hh (L v) - L (Hh v) = (2 : ℚ) • L v
  hHLam : ∀ v, Hh (Lam v) - Lam (Hh v) = -((2 : ℚ) • Lam v)
  hLLam : ∀ v, L (Lam v) - Lam (L v) = Hh v
  /-- Embedding of graded piece `H2k k` into `V`. -/
  emb : ∀ k, C.H2k k →ₗ[ℚ] V
  emb_inj : ∀ k, Function.Injective (emb k)
  /-- `emb k` lands in the `(2k - dim)`-eigenspace of `Hh`. -/
  emb_weight : ∀ k, k ≤ X.dim → ∀ x : C.H2k k,
    Hh (emb k x) = (2 * (k : ℚ) - (X.dim : ℚ)) • emb k x
  /-- `emb` intertwines `L_H` with `L`. -/
  emb_L : ∀ k (x : C.H2k k), emb (k + 1) (C.L_H k x) = L (emb k x)
  /-- Every vector in the `(2k - dim)`-eigenspace of `Hh` (`k ≤ dim`) comes from `H2k k`. -/
  emb_surj : ∀ k, k ≤ X.dim → ∀ v : V,
    Hh v = (2 * (k : ℚ) - (X.dim : ℚ)) • v → ∃ x : C.H2k k, emb k x = v
  /-- Inverse Hard Lefschetz preserves `hdg` (the natural extension of `C.lefschetz_inv_le_one`
  to all degrees `2j ≤ dim`). -/
  hard_lefschetz_inv_hdg : ∀ j (_ : 2 * j ≤ X.dim) (γ : C.H2k (X.dim - j)),
    γ ∈ C.hdg (X.dim - j) →
    ∃ α ∈ C.hdg j, (by omega : j + (X.dim - 2 * j) = X.dim - j) ▸
      iterL C.H2k C.L_H j (X.dim - 2 * j) α = γ

attribute [instance] GradedSL2Data.addV GradedSL2Data.modV GradedSL2Data.finV

/-- Iterated `emb` intertwines `iterL` with `L^m`. -/
theorem GradedSL2Data.emb_iterL {X : SmoothComplexProj} {C : GradedCycleData X}
    (S : GradedSL2Data C) (k m : ℕ) (x : C.H2k k) :
    S.emb (k + m) (iterL C.H2k C.L_H k m x) = (S.L ^ m) (S.emb k x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show S.emb (k + m + 1) (C.L_H (k + m) (iterL C.H2k C.L_H k m x)) = (S.L ^ (m + 1)) (S.emb k x)
    rw [S.emb_L, ih, pow_succ', Module.End.mul_apply]

/-- Iterated `L_H` preserves `hdg`. -/
theorem iterL_preserves_hdg {X : SmoothComplexProj} (C : GradedCycleData X) (k m : ℕ)
    (x : C.H2k k) (hx : x ∈ C.hdg k) :
    iterL C.H2k C.L_H k m x ∈ C.hdg (k + m) := by
  induction m with
  | zero => exact hx
  | succ m ih => exact C.L_preserves_hdg (k + m) _ ih

/-- A class `x ∈ H2k k` (`2k ≤ dim`) is primitive if `Lam (emb k x) = 0`
(equivalently `L^{dim - 2k + 1} (emb k x) = 0`). -/
def IsPrimitiveClass {X : SmoothComplexProj} {C : GradedCycleData X}
    (S : GradedSL2Data C) (k : ℕ) (x : C.H2k k) : Prop :=
  2 * k ≤ X.dim ∧ S.Lam (S.emb k x) = 0

/-- Helper: transport of `emb` along degree equality. -/
private theorem emb_transport {X : SmoothComplexProj} {C : GradedCycleData X}
    (S : GradedSL2Data C) {a b : ℕ} (h : a = b) (x : C.H2k a) :
    S.emb b (h ▸ x) = S.emb a x := by
  subst h; rfl

/-- Helper: transport of `cl` along degree equality. -/
private theorem cl_transport_eq {X : SmoothComplexProj} (C : GradedCycleData X) {a b : ℕ}
    (h : a = b) (z : C.CH a) : C.cl b (h ▸ z) = h ▸ C.cl a z := by
  subst h; rfl

/-- Helper: transport of `hdg` membership along degree equality. -/
private theorem mem_hdg_transport {X : SmoothComplexProj} (C : GradedCycleData X) {a b : ℕ}
    (h : a = b) (x : C.H2k a) (hx : x ∈ C.hdg a) : (h ▸ x) ∈ C.hdg b := by
  subst h; exact hx

/-- Helper: transport composition. -/
private theorem eqRec_trans_H2k {X : SmoothComplexProj} (C : GradedCycleData X) {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : C.H2k a) :
    h2 ▸ (h1 ▸ x) = (h1.trans h2) ▸ x := by
  subst h1; subst h2; rfl

/-- **Hodge reduces to primitive classes (unconditional from `sl₂`)**:
On a `GradedCycleData` with a compatible `sl₂` Lefschetz action (`GradedSL2Data`), if every
primitive Hodge class in degrees `2k ≤ dim` lies in the image of `cl`, then every Hodge class
in every degree `k ≤ dim` lies in the image of `cl`. -/
theorem hodge_reduces_to_primitive_of_sl2 {X : SmoothComplexProj} {C : GradedCycleData X}
    (S : GradedSL2Data C)
    (hprim : ∀ k (x : C.H2k k), x ∈ C.hdg k → IsPrimitiveClass S k x →
      ∃ z : C.CH k, C.cl k z = x) :
    ∀ k, k ≤ X.dim → ∀ γ : C.H2k k, γ ∈ C.hdg k → ∃ z : C.CH k, C.cl k z = γ := by
  have hlow : ∀ k, 2 * k ≤ X.dim → ∀ γ : C.H2k k, γ ∈ C.hdg k → ∃ z : C.CH k, C.cl k z = γ := by
    intro k
    induction k with
    | zero =>
      intro _ γ hγ
      exact C.hodge_deg0 γ hγ
    | succ k ih =>
      intro hk2 γ hγ
      have hk_le : k + 1 ≤ X.dim := by omega
      have h2k : 2 * k ≤ X.dim := by omega
      have hdeg_eq : (k + 1) + (X.dim - 2 * (k + 1) + 1) = X.dim - k := by omega
      let target : C.H2k (X.dim - k) :=
        hdeg_eq ▸ iterL C.H2k C.L_H (k + 1) (X.dim - 2 * (k + 1) + 1) γ
      have htarget_hdg : target ∈ C.hdg (X.dim - k) :=
        mem_hdg_transport C hdeg_eq _ (iterL_preserves_hdg C (k + 1) (X.dim - 2 * (k + 1) + 1) γ hγ)
      obtain ⟨u, hu_hdg, hu_eq⟩ := S.hard_lefschetz_inv_hdg k h2k target htarget_hdg
      let p : C.H2k (k + 1) := γ - C.L_H k u
      have hp_hdg : p ∈ C.hdg (k + 1) :=
        Submodule.sub_mem _ hγ (C.L_preserves_hdg k u hu_hdg)
      have hp_weight : S.Hh (S.emb (k + 1) p) = (-((X.dim - 2 * (k + 1) : ℕ) : ℚ)) • S.emb (k + 1) p := by
        rw [S.emb_weight (k + 1) hk_le p]
        congr 1
        have hcast : ((X.dim - 2 * (k + 1) : ℕ) : ℚ) = (X.dim : ℚ) - 2 * ((k + 1 : ℕ) : ℚ) := by
          rw [Nat.cast_sub hk2]; push_cast; ring
        rw [hcast]; ring
      have hp_kill : (S.L ^ (X.dim - 2 * (k + 1) + 1)) (S.emb (k + 1) p) = 0 := by
        have h1 : S.emb (X.dim - k) target =
            (S.L ^ (X.dim - 2 * (k + 1) + 1)) (S.emb (k + 1) γ) := by
          dsimp only [target]
          rw [emb_transport S hdeg_eq, S.emb_iterL]
        have h2 : S.emb (X.dim - k) target =
            (S.L ^ (X.dim - 2 * k)) (S.emb k u) := by
          rw [← hu_eq, emb_transport S (by omega : k + (X.dim - 2 * k) = X.dim - k), S.emb_iterL]
        have h3 : (S.L ^ (X.dim - 2 * (k + 1) + 1)) (S.emb (k + 1) (C.L_H k u)) =
            (S.L ^ (X.dim - 2 * k)) (S.emb k u) := by
          rw [S.emb_L, ← Module.End.mul_apply, ← pow_succ]
          congr 2; omega
        dsimp only [p]
        rw [map_sub, map_sub, ← h1, h3, ← h2, sub_self]
      have hp_prim : IsPrimitiveClass S (k + 1) p := by
        refine ⟨hk2, ?_⟩
        exact (mem_primitiveSpace_iff_ker_Lam S.Hh S.L S.Lam S.hHL S.hHLam S.hLLam hp_weight).mp
          ((mem_primitiveSpace_iff S.Hh S.L).mpr ⟨hp_weight, hp_kill⟩)
      obtain ⟨zu, hzu⟩ := ih h2k u hu_hdg
      obtain ⟨zp, hzp⟩ := hprim (k + 1) p hp_hdg hp_prim
      refine ⟨zp + C.L_CH k zu, ?_⟩
      rw [map_add, hzp, C.cl_comm_L, hzu]
      dsimp only [p]
      abel
  intro k hk γ hγ
  by_cases h2k : 2 * k ≤ X.dim
  · exact hlow k h2k γ hγ
  · let j := X.dim - k
    have hj2 : 2 * j ≤ X.dim := by omega
    have hj_dual : X.dim - j = k := by omega
    have hγ' : (hj_dual.symm ▸ γ : C.H2k (X.dim - j)) ∈ C.hdg (X.dim - j) :=
      mem_hdg_transport C hj_dual.symm γ hγ
    obtain ⟨α, hα_hdg, hα_eq⟩ := S.hard_lefschetz_inv_hdg j hj2 (hj_dual.symm ▸ γ) hγ'
    obtain ⟨w, hw⟩ := hlow j hj2 α hα_hdg
    have hsum : j + (X.dim - 2 * j) = k := by omega
    refine ⟨hsum ▸ iterLCH C.CH C.L_CH j (X.dim - 2 * j) w, ?_⟩
    rw [cl_transport_eq C hsum, cl_comm_iterL C.L_H C.L_CH C.cl C.cl_comm_L, hw]
    have h1 := congrArg (fun x => hj_dual ▸ x) hα_eq
    dsimp only at h1
    rw [eqRec_trans_H2k C (by omega : j + (X.dim - 2 * j) = X.dim - j) hj_dual,
        eqRec_trans_H2k C hj_dual.symm hj_dual] at h1
    exact h1

end GradedReduction

end HodgeFrontier.LefschetzDecomposition
