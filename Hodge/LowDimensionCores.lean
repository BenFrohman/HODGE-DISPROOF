/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# What Lean proves towards the three named hypotheses of the low-dimension lemma

`Hodge.HardLefschetz.low_dimension_is_not_a_counterexample_host` takes three named hypotheses:
Hodge in degree 0, Lefschetz (1,1), and hard Lefschetz in high degrees. None of them can even be
stated for actual varieties with Mathlib, which has no Chow groups and no cycle class map. This
file proves the parts that Mathlib can state, at full strength:

* `locallyConstant_eq_sum_components` (degree 0, topological part): on a compact, locally
  connected space, every locally constant `ℚ`-valued function (a class in `H^0(X, ℚ)`) is the
  `ℚ`-combination, with its own values as coefficients, of the indicator functions of finitely
  many distinct connected components (the fundamental classes of the components).
* `exp_surjective_on_nonvanishing_germs` (Lefschetz (1,1), first input): the exponential sheaf
  sequence `0 → ℤ → 𝒪 → 𝒪^* → 0` is exact at `𝒪^*` on germs: every holomorphic germ that does not
  vanish at the point is `exp` of a holomorphic germ.
* `hard_lefschetz_of_sl2` (hard Lefschetz, linear-algebra part): for an `sl₂`-triple `(Hh, L, Lam)` on
  a finite-dimensional space in characteristic `0`, `L^k` maps the `(-k)`-eigenspace of `Hh`
  isomorphically onto the `k`-eigenspace.

The identification of `H^0` with locally constant functions, the cycle class of a component, the
long exact cohomology sequence, the Hodge decomposition and hard Lefschetz remain missing.
-/

namespace Hodge
namespace LowDimensionCores

open scoped BigOperators

/-- Degree 0, topological part. On a compact, locally connected space `X` (a compact complex
manifold is one), every locally constant `f : X → ℚ` equals `∑_{y ∈ s} f(y) · 1_{C(y)}` (with `1_C` the indicator function of `C`), where `s` is a
finite set of points lying in pairwise distinct connected components `C(y)` that cover `X`. -/
theorem locallyConstant_eq_sum_components {X : Type} [TopologicalSpace X] [CompactSpace X]
    [LocallyConnectedSpace X] (f : LocallyConstant X ℚ) :
    ∃ s : Finset X,
      (∀ x, ∃ y ∈ s, x ∈ connectedComponent y) ∧
      (∀ y ∈ s, ∀ y' ∈ s, connectedComponent y = connectedComponent y' → y = y') ∧
      ∀ x, f x = ∑ y ∈ s, f y * (connectedComponent y).indicator (fun _ => (1 : ℚ)) x := by
  classical
  -- a canonical representative of each component
  let rep : X → X := fun x => Quotient.out (show ConnectedComponents X from (x : ConnectedComponents X))
  have rep_comp : ∀ x, connectedComponent (rep x) = connectedComponent x := by
    intro x
    have h : ((rep x : X) : ConnectedComponents X) = (x : ConnectedComponents X) :=
      Quotient.out_eq _
    exact ConnectedComponents.coe_eq_coe.mp h
  have rep_eq : ∀ x x', connectedComponent x = connectedComponent x' → rep x = rep x' := by
    intro x x' h
    have : (x : ConnectedComponents X) = (x' : ConnectedComponents X) :=
      ConnectedComponents.coe_eq_coe.mpr h
    simp only [rep, this]
  -- finitely many components cover `X`
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X => connectedComponent x)
    (fun _ => isOpen_connectedComponent) (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_connectedComponent⟩)
  have cover : ∀ x, x ∈ connectedComponent (rep x) := by
    intro x; rw [rep_comp]; exact mem_connectedComponent
  refine ⟨t.image rep, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    refine ⟨rep y, Finset.mem_image_of_mem rep hy, ?_⟩
    rw [rep_comp]; exact hxy
  · intro y hy y' hy' h
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy'
    rw [rep_comp, rep_comp] at h
    exact rep_eq a b h
  · intro x
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    have hrx : rep x = rep y := rep_eq x y (connectedComponent_eq_iff_mem.mpr hxy)
    have hmem : rep x ∈ t.image rep := hrx ▸ Finset.mem_image_of_mem rep hy
    rw [Finset.sum_eq_single (rep x)]
    · rw [Set.indicator_of_mem (cover x), mul_one]
      exact f.apply_eq_of_isPreconnected isPreconnected_connectedComponent (cover x)
        mem_connectedComponent
    · intro b hb hne
      rw [Set.indicator_of_notMem, mul_zero]
      intro hxb
      apply hne
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
      have h1 : connectedComponent x = connectedComponent (rep a) := connectedComponent_eq_iff_mem.mpr hxb
      rw [rep_comp] at h1
      exact (rep_eq x a h1).symm
    · intro h; exact absurd hmem h

/-- Lefschetz (1,1), first input: exactness of the exponential sheaf sequence at `𝒪^*`, on germs.
For every normed complex space `E`, every function `g : E → ℂ` analytic at `z₀` with `g z₀ ≠ 0` is,
near `z₀`, the exponential of a function analytic at `z₀`. -/
theorem exp_surjective_on_nonvanishing_germs {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {z₀ : E} (hg : AnalyticAt ℂ g z₀) (h0 : g z₀ ≠ 0) :
    ∃ h : E → ℂ, AnalyticAt ℂ h z₀ ∧ ∀ᶠ z in nhds z₀, Complex.exp (h z) = g z := by
  set a := g z₀
  have hq : AnalyticAt ℂ (fun z => g z / a) z₀ := hg.div analyticAt_const h0
  have hm : (fun z => g z / a) z₀ ∈ Complex.slitPlane := by
    simp only [a, div_self h0]; exact Complex.one_mem_slitPlane
  refine ⟨fun z => Complex.log (g z / a) + Complex.log a, (hq.clog hm).add analyticAt_const, ?_⟩
  filter_upwards [hg.continuousAt.eventually_ne h0] with z hz
  rw [Complex.exp_add, Complex.exp_log (div_ne_zero hz h0), Complex.exp_log h0]
  field_simp

open Module

variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (Hh L Lam : V →ₗ[K] V)

/-- `L` raises the `Hh`-weight by `2`: `L^j` maps the `μ`-eigenvectors to `(μ + 2j)`-eigenvectors. -/
theorem weight_shift_L (hHL : ∀ v, Hh (L v) - L (Hh v) = (2 : K) • L v) {μ : K} {v : V}
    (hv : Hh v = μ • v) (j : ℕ) : Hh ((L ^ j) v) = (μ + 2 * j) • (L ^ j) v := by
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    have h := hHL ((L ^ j) v)
    rw [ih, map_smul] at h
    rw [sub_eq_iff_eq_add] at h
    rw [h, ← add_smul]; push_cast; ring_nf

omit [CharZero K] in
/-- `Lam` lowers the `Hh`-weight by `2`. -/
theorem weight_shift_Lam (hHLam : ∀ v, Hh (Lam v) - Lam (Hh v) = -((2 : K) • Lam v)) {μ : K} {v : V}
    (hv : Hh v = μ • v) : Hh (Lam v) = (μ - 2) • Lam v := by
  have h := hHLam v
  rw [hv, map_smul, sub_eq_iff_eq_add] at h
  rw [h, sub_smul, neg_add_eq_sub]

/-- On a `μ`-eigenvector: `Lam L^{j+1} = L^{j+1} Lam - (j+1)(μ+j) L^j`. -/
theorem Lam_L_pow_commutator (hHL : ∀ v, Hh (L v) - L (Hh v) = (2 : K) • L v)
    (hLLam : ∀ v, L (Lam v) - Lam (L v) = Hh v) {μ : K} {v : V} (hv : Hh v = μ • v) (j : ℕ) :
    Lam ((L ^ (j + 1)) v) = (L ^ (j + 1)) (Lam v) - (((j : K) + 1) * (μ + j)) • (L ^ j) v := by
  induction j with
  | zero =>
    have h := hLLam v
    simp only [zero_add, pow_one, pow_zero, Nat.cast_zero, Module.End.one_apply] at h ⊢
    rw [hv] at h
    linear_combination (norm := module) -h
  | succ j ih =>
    have h := hLLam ((L ^ (j + 1)) v)
    rw [weight_shift_L Hh L hHL hv (j + 1)] at h
    have e1 : (L ^ (j + 1 + 1)) v = L ((L ^ (j + 1)) v) := by
      rw [pow_succ' L (j + 1), Module.End.mul_apply]
    have e2 : (L ^ (j + 1 + 1)) (Lam v) = L ((L ^ (j + 1)) (Lam v)) := by
      rw [pow_succ' L (j + 1), Module.End.mul_apply]
    have e3 : L ((L ^ j) v) = (L ^ (j + 1)) v := by rw [pow_succ', Module.End.mul_apply]
    rw [ih, map_sub, map_smul, e3] at h
    rw [e1, e2]
    push_cast at h ⊢
    linear_combination (norm := module) -h

/-- `Lam^t` maps `μ`-eigenvectors to `(μ - 2t)`-eigenvectors. -/
theorem weight_shift_Lam_pow (hHLam : ∀ v, Hh (Lam v) - Lam (Hh v) = -((2 : K) • Lam v)) {μ : K} {v : V}
    (hv : Hh v = μ • v) (t : ℕ) : Hh ((Lam ^ t) v) = (μ - 2 * t) • (Lam ^ t) v := by
  induction t with
  | zero => simpa using hv
  | succ t ih =>
    rw [pow_succ', Module.End.mul_apply, weight_shift_Lam Hh Lam hHLam ih]
    push_cast; ring_nf

/-- In finite dimension `Hh` has finitely many eigenvalues, so `Lam^t` kills every eigenvector for some `t`. -/
theorem Lam_pow_eventually_zero [FiniteDimensional K V]
    (hHLam : ∀ v, Hh (Lam v) - Lam (Hh v) = -((2 : K) • Lam v)) {μ : K} {v : V}
    (hv : Hh v = μ • v) : ∃ t : ℕ, (Lam ^ t) v = 0 := by
  by_contra hcon
  push_neg at hcon
  have hsub : Set.range (fun t : ℕ => μ - 2 * (t : K)) ⊆ {ν | Module.End.HasEigenvalue Hh ν} := by
    rintro _ ⟨t, rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (weight_shift_Lam_pow Hh Lam hHLam hv t), hcon t⟩
  have hinj : Function.Injective (fun t : ℕ => μ - 2 * (t : K)) := by
    intro a b h
    have : (2 : K) * a = 2 * b := by simpa using h
    exact_mod_cast mul_left_cancel₀ two_ne_zero this
  exact (Set.infinite_range_of_injective hinj) ((Module.End.finite_hasEigenvalue Hh).subset hsub)

/-- If `Hh v = -k v`, `Lam^t v = 0` and `L^j v = 0` with `j ≤ k`, then `v = 0`. -/
theorem L_pow_injective_on_weight (hHL : ∀ v, Hh (L v) - L (Hh v) = (2 : K) • L v)
    (hHLam : ∀ v, Hh (Lam v) - Lam (Hh v) = -((2 : K) • Lam v))
    (hLLam : ∀ v, L (Lam v) - Lam (L v) = Hh v) :
    ∀ t k : ℕ, ∀ v, Hh v = (-(k : K)) • v → (Lam ^ t) v = 0 → ∀ j ≤ k, (L ^ j) v = 0 → v = 0 := by
  intro t
  induction t with
  | zero => intro k v _ ht _ _ _; simpa using ht
  | succ t iht =>
    intro k v hv ht j
    induction j with
    | zero => intro _ h; simpa using h
    | succ j ihj =>
      intro hj hL
      have hu : Hh (Lam v) = (-((k + 2 : ℕ) : K)) • Lam v := by
        rw [weight_shift_Lam Hh Lam hHLam hv]; push_cast; ring_nf
      have hut : (Lam ^ t) (Lam v) = 0 := by rw [← Module.End.mul_apply, ← pow_succ]; exact ht
      have hc := Lam_L_pow_commutator Hh L Lam hHL hLLam hv j
      rw [hL, map_zero] at hc
      -- L^{j+1} (Lam v) = c • L^j v
      have h1 : (L ^ (j + 1)) (Lam v) = (((j : K) + 1) * (-(k : K) + j)) • (L ^ j) v := by
        rw [eq_comm, sub_eq_zero] at hc; exact hc
      have h2 : (L ^ (j + 2)) (Lam v) = 0 := by
        rw [pow_succ', Module.End.mul_apply, h1, map_smul, ← Module.End.mul_apply, ← pow_succ',
          hL, smul_zero]
      have hu0 : Lam v = 0 := iht (k + 2) (Lam v) hu hut (j + 2) (by omega) h2
      rw [hu0, map_zero, eq_comm] at h1
      have hcne : ((j : K) + 1) * (-(k : K) + j) ≠ 0 := by
        refine mul_ne_zero (Nat.cast_add_one_ne_zero j) ?_
        intro h
        have : (j : K) = k := by linear_combination h
        exact absurd (Nat.cast_injective this) (by omega)
      exact ihj (by omega) ((smul_eq_zero.mp h1).resolve_left hcne)

/-- Hard Lefschetz, linear-algebra part (the `sl₂` theorem). Let `K` be a field of characteristic
`0`, `V` a finite-dimensional `K`-space and `Hh, L, Lam` endomorphisms with `[Hh, L] = 2L`,
`[Hh, Lam] = -2 Lam` and `[L, Lam] = Hh`. Then for every `k`, `L^k` is an isomorphism from the
`(-k)`-eigenspace of `Hh` onto its `k`-eigenspace. On the cohomology of a compact Kähler manifold of
dimension `n`, with `Hh = (m - n)` on `H^m`, `L` the Kähler class and `Lam` its adjoint, this is
`L^{n-m} : H^m ≃ H^{2n-m}`; that those operators satisfy these relations (the Kähler identities on
harmonic forms) is NOT proved here and is not in Mathlib. -/
theorem hard_lefschetz_of_sl2 [FiniteDimensional K V]
    (hHL : ∀ v, Hh (L v) - L (Hh v) = (2 : K) • L v)
    (hHLam : ∀ v, Hh (Lam v) - Lam (Hh v) = -((2 : K) • Lam v))
    (hLLam : ∀ v, L (Lam v) - Lam (L v) = Hh v) (k : ℕ) :
    ∃ e : Module.End.eigenspace Hh (-(k : K)) ≃ₗ[K] Module.End.eigenspace Hh (k : K),
      ∀ v, (e v : V) = (L ^ k) v := by
  -- the swapped triple `(-Hh, Lam, L)` satisfies the same relations
  have sHL : ∀ v, (-Hh) (Lam v) - Lam ((-Hh) v) = (2 : K) • Lam v := by
    intro v; have := hHLam v; simp only [LinearMap.neg_apply, map_neg]
    linear_combination (norm := module) -this
  have sHLam : ∀ v, (-Hh) (L v) - L ((-Hh) v) = -((2 : K) • L v) := by
    intro v; have := hHL v; simp only [LinearMap.neg_apply, map_neg]
    linear_combination (norm := module) -this
  have sLLam : ∀ v, Lam (L v) - L (Lam v) = (-Hh) v := by
    intro v; have := hLLam v; simp only [LinearMap.neg_apply]
    linear_combination (norm := module) -this
  have mapsL : ∀ v ∈ Module.End.eigenspace Hh (-(k : K)), (L ^ k) v ∈ Module.End.eigenspace Hh (k : K) := by
    intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [weight_shift_L Hh L hHL hv k]; congr 1; ring
  have mapsLam : ∀ w ∈ Module.End.eigenspace Hh (k : K), (Lam ^ k) w ∈ Module.End.eigenspace Hh (-(k : K)) := by
    intro w hw
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    rw [weight_shift_Lam_pow Hh Lam hHLam hw k]; congr 1; ring
  let f := (L ^ k).restrict mapsL
  let g := (Lam ^ k).restrict mapsLam
  have finj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v, hv⟩ h
    have hv' := Module.End.mem_eigenspace_iff.mp hv
    obtain ⟨t, ht⟩ := Lam_pow_eventually_zero Hh Lam hHLam hv'
    have : (L ^ k) v = 0 := congrArg Subtype.val h
    exact Subtype.ext (L_pow_injective_on_weight Hh L Lam hHL hHLam hLLam t k v hv' ht k le_rfl this)
  have ginj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨w, hw⟩ h
    have hw' : (-Hh) w = (-(k : K)) • w := by
      rw [LinearMap.neg_apply, Module.End.mem_eigenspace_iff.mp hw, neg_smul]
    obtain ⟨t, ht⟩ := Lam_pow_eventually_zero (-Hh) L sHLam hw'
    have : (Lam ^ k) w = 0 := congrArg Subtype.val h
    exact Subtype.ext (L_pow_injective_on_weight (-Hh) Lam L sHL sHLam sLLam t k w hw' ht k le_rfl this)
  have hdim := le_antisymm (LinearMap.finrank_le_finrank_of_injective finj)
    (LinearMap.finrank_le_finrank_of_injective ginj)
  have fbij : Function.Bijective f :=
    ⟨finj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp finj⟩
  exact ⟨LinearEquiv.ofBijective f fbij, fun v => rfl⟩

end LowDimensionCores
end Hodge
