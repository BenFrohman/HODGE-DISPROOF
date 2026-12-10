/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic

/-!
# Hodge.WeilInterface

The graded Weil interface `GradedCycleData`: graded rational "Chow groups" `CH k`, graded
rational "cohomology" `H2k k` (standing for `H^{2k}`), a cycle class map, subspaces `hdg k` of
"Hodge classes", a Lefschetz operator, a trace and a Poincaré pairing, together with four
**assumed structure fields**: `hodge_deg0`, `lefschetz_1_1`, `lefschetz_inv_le_one` and
`hard_lefschetz`. These four fields are hypotheses, not proofs.

Every theorem in this file is a theorem about the `GradedCycleData` interface only:

* `hodge_true_in_dim_le_three`, `low_dim_disproof_isEmpty`: relative to the assumed fields, no
  Hodge class is missed when `dim ≤ 3`;
* `min_counterexample_bounds`: relative to the assumed fields, a missed class needs
  `4 ≤ dim` and `2 ≤ k ≤ dim - 2`;
* `fourfold_codim2_inhabited_under_weil_axioms`, `dim4_codim2_not_forced_by_interface`: a
  non-geometric model (an abstract graded `ℚ`-vector space with Betti numbers `1, 1, 2, 1, 1`,
  not a variety) satisfies every field and misses a class in `dim = 4`, `k = 2`;
* `weil_axioms_sharp_threshold`: the combination; under these interface fields the boundary is
  exactly `dim = 4`.

The host `SmoothComplexProj` here is a record with a topological carrier and a label `dim`;
nothing ties `dim` or the graded spaces to the geometry of the carrier. Nothing here proves or
disproves the Hodge conjecture: the original `ClayDisproofTerm` and the general rational Hodge
conjecture remain open. See `docs/WEIL_INTERFACE.md`.
-/

namespace Hodge.Interface

/-- A `ℚ`-vector space (in `Type`). -/
structure QVecSpace where
  carrier : Type
  [add : AddCommGroup carrier]
  [mod : Module ℚ carrier]

attribute [instance] QVecSpace.add QVecSpace.mod
instance : CoeSort QVecSpace Type := ⟨QVecSpace.carrier⟩

/-- The `m`-fold iterate of a degree-raising family of linear maps. -/
def iterL (H2k : ℕ → QVecSpace) (L_H : ∀ k, H2k k →ₗ[ℚ] H2k (k + 1)) (k : ℕ) :
    (m : ℕ) → H2k k →ₗ[ℚ] H2k (k + m)
  | 0 => LinearMap.id
  | m + 1 => (L_H (k + m)).comp (iterL H2k L_H k m)

/-- The `m`-fold iterate on the cycle side. -/
def iterLCH (CH : ℕ → QVecSpace) (L_CH : ∀ k, CH k →ₗ[ℚ] CH (k + 1)) (k : ℕ) :
    (m : ℕ) → CH k →ₗ[ℚ] CH (k + m)
  | 0 => LinearMap.id
  | m + 1 => (L_CH (k + m)).comp (iterLCH CH L_CH k m)

/-- If the cycle class maps commute with one Lefschetz step, they commute with every iterate. -/
theorem cl_comm_iterL {H2k CH : ℕ → QVecSpace}
    (L_H : ∀ k, H2k k →ₗ[ℚ] H2k (k + 1))
    (L_CH : ∀ k, CH k →ₗ[ℚ] CH (k + 1))
    (cl : ∀ k, CH k →ₗ[ℚ] H2k k)
    (hcomm : ∀ k (z : CH k), cl (k + 1) (L_CH k z) = L_H k (cl k z))
    (k m : ℕ) (z : CH k) :
    cl (k + m) (iterLCH CH L_CH k m z) = iterL H2k L_H k m (cl k z) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show cl (k + m + 1) (L_CH (k + m) (iterLCH CH L_CH k m z)) =
      L_H (k + m) (iterL H2k L_H k m (cl k z))
    rw [hcomm, ih]

/-- A host record: a nonempty compact connected topological carrier and labels. Nothing ties
`dim` to the carrier. -/
structure SmoothComplexProj where
  carrier      : Type
  [top         : TopologicalSpace carrier]
  nonempty     : Nonempty carrier
  compact      : CompactSpace carrier
  connected    : ConnectedSpace carrier
  dim          : ℕ
  name         : String
  presentation : String

attribute [instance] SmoothComplexProj.top
attribute [instance] SmoothComplexProj.nonempty SmoothComplexProj.compact SmoothComplexProj.connected

/-- The graded Weil interface. `hodge_deg0`, `lefschetz_1_1`, `lefschetz_inv_le_one` and
`hard_lefschetz` are **assumed fields** (hypotheses, not proofs). -/
structure GradedCycleData (X : SmoothComplexProj) where
  CH              : ℕ → QVecSpace
  H2k             : ℕ → QVecSpace
  finDimH         : ∀ k, FiniteDimensional ℚ (H2k k)
  hdg             : ∀ k, Submodule ℚ (H2k k)
  cl              : ∀ k, CH k →ₗ[ℚ] H2k k
  cl_isHodge      : ∀ k (z : CH k), cl k z ∈ hdg k
  vanishing_H     : ∀ k, X.dim < k → Subsingleton (H2k k)
  vanishing_CH    : ∀ k, X.dim < k → Subsingleton (CH k)
  fundClass       : CH 0
  cl_fund_ne_zero : cl 0 fundClass ≠ 0
  hyperplane      : CH 1
  L_H             : ∀ k, H2k k →ₗ[ℚ] H2k (k + 1)
  L_CH            : ∀ k, CH k →ₗ[ℚ] CH (k + 1)
  cl_comm_L       : ∀ k (z : CH k), cl (k + 1) (L_CH k z) = L_H k (cl k z)
  L_preserves_hdg : ∀ k (γ : H2k k), γ ∈ hdg k → L_H k γ ∈ hdg (k + 1)
  trace           : H2k X.dim ≃ₗ[ℚ] ℚ
  poincare        : ∀ k (hk : k ≤ X.dim), H2k k →ₗ[ℚ] (H2k (X.dim - k) →ₗ[ℚ] ℚ)
  poincare_nondeg : ∀ k (hk : k ≤ X.dim), Function.Injective (poincare k hk)
  hard_lefschetz : ∀ k (hk : 2 * k ≤ X.dim),
    ∃ (iso : H2k k ≃ₗ[ℚ] H2k (X.dim - k)),
      ∀ γ, (by omega : k + (X.dim - 2 * k) = X.dim - k) ▸
        iterL H2k L_H k (X.dim - 2 * k) γ = iso γ
  lefschetz_inv_le_one : ∀ k (hk1 : k ≤ 1) (hk2 : 2 * k ≤ X.dim) (γ : H2k (X.dim - k)),
    γ ∈ hdg (X.dim - k) →
    ∃ α ∈ hdg k, (by omega : k + (X.dim - 2 * k) = X.dim - k) ▸
      iterL H2k L_H k (X.dim - 2 * k) α = γ
  hodge_deg0    : ∀ γ ∈ hdg 0, ∃ z : CH 0, cl 0 z = γ
  lefschetz_1_1 : ∀ γ ∈ hdg 1, ∃ z : CH 1, cl 1 z = γ

/-- In every `GradedCycleData`, the degree-0 cycle space is nontrivial (its fundamental class
has nonzero cycle class). -/
theorem ch0_nontrivial {X : SmoothComplexProj} (C : GradedCycleData X) :
    Nontrivial (C.CH 0) := by
  refine ⟨⟨C.fundClass, 0, fun h => C.cl_fund_ne_zero ?_⟩⟩
  rw [h, map_zero]

/-- A `GradedCycleData` with a class of `hdg k` outside the range of `cl k`. This is not the
original `ClayDisproofTerm`, and an inhabitant is not a counterexample to the Hodge conjecture. -/
structure GradedClayDisproofTerm where
  X         : SmoothComplexProj
  C         : GradedCycleData X
  k         : ℕ
  hk        : k ≤ X.dim
  γ_Hdg     : C.H2k k
  γ_isHodge : γ_Hdg ∈ C.hdg k
  miss      : ∀ z : C.CH k, C.cl k z = γ_Hdg → False

/-- Transport of a cycle-class value along an equality of degrees. -/
private theorem cl_transport {X : SmoothComplexProj} (C : GradedCycleData X) {a b : ℕ}
    (h : a = b) (x : C.CH a) : C.cl b (h ▸ x) = h ▸ C.cl a x := by
  subst h; rfl

private theorem algebraic_of_hard_lefschetz_pullback
    {X : SmoothComplexProj} (C : GradedCycleData X)
    (k' k : ℕ) (hk'_le1 : k' ≤ 1) (hk'_2n : 2 * k' ≤ X.dim)
    (h_dual : X.dim - k' = k)
    (γ : C.H2k k) (hγ : γ ∈ C.hdg k) :
    ∃ z : C.CH k, C.cl k z = γ := by
  subst h_dual
  obtain ⟨α, hα_hdg, hα_eq⟩ := C.lefschetz_inv_le_one k' hk'_le1 hk'_2n γ hγ
  have hα_alg : ∃ w : C.CH k', C.cl k' w = α := by
    interval_cases k'
    · exact C.hodge_deg0 α hα_hdg
    · exact C.lefschetz_1_1 α hα_hdg
  obtain ⟨w, hw⟩ := hα_alg
  have hm : k' + (X.dim - 2 * k') = X.dim - k' := by omega
  refine ⟨hm ▸ iterLCH C.CH C.L_CH k' (X.dim - 2 * k') w, ?_⟩
  have h_comm := cl_comm_iterL C.L_H C.L_CH C.cl C.cl_comm_L k' (X.dim - 2 * k') w
  rw [hw] at h_comm
  calc
    C.cl (X.dim - k') (hm ▸ iterLCH C.CH C.L_CH k' (X.dim - 2 * k') w)
        = hm ▸ C.cl (k' + (X.dim - 2 * k')) (iterLCH C.CH C.L_CH k' (X.dim - 2 * k') w) := by
          exact cl_transport C hm _
    _ = hm ▸ iterL C.H2k C.L_H k' (X.dim - 2 * k') α := by rw [h_comm]
    _ = γ := hα_eq

/-- **Relative to the interface's assumed fields** (`hodge_deg0`, `lefschetz_1_1`,
`lefschetz_inv_le_one`; these are hypotheses, not proofs): for a `GradedCycleData` on a host with
`dim ≤ 3`, every class in `hdg k` (`k ≤ dim`) is in the range of `cl k`. This is a theorem about
the interface only, not about varieties; it does not prove the Hodge conjecture in dimension
`≤ 3`. -/
theorem hodge_true_in_dim_le_three
    {X : SmoothComplexProj} (C : GradedCycleData X) (hdim : X.dim ≤ 3)
    (k : ℕ) (hk : k ≤ X.dim) (γ : C.H2k k) (hγ : γ ∈ C.hdg k) :
    ∃ z : C.CH k, C.cl k z = γ := by
  have h_cases : k = 0 ∨ k = 1 ∨ (X.dim - 0 = k ∧ 2 * 0 ≤ X.dim) ∨
      (X.dim - 1 = k ∧ 2 * 1 ≤ X.dim) := by omega
  rcases h_cases with rfl | rfl | ⟨hd0, h20⟩ | ⟨hd1, h21⟩
  · exact C.hodge_deg0 γ hγ
  · exact C.lefschetz_1_1 γ hγ
  · exact algebraic_of_hard_lefschetz_pullback C 0 k (by omega) h20 hd0 γ hγ
  · exact algebraic_of_hard_lefschetz_pullback C 1 k (by omega) h21 hd1 γ hγ

/-- Relative to the interface's assumed fields: there is no `GradedClayDisproofTerm` whose host
has `dim ≤ 3`. A statement about the interface only. -/
theorem low_dim_disproof_isEmpty :
    IsEmpty { t : GradedClayDisproofTerm // t.X.dim ≤ 3 } := by
  refine ⟨fun ⟨t, hdim⟩ => ?_⟩
  obtain ⟨z, hz⟩ := hodge_true_in_dim_le_three t.C hdim t.k t.hk t.γ_Hdg t.γ_isHodge
  exact t.miss z hz

/-- Any `GradedClayDisproofTerm` (a Hodge class missed by the cycle class map of a
`GradedCycleData`) has `4 ≤ dim` and `2 ≤ k ≤ dim - 2`. This is relative to the four assumed
structure fields `hodge_deg0`, `lefschetz_1_1`, `lefschetz_inv_le_one` and `hard_lefschetz`
(the last enters only through the interface); it proves nothing about varieties. -/
theorem min_counterexample_bounds (t : GradedClayDisproofTerm) :
    4 ≤ t.X.dim ∧ 2 ≤ t.k ∧ t.k + 2 ≤ t.X.dim := by
  obtain ⟨X, C, k, hk, γ, hγ, miss⟩ := t
  show 4 ≤ X.dim ∧ 2 ≤ k ∧ k + 2 ≤ X.dim
  have key : ¬ (k = 0 ∨ k = 1 ∨ (X.dim - 0 = k ∧ 2 * 0 ≤ X.dim) ∨
      (X.dim - 1 = k ∧ 2 * 1 ≤ X.dim)) := by
    intro h
    rcases h with rfl | rfl | ⟨hd0, h20⟩ | ⟨hd1, h21⟩
    · obtain ⟨z, hz⟩ := C.hodge_deg0 γ hγ
      exact miss z hz
    · obtain ⟨z, hz⟩ := C.lefschetz_1_1 γ hγ
      exact miss z hz
    · obtain ⟨z, hz⟩ := algebraic_of_hard_lefschetz_pullback C 0 k (by omega) h20 hd0 γ hγ
      exact miss z hz
    · obtain ⟨z, hz⟩ := algebraic_of_hard_lefschetz_pullback C 1 k (by omega) h21 hd1 γ hγ
      exact miss z hz
  omega

/-- The zero class of every degree is in the range of the cycle class map (`cl k 0 = 0`).
Design note: the interface has `ℚ`-coefficients (`Module ℚ`), so integral torsion phenomena
(such as the Atiyah–Hirzebruch torsion classes) are invisible to it by design; this lemma is
not a theorem about Atiyah–Hirzebruch. -/
theorem zero_is_algebraic {X : SmoothComplexProj} (C : GradedCycleData X) (k : ℕ) :
    ∃ z : C.CH k, C.cl k z = 0 :=
  ⟨0, map_zero _⟩

/-- The classes `L^k (cl [X])` (powers of the Lefschetz operator applied to the class of the
fundamental cycle) are in the range of the cycle class map. Design note: the interface's
Lefschetz field restricts it to projective-style models; this lemma is not a theorem about
Voisin's non-projective Kähler examples. -/
theorem hyperplane_power_is_algebraic {X : SmoothComplexProj} (C : GradedCycleData X) (k : ℕ) :
    ∃ z : C.CH k, C.cl k z = (Nat.zero_add k ▸ iterL C.H2k C.L_H 0 k (C.cl 0 C.fundClass)) := by
  refine ⟨Nat.zero_add k ▸ iterLCH C.CH C.L_CH 0 k C.fundClass, ?_⟩
  rw [cl_transport C (Nat.zero_add k), cl_comm_iterL C.L_H C.L_CH C.cl C.cl_comm_L]

section FourfoldIndependence

/-! ### A non-geometric model of the interface in dimension 4

The model below is an abstract graded `ℚ`-vector space with Betti numbers `1, 1, 2, 1, 1`
(degrees `0..4`), labelled with `dim = 4` on a one-point topological space. It is **not** a
variety, it is **not** a counterexample to the Hodge conjecture, and it is **not** an
inhabitant of the original `ClayDisproofTerm`. It satisfies every field of `GradedCycleData`,
including the four assumed fields `hodge_deg0`, `lefschetz_1_1`, `lefschetz_inv_le_one` and
`hard_lefschetz`, and has a class `(0, 1)` in `hdg 2` outside the range of `cl 2`. So those four
fields do not settle dimension 4, codimension 2: new geometric input is needed there. -/

/-- Graded "cohomology" of the model: `ℚ, ℚ, ℚ × ℚ, ℚ, ℚ` in degrees `0..4`, zero above. -/
def fakeH : ℕ → QVecSpace
  | 0 => ⟨ℚ⟩
  | 1 => ⟨ℚ⟩
  | 2 => ⟨ℚ × ℚ⟩
  | 3 => ⟨ℚ⟩
  | 4 => ⟨ℚ⟩
  | _ + 5 => ⟨PUnit⟩

/-- Graded "cycles" of the model: `ℚ` in degrees `0..4`, zero above. -/
def fakeCH : ℕ → QVecSpace
  | 0 => ⟨ℚ⟩
  | 1 => ⟨ℚ⟩
  | 2 => ⟨ℚ⟩
  | 3 => ⟨ℚ⟩
  | 4 => ⟨ℚ⟩
  | _ + 5 => ⟨PUnit⟩

/-- Lefschetz operator of the model: `id, inl, fst, id`, then zero. -/
def fakeLH : ∀ k, fakeH k →ₗ[ℚ] fakeH (k + 1)
  | 0 => LinearMap.id
  | 1 => LinearMap.inl ℚ ℚ ℚ
  | 2 => LinearMap.fst ℚ ℚ ℚ
  | 3 => LinearMap.id
  | _ + 4 => 0

/-- Intersection with the hyperplane class on cycles: identity in degrees `0..3`, then zero. -/
def fakeLCH : ∀ k, fakeCH k →ₗ[ℚ] fakeCH (k + 1)
  | 0 => LinearMap.id
  | 1 => LinearMap.id
  | 2 => LinearMap.id
  | 3 => LinearMap.id
  | _ + 4 => 0

/-- Cycle class map of the model: identity except `inl : ℚ → ℚ × ℚ` in degree 2. -/
def fakeCl : ∀ k, fakeCH k →ₗ[ℚ] fakeH k
  | 0 => LinearMap.id
  | 1 => LinearMap.id
  | 2 => LinearMap.inl ℚ ℚ ℚ
  | 3 => LinearMap.id
  | 4 => LinearMap.id
  | _ + 5 => 0

/-- The dot product on `ℚ × ℚ`. -/
def dotQ : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun p q => p.1 * q.1 + p.2 * q.2)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- Poincaré pairing of the model (`H^k × H^{4-k} → ℚ`): multiplication, and the dot product in
degree 2. -/
def fakePoincare : ∀ k, fakeH k →ₗ[ℚ] (fakeH (4 - k) →ₗ[ℚ] ℚ)
  | 0 => LinearMap.mul ℚ ℚ
  | 1 => LinearMap.mul ℚ ℚ
  | 2 => dotQ
  | 3 => LinearMap.mul ℚ ℚ
  | 4 => LinearMap.mul ℚ ℚ
  | _ + 5 => 0

private theorem mul_injective_Q : Function.Injective (LinearMap.mul ℚ ℚ) := by
  intro a b h
  have := LinearMap.congr_fun h 1
  simpa using this

private theorem dotQ_injective : Function.Injective dotQ := by
  intro a b h
  have h1 := LinearMap.congr_fun h (1, 0)
  have h2 := LinearMap.congr_fun h (0, 1)
  simp only [dotQ, LinearMap.mk₂_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
  exact Prod.ext h1 h2

/-- The one-point space labelled as a 4-dimensional host. It is a label only: the interface
does not tie `dim` to any geometry of `carrier`. -/
def fakeFourfold : SmoothComplexProj where
  carrier := PUnit
  nonempty := ⟨PUnit.unit⟩
  compact := inferInstance
  connected :=
    { isPreconnected_univ := Set.subsingleton_of_subsingleton.isPreconnected
      toNonempty := ⟨PUnit.unit⟩ }
  dim := 4
  name := "non-geometric graded model (Betti numbers 1,1,2,1,1)"
  presentation := "abstract graded Q-vector space; not a variety"

/-- The model satisfies every field of `GradedCycleData`, including the four assumed fields. -/
def fakeCycleData : GradedCycleData fakeFourfold where
  CH := fakeCH
  H2k := fakeH
  finDimH := fun k => match k with
    | 0 => inferInstanceAs (FiniteDimensional ℚ ℚ)
    | 1 => inferInstanceAs (FiniteDimensional ℚ ℚ)
    | 2 => inferInstanceAs (FiniteDimensional ℚ (ℚ × ℚ))
    | 3 => inferInstanceAs (FiniteDimensional ℚ ℚ)
    | 4 => inferInstanceAs (FiniteDimensional ℚ ℚ)
    | _ + 5 => inferInstanceAs (FiniteDimensional ℚ PUnit)
  hdg := fun _ => ⊤
  cl := fakeCl
  cl_isHodge := fun _ _ => Submodule.mem_top
  vanishing_H := fun k hk => match k, hk with
    | _ + 5, _ => inferInstanceAs (Subsingleton PUnit)
  vanishing_CH := fun k hk => match k, hk with
    | _ + 5, _ => inferInstanceAs (Subsingleton PUnit)
  fundClass := (1 : ℚ)
  cl_fund_ne_zero := one_ne_zero (α := ℚ)
  hyperplane := (1 : ℚ)
  L_H := fakeLH
  L_CH := fakeLCH
  cl_comm_L := fun k z => match k, z with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | _ + 4, _ => Subsingleton.elim (α := PUnit) _ _
  L_preserves_hdg := fun _ _ _ => Submodule.mem_top
  trace := LinearEquiv.refl ℚ ℚ
  poincare := fun k _ => fakePoincare k
  poincare_nondeg := fun k hk => match k, hk with
    | 0, _ => mul_injective_Q
    | 1, _ => mul_injective_Q
    | 2, _ => dotQ_injective
    | 3, _ => mul_injective_Q
    | 4, _ => mul_injective_Q
  hard_lefschetz := fun k hk => match k, hk with
    | 0, _ => ⟨LinearEquiv.refl ℚ ℚ, fun _ => rfl⟩
    | 1, _ => ⟨LinearEquiv.refl ℚ ℚ, fun _ => rfl⟩
    | 2, _ => ⟨LinearEquiv.refl ℚ (ℚ × ℚ), fun _ => rfl⟩
  lefschetz_inv_le_one := fun k hk1 hk2 γ _ => match k, hk1, hk2, γ with
    | 0, _, _, γ => ⟨(γ : ℚ), Submodule.mem_top, rfl⟩
    | 1, _, _, γ => ⟨(γ : ℚ), Submodule.mem_top, rfl⟩
  hodge_deg0 := fun γ _ => ⟨γ, rfl⟩
  lefschetz_1_1 := fun γ _ => ⟨γ, rfl⟩

/-- **Non-geometric model, not a Hodge counterexample.** A `GradedClayDisproofTerm` with
`dim = 4` and `k = 2` exists: in the abstract model `fakeCycleData` (a graded `ℚ`-vector space
with Betti numbers `1, 1, 2, 1, 1`, not a variety) the class `(0, 1) ∈ hdg 2` is outside the
range of `cl 2 = inl`. This shows only that the interface's four assumed fields `hodge_deg0`,
`lefschetz_1_1`, `lefschetz_inv_le_one`, `hard_lefschetz` do not settle dimension 4,
codimension 2. It is not a counterexample to the Hodge conjecture and not an inhabitant of the
original `ClayDisproofTerm`. -/
theorem fourfold_codim2_inhabited_under_weil_axioms :
    Nonempty { t : GradedClayDisproofTerm // t.X.dim = 4 ∧ t.k = 2 } :=
  ⟨⟨{ X := fakeFourfold, C := fakeCycleData, k := 2, hk := by decide,
      γ_Hdg := ((0 : ℚ), (1 : ℚ)), γ_isHodge := Submodule.mem_top,
      miss := fun z hz => by
        have h2 := congrArg Prod.snd hz
        exact zero_ne_one (α := ℚ) h2 }, rfl, rfl⟩⟩

/-- **Non-geometric model, not a Hodge counterexample.** The statement "every Hodge class in
degree `2` of every `GradedCycleData` on a host with `dim = 4` is in the range of `cl 2`" is
false for the abstract interface (witness: the model `fakeCycleData`, not a variety). The four
assumed fields therefore do not settle dimension 4, codimension 2. -/
theorem dim4_codim2_not_forced_by_interface :
    ¬ ∀ (X : SmoothComplexProj) (C : GradedCycleData X), X.dim = 4 →
      ∀ γ ∈ C.hdg 2, ∃ z : C.CH 2, C.cl 2 z = γ := by
  intro h
  obtain ⟨⟨t, hdim, hk⟩⟩ := fourfold_codim2_inhabited_under_weil_axioms
  obtain ⟨X, C, k, _, γ, hγ, miss⟩ := t
  subst hk
  obtain ⟨z, hz⟩ := h X C hdim γ hγ
  exact miss z hz

end FourfoldIndependence

/-- **Sharp threshold of the graded Weil interface** (about the interface only; it neither
proves nor refutes the Hodge conjecture). Relative to the assumed fields of `GradedCycleData`:
every `GradedClayDisproofTerm` has `4 ≤ dim` and `2 ≤ k ≤ dim - 2`; there is none with
`dim = n` for any `n ≤ 3`; and one with `dim = 4`, `k = 2` exists in a non-geometric model. -/
theorem weil_axioms_sharp_threshold :
    (∀ t : GradedClayDisproofTerm, 4 ≤ t.X.dim ∧ 2 ≤ t.k ∧ t.k + 2 ≤ t.X.dim) ∧
    (∀ n ≤ 3, IsEmpty { t : GradedClayDisproofTerm // t.X.dim = n }) ∧
    Nonempty { t : GradedClayDisproofTerm // t.X.dim = 4 ∧ t.k = 2 } := by
  refine ⟨min_counterexample_bounds, fun n hn => ⟨fun ⟨t, ht⟩ => ?_⟩,
    fourfold_codim2_inhabited_under_weil_axioms⟩
  exact low_dim_disproof_isEmpty.false ⟨t, ht ▸ hn⟩

end Hodge.Interface
