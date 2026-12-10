/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Hodge.WeilInterface

/-!
# Hodge.BlochSrinivas

Extra structure `BlochSrinivasData` on the graded Weil interface `GradedCycleData`. Its field
`bloch_srinivas_decomp` is an **assumed field**: it packages the Bloch–Srinivas decomposition of
the diagonal (for `CH_0 = ℚ`, i.e. an injective degree map) together with a Gysin- and
Hodge-compatible factorization through a lower-dimensional host. It is a hypothesis, not a proof.

* `hodge_fourfold_of_trivial_ch0`: assuming the Bloch–Srinivas factorization field, on a host with
  `dim = 4` and injective degree map, every class of `hdg 2` is algebraic. A short consequence of
  the assumption.
* `no_bloch_srinivas_of_missed_class`, `fakeFourfold_no_bloch_srinivas`: a datum with injective
  `trace ∘ cl` that misses a class of `hdg 2` carries no such structure; in particular the
  non-geometric model `fakeCycleData` does not. Other non-geometric models might.
* `surviving_fourfold_has_nontrivial_ch0`: assuming the field, a surviving `dim = 4`, `k = 2` term
  has non-injective degree map. The surviving frontier of the interface is `dim ≥ 4` with
  non-injective `deg0`.
* `blochSrinivasData_nonempty_example`: non-vacuity. The structure is satisfiable, with an
  injective degree map, on a small abstract model (numbers of `ℙ¹`; not a variety).

Everything here is about the interface only. The Hodge conjecture remains open.
-/

namespace Hodge.Interface

/-- Extra structure on a `GradedCycleData`: a product, a degree map on 0-cycles, a diagonal class
acting on cohomology, and the **assumed field** `bloch_srinivas_decomp`. That field packages the
Bloch–Srinivas decomposition of the diagonal together with a Gysin- and Hodge-compatible
factorization through a lower-dimensional host. It is a hypothesis, not a proof. -/
structure BlochSrinivasData {X : SmoothComplexProj} (C : GradedCycleData X) where
  CH_prod : ℕ → QVecSpace
  H2k_prod : ℕ → QVecSpace
  cl_prod : ∀ k, CH_prod k →ₗ[ℚ] H2k_prod k
  deg0 : C.CH X.dim →ₗ[ℚ] ℚ
  deg0_compat : ∀ z, deg0 z = C.trace (C.cl X.dim z)
  diagonal : CH_prod X.dim
  corrAction : ∀ k, CH_prod X.dim →ₗ[ℚ] (C.H2k k →ₗ[ℚ] C.H2k k)
  diag_acts_id : ∀ k (γ : C.H2k k), corrAction k diagonal γ = γ
  bloch_srinivas_decomp : Function.Injective deg0 → ∀ k, 1 ≤ k → k ≤ X.dim →
    ∃ (Y : SmoothComplexProj) (CY : GradedCycleData Y)
      (push_CH : CY.CH (k - 1) →ₗ[ℚ] C.CH k) (push_H : CY.H2k (k - 1) →ₗ[ℚ] C.H2k k)
      (pull_H : C.H2k k →ₗ[ℚ] CY.H2k (k - 1)),
      Y.dim < X.dim ∧ (∀ w, C.cl k (push_CH w) = push_H (CY.cl (k - 1) w)) ∧
      (∀ γ ∈ C.hdg k, pull_H γ ∈ CY.hdg (k - 1)) ∧
      (∀ γ, push_H (pull_H γ) = corrAction k diagonal γ)

/-- **Assuming the Bloch–Srinivas factorization field** `bloch_srinivas_decomp` (a hypothesis,
not a proof): on a host with `dim = 4` whose degree map on 0-cycles is injective, every class of
`hdg 2` is in the range of `cl 2`. A short consequence of that assumption and of the field
`lefschetz_1_1` of the lower-dimensional data; a statement about the interface only. -/
theorem hodge_fourfold_of_trivial_ch0 {X : SmoothComplexProj} {C : GradedCycleData X}
    (B : BlochSrinivasData C) (hdim : X.dim = 4) (hinj : Function.Injective B.deg0)
    (γ : C.H2k 2) (hγ : γ ∈ C.hdg 2) : ∃ z : C.CH 2, C.cl 2 z = γ := by
  obtain ⟨Y, CY, push_CH, push_H, pull_H, _, hcomm, hpres, hfac⟩ :=
    B.bloch_srinivas_decomp hinj 2 (by omega) (by omega)
  obtain ⟨w, hw⟩ := CY.lefschetz_1_1 (pull_H γ) (hpres γ hγ)
  refine ⟨push_CH w, ?_⟩
  rw [hcomm, hw, hfac, B.diag_acts_id]

/-- **Assuming the Bloch–Srinivas factorization field** (it is a field of the structure, so this
reads: the structure cannot exist): a `GradedCycleData` on a host with `dim = 4`, whose map
`z ↦ trace (cl 4 z)` on 0-cycles is injective and which misses a class of `hdg 2`, carries no
`BlochSrinivasData`. -/
theorem no_bloch_srinivas_of_missed_class {X : SmoothComplexProj} (C : GradedCycleData X)
    (hdim : X.dim = 4) (hinj : Function.Injective (fun z => C.trace (C.cl X.dim z)))
    (γ : C.H2k 2) (hγ : γ ∈ C.hdg 2) (hmiss : ∀ z, C.cl 2 z ≠ γ) :
    IsEmpty (BlochSrinivasData C) := by
  refine ⟨fun B => ?_⟩
  have hB : Function.Injective B.deg0 := by
    intro a b hab
    rw [B.deg0_compat, B.deg0_compat] at hab
    exact hinj hab
  obtain ⟨z, hz⟩ := hodge_fourfold_of_trivial_ch0 B hdim hB γ hγ
  exact hmiss z hz

/-- The particular non-geometric model `fakeCycleData` carries no `BlochSrinivasData`: there the
degree map is injective (trace and `cl 4` are the identity), so the assumed factorization would
make the missed class `(0, 1)` algebraic. This says nothing about other models, geometric or not:
other non-geometric models might carry the structure. -/
theorem fakeFourfold_no_bloch_srinivas : IsEmpty (BlochSrinivasData fakeCycleData) :=
  no_bloch_srinivas_of_missed_class fakeCycleData rfl (fun _ _ h => h)
    (((0 : ℚ), (1 : ℚ)) : ℚ × ℚ) Submodule.mem_top
    (fun _ hz => zero_ne_one (α := ℚ) (congrArg Prod.snd hz))

/-- **Assuming the Bloch–Srinivas factorization field**: if a `GradedClayDisproofTerm` with
`dim = 4`, `k = 2` carries `BlochSrinivasData`, its degree map on 0-cycles is not injective. The
surviving frontier of the interface is `dim ≥ 4` with non-injective `deg0`. -/
theorem surviving_fourfold_has_nontrivial_ch0 (t : GradedClayDisproofTerm)
    (ht : t.X.dim = 4 ∧ t.k = 2) (B : BlochSrinivasData t.C) : ¬ Function.Injective B.deg0 := by
  intro hinj
  obtain ⟨X, C, k, hk, γ, hγ, miss⟩ := t
  obtain ⟨hd, hk2⟩ := ht
  dsimp only at hd hk2 B hinj
  subst hk2
  obtain ⟨z, hz⟩ := hodge_fourfold_of_trivial_ch0 B hd hinj γ hγ
  exact miss z hz

/-! ### Non-vacuity: two small honest models carrying the structure

`pointData` (dimension 0, Betti numbers `1`) and `lineData` (dimension 1, Betti numbers `1, 1`,
the numbers of a point and of `ℙ¹`) are abstract graded `ℚ`-vector spaces, not varieties. On
`lineData` the degree map is injective, so the decomposition field is genuinely exercised (with
`Y` the point model), not satisfied by a false premise. -/

/-- Graded spaces of the point model: `ℚ` in degree 0, zero above. -/
def ptV : ℕ → QVecSpace
  | 0 => ⟨ℚ⟩
  | _ + 1 => ⟨PUnit⟩

/-- Graded spaces of the line model: `ℚ` in degrees 0 and 1, zero above. -/
def lnV : ℕ → QVecSpace
  | 0 => ⟨ℚ⟩
  | 1 => ⟨ℚ⟩
  | _ + 2 => ⟨PUnit⟩

/-- Identity in degree 0, zero above. -/
def ptL : ∀ k, ptV k →ₗ[ℚ] ptV (k + 1)
  | 0 => 0
  | _ + 1 => 0

/-- Identity `H^0 → H^1`, zero above. -/
def lnL : ∀ k, lnV k →ₗ[ℚ] lnV (k + 1)
  | 0 => LinearMap.id
  | _ + 1 => 0

/-- Identity cycle class map of the point model. -/
def ptCl : ∀ k, ptV k →ₗ[ℚ] ptV k
  | 0 => LinearMap.id
  | _ + 1 => LinearMap.id

/-- Identity cycle class map of the line model. -/
def lnCl : ∀ k, lnV k →ₗ[ℚ] lnV k
  | 0 => LinearMap.id
  | 1 => LinearMap.id
  | _ + 2 => LinearMap.id

/-- Poincaré pairing of the point model. -/
def ptPair : ∀ k, ptV k →ₗ[ℚ] (ptV (0 - k) →ₗ[ℚ] ℚ)
  | 0 => LinearMap.mul ℚ ℚ
  | _ + 1 => 0

/-- Poincaré pairing of the line model. -/
def lnPair : ∀ k, lnV k →ₗ[ℚ] (lnV (1 - k) →ₗ[ℚ] ℚ)
  | 0 => LinearMap.mul ℚ ℚ
  | 1 => LinearMap.mul ℚ ℚ
  | _ + 2 => 0

private theorem mulQ_injective : Function.Injective (LinearMap.mul ℚ ℚ) := by
  intro a b h
  have := LinearMap.congr_fun h 1
  simpa using this

/-- The one-point space labelled with dimension `d` (a label only). -/
def labelledPoint (d : ℕ) : SmoothComplexProj where
  carrier := PUnit
  nonempty := ⟨PUnit.unit⟩
  compact := inferInstance
  connected :=
    { isPreconnected_univ := Set.subsingleton_of_subsingleton.isPreconnected
      toNonempty := ⟨PUnit.unit⟩ }
  dim := d
  name := "abstract model"
  presentation := "abstract graded Q-vector space; not a variety"

/-- The point model: every field of `GradedCycleData` holds. -/
def pointData : GradedCycleData (labelledPoint 0) where
  CH := ptV
  H2k := ptV
  finDimH := fun k => match k with
    | 0 => inferInstanceAs (FiniteDimensional ℚ ℚ)
    | _ + 1 => inferInstanceAs (FiniteDimensional ℚ PUnit)
  hdg := fun _ => ⊤
  cl := ptCl
  cl_isHodge := fun _ _ => Submodule.mem_top
  vanishing_H := fun k hk => match k, hk with
    | _ + 1, _ => inferInstanceAs (Subsingleton PUnit)
  vanishing_CH := fun k hk => match k, hk with
    | _ + 1, _ => inferInstanceAs (Subsingleton PUnit)
  fundClass := (1 : ℚ)
  cl_fund_ne_zero := one_ne_zero (α := ℚ)
  hyperplane := PUnit.unit
  L_H := ptL
  L_CH := ptL
  cl_comm_L := fun k z => match k, z with
    | 0, _ => Subsingleton.elim (α := PUnit) _ _
    | _ + 1, _ => Subsingleton.elim (α := PUnit) _ _
  L_preserves_hdg := fun _ _ _ => Submodule.mem_top
  trace := LinearEquiv.refl ℚ ℚ
  poincare := fun k _ => ptPair k
  poincare_nondeg := fun k hk => match k, hk with
    | 0, _ => mulQ_injective
  hard_lefschetz := fun k hk => match k, hk with
    | 0, _ => ⟨LinearEquiv.refl ℚ ℚ, fun _ => rfl⟩
  lefschetz_inv_le_one := fun k hk1 hk2 γ _ => match k, hk1, hk2, γ with
    | 0, _, _, γ => ⟨(γ : ℚ), Submodule.mem_top, rfl⟩
  hodge_deg0 := fun γ _ => ⟨γ, rfl⟩
  lefschetz_1_1 := fun γ _ => ⟨γ, Subsingleton.elim (α := PUnit) _ _⟩

/-- The line model (numbers of `ℙ¹`): every field of `GradedCycleData` holds. -/
def lineData : GradedCycleData (labelledPoint 1) where
  CH := lnV
  H2k := lnV
  finDimH := fun k => match k with
    | 0 => inferInstanceAs (FiniteDimensional ℚ ℚ)
    | 1 => inferInstanceAs (FiniteDimensional ℚ ℚ)
    | _ + 2 => inferInstanceAs (FiniteDimensional ℚ PUnit)
  hdg := fun _ => ⊤
  cl := lnCl
  cl_isHodge := fun _ _ => Submodule.mem_top
  vanishing_H := fun k hk => match k, hk with
    | _ + 2, _ => inferInstanceAs (Subsingleton PUnit)
  vanishing_CH := fun k hk => match k, hk with
    | _ + 2, _ => inferInstanceAs (Subsingleton PUnit)
  fundClass := (1 : ℚ)
  cl_fund_ne_zero := one_ne_zero (α := ℚ)
  hyperplane := (1 : ℚ)
  L_H := lnL
  L_CH := lnL
  cl_comm_L := fun k z => match k, z with
    | 0, _ => rfl
    | _ + 1, _ => Subsingleton.elim (α := PUnit) _ _
  L_preserves_hdg := fun _ _ _ => Submodule.mem_top
  trace := LinearEquiv.refl ℚ ℚ
  poincare := fun k _ => lnPair k
  poincare_nondeg := fun k hk => match k, hk with
    | 0, _ => mulQ_injective
    | 1, _ => mulQ_injective
  hard_lefschetz := fun k hk => match k, hk with
    | 0, _ => ⟨LinearEquiv.refl ℚ ℚ, fun _ => rfl⟩
  lefschetz_inv_le_one := fun k hk1 hk2 γ _ => match k, hk1, hk2, γ with
    | 0, _, _, γ => ⟨(γ : ℚ), Submodule.mem_top, rfl⟩
  hodge_deg0 := fun γ _ => ⟨γ, rfl⟩
  lefschetz_1_1 := fun γ _ => ⟨γ, rfl⟩

/-- `BlochSrinivasData` on the line model, with an injective degree map and the decomposition
field realized through the point model. -/
def lineBlochSrinivas : BlochSrinivasData lineData where
  CH_prod := fun _ => ⟨ℚ⟩
  H2k_prod := fun _ => ⟨ℚ⟩
  cl_prod := fun _ => LinearMap.id
  deg0 := LinearMap.id
  deg0_compat := fun _ => rfl
  diagonal := (1 : ℚ)
  corrAction := fun k => LinearMap.lsmul ℚ (lineData.H2k k)
  diag_acts_id := fun _ γ => one_smul ℚ γ
  bloch_srinivas_decomp := fun _ k hk1 hk2 => by
    obtain rfl : k = 1 := by
      change k ≤ 1 at hk2
      omega
    exact ⟨labelledPoint 0, pointData, LinearMap.id, LinearMap.id, LinearMap.id,
      Nat.zero_lt_one, fun _ => rfl, fun _ _ => Submodule.mem_top,
      fun γ => (one_smul ℚ γ).symm⟩

/-- **Non-vacuity**: `BlochSrinivasData` is satisfiable, with an injective degree map, on an honest
small model (the line model, an abstract graded vector space with the numbers of `ℙ¹`; not a
variety). So the structure is consistent and the theorems above are not vacuous. -/
theorem blochSrinivasData_nonempty_example :
    ∃ (X : SmoothComplexProj) (C : GradedCycleData X) (B : BlochSrinivasData C),
      Function.Injective B.deg0 :=
  ⟨labelledPoint 1, lineData, lineBlochSrinivas, fun _ _ h => h⟩

end Hodge.Interface
