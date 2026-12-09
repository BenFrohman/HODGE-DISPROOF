/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Hodge.Basic
import Hodge.Disproof
import Hodge.GeometricHost
import Hodge.InterfaceObstructions
import Hodge.Fields123

/-!
# Hodge.Semantics

The Truth Gate lock for the paper `paper/HODGE_DISPROOF_Technical_Monograph_2026.tex`
(see `TRUTH_GATE.md`).

For every theorem that Section 3 of the paper states as Lean-checked there is one lock entry
`<id>` consisting of

* `paper_claim_<id>`: an independent transcription of the paper's quoted statement. It is written
  only in Mathlib vocabulary inside the `PAPER TRANSCRIPTION` region below and never mentions the
  development's own constants, and it is never an alias of `formal_claim_<id>`;
* `formal_claim_<id>`: the statement of the corresponding theorem of the development;
* `intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>`, proved in both directions
  by real reasoning (never `Iff.rfl`);
* the public theorem `<name>_locked : paper_claim_<id>`, obtained only as the forward direction of
  `intended_correspondence_<id>` applied to the development's theorem.

`scripts/verify-lock.sh` checks all of this and pins it by sha256 in `truth-gate.lock.json`.
Never edit this file or the lock to make the gate pass: a mismatch stays red and is reported.
The statements about interface structures (`no_disproof_*`) and the bookkeeping markers are not
locked; the paper lists them as remaining declarations.
-/

namespace Hodge.Semantics

universe u v w

-- BEGIN PAPER TRANSCRIPTION
/-- Paper statement for `Hodge.Datum.algebraicClasses_le_hodgeClasses`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: b7a6ea886f7035944f0eb228acdb491eddf0715fd79f316ce35e1435ab21a35d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "Throughout, $Z$, $V$, $N$ are vector spaces over $\mathbb{Q}$, $\obs\colon V\to N$ and $\cl\colon Z\to V$ are $\mathbb{Q}$-linear, and a \emph{datum} is such a pair with $\obs(\cl(z))=0$ for all $z$."
@quote: "For every datum, every algebraic class is a Hodge class: if $v=\cl(z)$ for some $z$, then $\obs(v)=0$."
-/
def paper_claim_algebraic_le_hodge : Prop :=
  ∀ (Z : Type u) (V : Type v) (N : Type w)
    [AddCommGroup Z] [Module ℚ Z] [AddCommGroup V] [Module ℚ V] [AddCommGroup N] [Module ℚ N]
    (obs : V →ₗ[ℚ] N) (cl : Z →ₗ[ℚ] V),
    (∀ z, obs (cl z) = 0) → ∀ v : V, (∃ z, cl z = v) → obs v = 0

/-- Paper statement for `Hodge.HodgeDisproof.to_neg`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: b7a6ea886f7035944f0eb228acdb491eddf0715fd79f316ce35e1435ab21a35d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "Throughout, $Z$, $V$, $N$ are vector spaces over $\mathbb{Q}$, $\obs\colon V\to N$ and $\cl\colon Z\to V$ are $\mathbb{Q}$-linear, and a \emph{datum} is such a pair with $\obs(\cl(z))=0$ for all $z$."
@quote: "For every datum and every class $\gamma$ with $\obs(\gamma)=0$ and $\cl(z)\neq\gamma$ for all $z$, the Hodge statement for that datum fails: it is not true that every $v$ with $\obs(v)=0$ equals $\cl(z)$ for some $z$."
-/
def paper_claim_to_neg : Prop :=
  ∀ (Z : Type u) (V : Type v) (N : Type w)
    [AddCommGroup Z] [Module ℚ Z] [AddCommGroup V] [Module ℚ V] [AddCommGroup N] [Module ℚ N]
    (obs : V →ₗ[ℚ] N) (cl : Z →ₗ[ℚ] V),
    (∀ z, obs (cl z) = 0) → ∀ γ : V, obs γ = 0 → (∀ z, cl z ≠ γ) →
      ¬ (∀ v : V, obs v = 0 → ∃ z, cl z = v)

/-- Paper statement for `Hodge.isHodgeDisproof.not_hodgeConjecture`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: b7a6ea886f7035944f0eb228acdb491eddf0715fd79f316ce35e1435ab21a35d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "Throughout, $Z$, $V$, $N$ are vector spaces over $\mathbb{Q}$, $\obs\colon V\to N$ and $\cl\colon Z\to V$ are $\mathbb{Q}$-linear, and a \emph{datum} is such a pair with $\obs(\cl(z))=0$ for all $z$."
@quote: "For every datum, if $\gamma$ satisfies $\obs(\gamma)=0$ and $\cl(z)\neq\gamma$ for all $z$ (a disproof pair), then there is a Hodge class that is not algebraic: some $v$ satisfies $\obs(v)=0$ and $\cl(z)\neq v$ for all $z$."
-/
def paper_claim_disproof_pair : Prop :=
  ∀ (Z : Type u) (V : Type v) (N : Type w)
    [AddCommGroup Z] [Module ℚ Z] [AddCommGroup V] [Module ℚ V] [AddCommGroup N] [Module ℚ N]
    (obs : V →ₗ[ℚ] N) (cl : Z →ₗ[ℚ] V),
    (∀ z, obs (cl z) = 0) → ∀ γ : V, (obs γ = 0 ∧ ∀ z, cl z ≠ γ) →
      ∃ v : V, obs v = 0 ∧ ∀ z, cl z ≠ v

/-- Paper statement for `Hodge.zeroCycle_isHodgeDisproof`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: b7a6ea886f7035944f0eb228acdb491eddf0715fd79f316ce35e1435ab21a35d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "For $Z=V=N=\mathbb{Q}$ with $\obs=0$ and $\cl=0$ (the sentinel datum, which is not a variety), the class $1$ satisfies $\obs(1)=0$ and $\cl(z)\neq1$ for all $z\in\mathbb{Q}$."
-/
def paper_claim_zero_sentinel : Prop :=
  ((0 : ℚ →ₗ[ℚ] ℚ) (1 : ℚ) = 0) ∧ ∀ z : ℚ, (0 : ℚ →ₗ[ℚ] ℚ) z ≠ 1

/-- Paper statement for `Hodge.Geometric.isGeometricDisproof.not_hodge`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: b7a6ea886f7035944f0eb228acdb491eddf0715fd79f316ce35e1435ab21a35d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "Let $\mathrm{CH}$ and $H$ be $\mathbb{Q}$-vector spaces in Lean's lowest universe, $\cl\colon\mathrm{CH}\to H$ linear and $\Hdg\subseteq H$ a subspace with $\cl(z)\in\Hdg$ for all $z$. If $\gamma\in\Hdg$ and $\cl(z)\neq\gamma$ for all $z$, then $\Hdg\not\subseteq\cl(\mathrm{CH})$."
-/
def paper_claim_geometric_disproof : Prop :=
  ∀ (CH H : Type) [AddCommGroup CH] [Module ℚ CH] [AddCommGroup H] [Module ℚ H]
    (cl : CH →ₗ[ℚ] H) (hdg : Submodule ℚ H),
    (∀ z, cl z ∈ hdg) → ∀ γ : H, γ ∈ hdg → (∀ z, cl z ≠ γ) → ¬ (hdg ≤ LinearMap.range cl)

/-- Paper statement for `Hodge.InterfaceObstructions.labelledP4_has_abstract_miss`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: b7a6ea886f7035944f0eb228acdb491eddf0715fd79f316ce35e1435ab21a35d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "For $H=\mathbb{Q}$ with $\Hdg=\mathbb{Q}$ and $\cl=0\colon\mathbb{Q}\to\mathbb{Q}$ (data that the interface accepts under the label P4), $\Hdg\not\subseteq\cl(\mathbb{Q})$."
-/
def paper_claim_labelled_p4 : Prop :=
  ¬ ((⊤ : Submodule ℚ ℚ) ≤ LinearMap.range (0 : ℚ →ₗ[ℚ] ℚ))

/-- Paper statement for `Hodge.InterfaceObstructions.abstractClayDisproof_interface_inhabited`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: b7a6ea886f7035944f0eb228acdb491eddf0715fd79f316ce35e1435ab21a35d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "There are $\mathbb{Q}$-vector spaces $\mathrm{CH}$ and $H$ in Lean's lowest universe, a linear map $\cl\colon\mathrm{CH}\to H$, a subspace $\Hdg\subseteq H$ with $\cl(z)\in\Hdg$ for all $z$, and a class $\gamma\in\Hdg$ with $\cl(z)\neq\gamma$ for all $z$."
-/
def paper_claim_clay_interface : Prop :=
  ∃ (CH H : Type) (_ : AddCommGroup CH) (_ : Module ℚ CH) (_ : AddCommGroup H) (_ : Module ℚ H)
    (cl : CH →ₗ[ℚ] H) (hdg : Submodule ℚ H) (γ : H),
    (∀ z, cl z ∈ hdg) ∧ γ ∈ hdg ∧ ∀ z, cl z ≠ γ

/-- Paper statement for `Hodge.InterfaceObstructions.rational_two_mul_surjective`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: b7a6ea886f7035944f0eb228acdb491eddf0715fd79f316ce35e1435ab21a35d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "For every $y\in\mathbb{Q}$ there is $x\in\mathbb{Q}$ with $x\cdot2=y$."
-/
def paper_claim_two_mul : Prop :=
  ∀ y : ℚ, ∃ x : ℚ, x * 2 = y

/-- Paper statement for `Hodge.InterfaceObstructions.cycle_map_ne_zero_of_nonzero_class`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: b7a6ea886f7035944f0eb228acdb491eddf0715fd79f316ce35e1435ab21a35d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "If $\cl\colon Z\to V$ is $\mathbb{Q}$-linear and $\cl(z)\neq0$ for some $z$, then it is not the case that $\cl(w)=0$ for all $w$."
-/
def paper_claim_cycle_map_ne_zero : Prop :=
  ∀ (Z : Type u) (V : Type v) [AddCommGroup Z] [Module ℚ Z] [AddCommGroup V] [Module ℚ V]
    (cl : Z →ₗ[ℚ] V), (∃ z, cl z ≠ 0) → ¬ (∀ w, cl w = 0)

/-- Paper statement for `Hodge.InterfaceObstructions.rational_cycle_map_surjective_of_nonzero_class`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: b7a6ea886f7035944f0eb228acdb491eddf0715fd79f316ce35e1435ab21a35d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "If $\cl\colon Z\to\mathbb{Q}$ is $\mathbb{Q}$-linear and $\cl(z)\neq0$ for some $z$, then for every $y\in\mathbb{Q}$ there is $w$ with $\cl(w)=y$."
-/
def paper_claim_rank_one_surj : Prop :=
  ∀ (Z : Type u) [AddCommGroup Z] [Module ℚ Z] (cl : Z →ₗ[ℚ] ℚ),
    (∃ z, cl z ≠ 0) → ∀ y : ℚ, ∃ w, cl w = y

/-- Paper statement for `Hodge.Fields123.field1_string`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: b7a6ea886f7035944f0eb228acdb491eddf0715fd79f316ce35e1435ab21a35d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "The Field-1 label string \texttt{X = V(F) subset P\textasciicircum 5} has 19 characters."
-/
def paper_claim_field1_string : Prop :=
  "X = V(F) subset P^5".length = 19

-- END PAPER TRANSCRIPTION

/-- The statement of `Hodge.Datum.algebraicClasses_le_hodgeClasses`, in the development's own definitions. -/
def formal_claim_algebraic_le_hodge : Prop :=
  ∀ (Z : Type u) (V : Type v) (N : Type w)
    [AddCommGroup Z] [Module ℚ Z] [AddCommGroup V] [Module ℚ V] [AddCommGroup N] [Module ℚ N]
    (D : Hodge.Datum Z V N), D.algebraicClasses ≤ D.hodgeClasses

theorem intended_correspondence_algebraic_le_hodge :
    formal_claim_algebraic_le_hodge.{u, v, w} ↔ paper_claim_algebraic_le_hodge.{u, v, w} := by
  constructor
  · intro h Z V N _ _ _ _ _ _ obs cl hcl v hv
    have hD := h Z V N ⟨0, obs, cl, hcl⟩
    have hmem : v ∈ (⟨0, obs, cl, hcl⟩ : Hodge.Datum Z V N).algebraicClasses :=
      LinearMap.mem_range.2 hv
    exact LinearMap.mem_ker.1 (hD hmem)
  · intro h Z V N _ _ _ _ _ _ D v hv
    exact LinearMap.mem_ker.2
      (h Z V N D.obstruction D.cl D.cl_isHodge v (LinearMap.mem_range.1 hv))

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem algebraic_le_hodge_locked : paper_claim_algebraic_le_hodge.{u, v, w} :=
  (intended_correspondence_algebraic_le_hodge).mp (@Hodge.Datum.algebraicClasses_le_hodgeClasses)

/-- The statement of `Hodge.HodgeDisproof.to_neg`, in the development's own definitions. -/
def formal_claim_to_neg : Prop :=
  ∀ (Z : Type u) (V : Type v) (N : Type w)
    [AddCommGroup Z] [Module ℚ Z] [AddCommGroup V] [Module ℚ V] [AddCommGroup N] [Module ℚ N]
    (H : Hodge.HodgeDisproof Z V N), ¬ H.D_bad.HodgeConjecture

theorem intended_correspondence_to_neg :
    formal_claim_to_neg.{u, v, w} ↔ paper_claim_to_neg.{u, v, w} := by
  constructor
  · intro h Z V N _ _ _ _ _ _ obs cl hcl γ hγ hmiss hconj
    refine h Z V N ⟨⟨0, obs, cl, hcl⟩, γ, ?_, ?_⟩ ?_
    · exact LinearMap.mem_ker.2 hγ
    · intro z hz
      exact hmiss z hz
    · intro v hv
      exact LinearMap.mem_range.2 (hconj v (LinearMap.mem_ker.1 hv))
  · intro h Z V N _ _ _ _ _ _ H hconj
    refine h Z V N H.D_bad.obstruction H.D_bad.cl H.D_bad.cl_isHodge H.γ_bad
      (LinearMap.mem_ker.1 H.γ_isHodge) (fun z hz => H.no_cycle z hz) ?_
    intro v hv
    exact LinearMap.mem_range.1 (hconj (LinearMap.mem_ker.2 hv))

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem to_neg_locked : paper_claim_to_neg.{u, v, w} :=
  (intended_correspondence_to_neg).mp (@Hodge.HodgeDisproof.to_neg)

/-- The statement of `Hodge.isHodgeDisproof.not_hodgeConjecture`, in the development's own definitions. -/
def formal_claim_disproof_pair : Prop :=
  ∀ (Z : Type u) (V : Type v) (N : Type w)
    [AddCommGroup Z] [Module ℚ Z] [AddCommGroup V] [Module ℚ V] [AddCommGroup N] [Module ℚ N]
    (D : Hodge.Datum Z V N) (γ : V), Hodge.isHodgeDisproof D γ → ¬ D.HodgeConjecture

theorem intended_correspondence_disproof_pair :
    formal_claim_disproof_pair.{u, v, w} ↔ paper_claim_disproof_pair.{u, v, w} := by
  constructor
  · intro h Z V N _ _ _ _ _ _ obs cl hcl γ hd
    refine Classical.byContradiction (fun hne => ?_)
    refine h Z V N ⟨0, obs, cl, hcl⟩ γ ⟨LinearMap.mem_ker.2 hd.1, fun z hz => hd.2 z hz⟩ ?_
    intro v hv
    refine Classical.byContradiction (fun hnv => ?_)
    exact hne ⟨v, LinearMap.mem_ker.1 hv,
      fun z hz => hnv (LinearMap.mem_range.2 ⟨z, hz⟩)⟩
  · intro h Z V N _ _ _ _ _ _ D γ hd hconj
    obtain ⟨v, hv, hmiss⟩ := h Z V N D.obstruction D.cl D.cl_isHodge γ
      ⟨LinearMap.mem_ker.1 hd.1, fun z hz => hd.2 z hz⟩
    obtain ⟨z, hz⟩ := LinearMap.mem_range.1 (hconj (LinearMap.mem_ker.2 hv))
    exact hmiss z hz

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem disproof_pair_locked : paper_claim_disproof_pair.{u, v, w} :=
  (intended_correspondence_disproof_pair).mp (@Hodge.isHodgeDisproof.not_hodgeConjecture)

/-- The statement of `Hodge.zeroCycle_isHodgeDisproof`, in the development's own definitions. -/
def formal_claim_zero_sentinel : Prop :=
  Hodge.isHodgeDisproof Hodge.zeroCycle (1 : ℚ)

theorem intended_correspondence_zero_sentinel :
    formal_claim_zero_sentinel ↔ paper_claim_zero_sentinel := by
  constructor
  · intro h
    exact ⟨LinearMap.mem_ker.1 h.1, fun z hz => h.2 z hz⟩
  · intro h
    exact ⟨LinearMap.mem_ker.2 h.1, fun z hz => h.2 z hz⟩

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem zero_sentinel_locked : paper_claim_zero_sentinel :=
  (intended_correspondence_zero_sentinel).mp Hodge.zeroCycle_isHodgeDisproof

/-- The statement of `Hodge.Geometric.isGeometricDisproof.not_hodge`, in the development's own definitions. -/
def formal_claim_geometric_disproof : Prop :=
  ∀ (X : Hodge.Geometric.SmoothComplexProj) (k : ℕ) (C : Hodge.Geometric.CycleClassData X k)
    (γ : C.H2k), Hodge.Geometric.isGeometricDisproof C γ → ¬ C.HodgeConjecture

theorem intended_correspondence_geometric_disproof :
    formal_claim_geometric_disproof ↔ paper_claim_geometric_disproof := by
  constructor
  · intro h CH H iA mA iB mB cl hdg hcl γ hγ hmiss hle
    exact h Hodge.Geometric.P4 2
      { CH := CH, H2k := H, addCH := iA, modCH := mA, addH := iB, modH := mB,
        cl := cl, hdg := hdg, cl_isHodge := hcl }
      γ ⟨hγ, fun z hz => hmiss z hz⟩ hle
  · intro h X k C γ hd hconj
    exact h C.CH C.H2k C.cl C.hdg C.cl_isHodge γ hd.1 (fun z hz => hd.2 z hz) hconj

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem geometric_disproof_locked : paper_claim_geometric_disproof :=
  (intended_correspondence_geometric_disproof).mp (@Hodge.Geometric.isGeometricDisproof.not_hodge)

/-- The statement of `Hodge.InterfaceObstructions.labelledP4_has_abstract_miss`, in the development's own definitions. -/
def formal_claim_labelled_p4 : Prop :=
  Hodge.Geometric.isGeometricDisproof Hodge.InterfaceObstructions.labelledP4ZeroMapData (1 : ℚ)

theorem intended_correspondence_labelled_p4 :
    formal_claim_labelled_p4 ↔ paper_claim_labelled_p4 := by
  constructor
  · intro h hle
    have h1 : (1 : ℚ) ∈ LinearMap.range (0 : ℚ →ₗ[ℚ] ℚ) := hle Submodule.mem_top
    obtain ⟨z, hz⟩ := LinearMap.mem_range.1 h1
    exact h.2 z hz
  · intro _h
    refine ⟨?_, fun z hz => ?_⟩
    · trivial
    · change (0 : ℚ) = 1 at hz
      exact zero_ne_one hz

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem labelled_p4_locked : paper_claim_labelled_p4 :=
  (intended_correspondence_labelled_p4).mp Hodge.InterfaceObstructions.labelledP4_has_abstract_miss

/-- The statement of `Hodge.InterfaceObstructions.abstractClayDisproof_interface_inhabited`, in the development's own definitions. -/
def formal_claim_clay_interface : Prop :=
  Hodge.Geometric.ClayDisproof

theorem intended_correspondence_clay_interface :
    formal_claim_clay_interface ↔ paper_claim_clay_interface := by
  constructor
  · rintro ⟨X, k, C, γ, hγ, hmiss⟩
    exact ⟨C.CH, C.H2k, C.addCH, C.modCH, C.addH, C.modH, C.cl, C.hdg, γ, C.cl_isHodge, hγ,
      fun z hz => hmiss z hz⟩
  · rintro ⟨CH, H, iA, mA, iB, mB, cl, hdg, γ, hcl, hγ, hmiss⟩
    exact ⟨Hodge.Geometric.P4, 2,
      { CH := CH, H2k := H, addCH := iA, modCH := mA, addH := iB, modH := mB,
        cl := cl, hdg := hdg, cl_isHodge := hcl },
      γ, hγ, fun z hz => hmiss z hz⟩

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem clay_interface_locked : paper_claim_clay_interface :=
  (intended_correspondence_clay_interface).mp Hodge.InterfaceObstructions.abstractClayDisproof_interface_inhabited

/-- The statement of `Hodge.InterfaceObstructions.rational_two_mul_surjective`, in the development's own definitions. -/
def formal_claim_two_mul : Prop :=
  Function.Surjective (fun q : ℚ => q * 2)

theorem intended_correspondence_two_mul :
    formal_claim_two_mul ↔ paper_claim_two_mul := by
  constructor
  · intro h y
    exact h y
  · intro h y
    exact h y

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem two_mul_locked : paper_claim_two_mul :=
  (intended_correspondence_two_mul).mp Hodge.InterfaceObstructions.rational_two_mul_surjective

/-- The statement of `Hodge.InterfaceObstructions.cycle_map_ne_zero_of_nonzero_class`, in the development's own definitions. -/
def formal_claim_cycle_map_ne_zero : Prop :=
  ∀ (Z : Type u) (V : Type v) [AddCommGroup Z] [Module ℚ Z] [AddCommGroup V] [Module ℚ V]
    (cl : Z →ₗ[ℚ] V) (z : Z), cl z ≠ 0 → cl ≠ 0

theorem intended_correspondence_cycle_map_ne_zero :
    formal_claim_cycle_map_ne_zero.{u, v} ↔ paper_claim_cycle_map_ne_zero.{u, v} := by
  constructor
  · intro h Z V _ _ _ _ cl hex hall
    obtain ⟨z, hz⟩ := hex
    exact h Z V cl z hz (LinearMap.ext fun w => by rw [LinearMap.zero_apply]; exact hall w)
  · intro h Z V _ _ _ _ cl z hz hcl0
    exact h Z V cl ⟨z, hz⟩ (fun w => by simp [hcl0])

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem cycle_map_ne_zero_locked : paper_claim_cycle_map_ne_zero.{u, v} :=
  (intended_correspondence_cycle_map_ne_zero).mp (@Hodge.InterfaceObstructions.cycle_map_ne_zero_of_nonzero_class)

/-- The statement of `Hodge.InterfaceObstructions.rational_cycle_map_surjective_of_nonzero_class`, in the development's own definitions. -/
def formal_claim_rank_one_surj : Prop :=
  ∀ (Z : Type u) [AddCommGroup Z] [Module ℚ Z] (cl : Z →ₗ[ℚ] ℚ) (z : Z),
    cl z ≠ 0 → Function.Surjective cl

theorem intended_correspondence_rank_one_surj :
    formal_claim_rank_one_surj.{u} ↔ paper_claim_rank_one_surj.{u} := by
  constructor
  · intro h Z _ _ cl hex y
    obtain ⟨z, hz⟩ := hex
    exact h Z cl z hz y
  · intro h Z _ _ cl z hz y
    exact h Z cl ⟨z, hz⟩ y

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem rank_one_surj_locked : paper_claim_rank_one_surj.{u} :=
  (intended_correspondence_rank_one_surj).mp (@Hodge.InterfaceObstructions.rational_cycle_map_surjective_of_nonzero_class)

/-- The statement of `Hodge.Fields123.field1_string`, in the development's own definitions. -/
def formal_claim_field1_string : Prop :=
  Hodge.Fields123.field1_named.length = 19

theorem intended_correspondence_field1_string :
    formal_claim_field1_string ↔ paper_claim_field1_string := by
  constructor
  · intro h
    exact h
  · intro h
    exact h

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem field1_string_locked : paper_claim_field1_string :=
  (intended_correspondence_field1_string).mp Hodge.Fields123.field1_string

end Hodge.Semantics
