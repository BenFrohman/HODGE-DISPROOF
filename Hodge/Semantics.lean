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
import Hodge.ClayBlueprint
import Hodge.ConjugateFiltration
import Hodge.HardLefschetz
import Hodge.IntegratedGeometry
import Hodge.FourfoldMissType
import Hodge.ProjectiveFourfoldSpace
import Hodge.X5
import Hodge.ThomSebastiani
import Hodge.LowDimensionCores
import Hodge.WeilInterface
import Hodge.BlochSrinivas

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
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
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
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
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
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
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
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "For $Z=V=N=\mathbb{Q}$ with $\obs=0$ and $\cl=0$ (the sentinel datum, which is not a variety), the class $1$ satisfies $\obs(1)=0$ and $\cl(z)\neq1$ for all $z\in\mathbb{Q}$."
-/
def paper_claim_zero_sentinel : Prop :=
  ((0 : ℚ →ₗ[ℚ] ℚ) (1 : ℚ) = 0) ∧ ∀ z : ℚ, (0 : ℚ →ₗ[ℚ] ℚ) z ≠ 1

/-- Paper statement for `Hodge.Geometric.isGeometricDisproof.not_hodge`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "Let $\mathrm{CH}$ and $H$ be $\mathbb{Q}$-vector spaces in Lean's lowest universe, $\cl\colon\mathrm{CH}\to H$ linear and $\Hdg\subseteq H$ a subspace with $\cl(z)\in\Hdg$ for all $z$. If $\gamma\in\Hdg$ and $\cl(z)\neq\gamma$ for all $z$, then $\Hdg\not\subseteq\cl(\mathrm{CH})$."
-/
def paper_claim_geometric_disproof : Prop :=
  ∀ (CH H : Type) [AddCommGroup CH] [Module ℚ CH] [AddCommGroup H] [Module ℚ H]
    (cl : CH →ₗ[ℚ] H) (hdg : Submodule ℚ H),
    (∀ z, cl z ∈ hdg) → ∀ γ : H, γ ∈ hdg → (∀ z, cl z ≠ γ) → ¬ (hdg ≤ LinearMap.range cl)

/-- Paper statement for `Hodge.InterfaceObstructions.labelledP4_has_abstract_miss`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "For $H=\mathbb{Q}$ with $\Hdg=\mathbb{Q}$ and $\cl=0\colon\mathbb{Q}\to\mathbb{Q}$ (data that the interface accepts under the label P4), $\Hdg\not\subseteq\cl(\mathbb{Q})$."
-/
def paper_claim_labelled_p4 : Prop :=
  ¬ ((⊤ : Submodule ℚ ℚ) ≤ LinearMap.range (0 : ℚ →ₗ[ℚ] ℚ))

/-- Paper statement for `Hodge.InterfaceObstructions.abstractClayDisproof_interface_inhabited`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "There are $\mathbb{Q}$-vector spaces $\mathrm{CH}$ and $H$ in Lean's lowest universe, a linear map $\cl\colon\mathrm{CH}\to H$, a subspace $\Hdg\subseteq H$ with $\cl(z)\in\Hdg$ for all $z$, and a class $\gamma\in\Hdg$ with $\cl(z)\neq\gamma$ for all $z$."
-/
def paper_claim_clay_interface : Prop :=
  ∃ (CH H : Type) (_ : AddCommGroup CH) (_ : Module ℚ CH) (_ : AddCommGroup H) (_ : Module ℚ H)
    (cl : CH →ₗ[ℚ] H) (hdg : Submodule ℚ H) (γ : H),
    (∀ z, cl z ∈ hdg) ∧ γ ∈ hdg ∧ ∀ z, cl z ≠ γ

/-- Paper statement for `Hodge.InterfaceObstructions.clayDisproofTerm_interface_inhabited`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "There are strings $s$ and $t$, natural numbers $n$ and $k$, $\mathbb{Q}$-vector spaces $\mathrm{CH}$ and $H$ in Lean's lowest universe, a linear map $\cl\colon\mathrm{CH}\to H$, a subspace $\Hdg\subseteq H$ with $\cl(z)\in\Hdg$ for all $z$, and a class $\gamma\in\Hdg$ with $\cl(z)\neq\gamma$ for all $z$."
-/
def paper_claim_clay_term : Prop :=
  ∃ (_s _t : String) (_n _k : ℕ) (CH H : Type) (_ : AddCommGroup CH) (_ : Module ℚ CH)
    (_ : AddCommGroup H) (_ : Module ℚ H) (cl : CH →ₗ[ℚ] H) (hdg : Submodule ℚ H) (γ : H),
    (∀ z, cl z ∈ hdg) ∧ γ ∈ hdg ∧ ∀ z, cl z ≠ γ

/-- Paper statement for `Hodge.InterfaceObstructions.rational_two_mul_surjective`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "For every $y\in\mathbb{Q}$ there is $x\in\mathbb{Q}$ with $x\cdot2=y$."
-/
def paper_claim_two_mul : Prop :=
  ∀ y : ℚ, ∃ x : ℚ, x * 2 = y

/-- Paper statement for `Hodge.InterfaceObstructions.cycle_map_ne_zero_of_nonzero_class`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "If $\cl\colon Z\to V$ is $\mathbb{Q}$-linear and $\cl(z)\neq0$ for some $z$, then it is not the case that $\cl(w)=0$ for all $w$."
-/
def paper_claim_cycle_map_ne_zero : Prop :=
  ∀ (Z : Type u) (V : Type v) [AddCommGroup Z] [Module ℚ Z] [AddCommGroup V] [Module ℚ V]
    (cl : Z →ₗ[ℚ] V), (∃ z, cl z ≠ 0) → ¬ (∀ w, cl w = 0)

/-- Paper statement for `Hodge.InterfaceObstructions.rational_cycle_map_surjective_of_nonzero_class`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "If $\cl\colon Z\to\mathbb{Q}$ is $\mathbb{Q}$-linear and $\cl(z)\neq0$ for some $z$, then for every $y\in\mathbb{Q}$ there is $w$ with $\cl(w)=y$."
-/
def paper_claim_rank_one_surj : Prop :=
  ∀ (Z : Type u) [AddCommGroup Z] [Module ℚ Z] (cl : Z →ₗ[ℚ] ℚ),
    (∃ z, cl z ≠ 0) → ∀ y : ℚ, ∃ w, cl w = y

/-- Paper statement for `Hodge.Fields123.field1_string`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "The Field-1 label string \texttt{X = V(F) subset P\textasciicircum 5} has 19 characters."
-/
def paper_claim_field1_string : Prop :=
  "X = V(F) subset P^5".length = 19

/-- Paper statement for `Hodge.ClayBlueprint.gadget_does_not_unify`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "There is an \emph{interface} (a type of hosts with a smoothness predicate and, for every host $X$ and degree $k$, types $\mathrm{CH}$ and $H$, a predicate \emph{Hodge} on $H$ and a map $\cl\colon\mathrm{CH}\to H$ all of whose values are Hodge) in which no smooth host carries, in any degree, a Hodge class $\gamma$ with $\cl(z)\neq\gamma$ for all $z$."
-/
def paper_claim_gadget : Prop :=
  ∃ (Var : Type) (smooth : Var → Prop) (CH H : Var → ℕ → Type) (isH : ∀ X k, H X k → Prop)
    (cl : ∀ X k, CH X k → H X k),
    (∀ X k z, isH X k (cl X k z)) ∧ ¬ ∃ X, smooth X ∧ ∃ k γ, isH X k γ ∧ ∀ z, cl X k z ≠ γ

/-- Paper statement for `Hodge.ConjugateFiltration.cl_image_in_hodge_filtration`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "Let $W$ be a set with an element $0$ and a map $w\mapsto\overline{w}$ of $W$ to itself with $\overline{0}=0$, let $k\in\mathbb{N}$, and let $c_p\in W$ ($p\in\mathbb{N}$) be the components of a class of weight $2k$, the component $c_p$ being of type $(p,q)$ with $p+q=2k$. If $c_p=0$ for every $p<k$ (the class lies in $F^k$) and $c_q=\overline{c_p}$ whenever $p+q=2k$ (the class is fixed by complex conjugation), then $c_p=0$ for every type $(p,q)$ with $p+q=2k$ and $p\neq k$: the class is of type $(k,k)$."
-/
def paper_claim_cl_easy_arrow : Prop :=
  ∀ (W : Type) (zero : W) (conj : W → W), conj zero = zero →
    ∀ (k : ℕ) (c : ℕ → W), (∀ p, p < k → c p = zero) →
      (∀ p q, p + q = 2 * k → c q = conj (c p)) →
        ∀ p q, p + q = 2 * k → p ≠ k → c p = zero

/-- Paper statement for `Hodge.ConjugateFiltration.easy_arrow_is_not_the_conjecture`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "There are types $\mathrm{CH}$ and $H$, a predicate \emph{Hodge} on $H$ and a map $\cl\colon\mathrm{CH}\to H$ all of whose values are Hodge, such that not every Hodge class equals $\cl(z)$ for some $z$."
-/
def paper_claim_easy_arrow_converse : Prop :=
  ∃ (CH H : Type) (isH : H → Prop) (cl : CH → H),
    (∀ z, isH (cl z)) ∧ ¬ ∀ γ, isH γ → ∃ z, cl z = γ

/-- Paper statement for `Hodge.HardLefschetz.low_dimension_is_not_a_counterexample_host`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "Let hosts carry a smoothness predicate and a dimension $n(X)\in\mathbb{N}$, and let $P(X,k)$ be any property of a host and a degree. If $P(X,0)$ and $P(X,1)$ hold for every smooth $X$, and $P(X,k)$ holds for every smooth $X$ and every $k$ with $n(X)\le k+1$, then $P(X,k)$ holds for every smooth $X$ with $n(X)\le3$ and every $k$."
-/
def paper_claim_low_dim : Prop :=
  ∀ (Var : Type) (smooth : Var → Prop) (n : Var → ℕ) (P : Var → ℕ → Prop),
    (∀ X, smooth X → P X 0) → (∀ X, smooth X → P X 1) →
    (∀ X k, smooth X → n X ≤ k + 1 → P X k) → ∀ X, smooth X → n X ≤ 3 → ∀ k, P X k

/-- Paper statement for `Hodge.Integrated.L_iso_does_not_block_cl_zero`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "There are families of types $H^m$ and $\mathrm{CH}^k$ ($m,k\in\mathbb{N}$), maps $\cl\colon\mathrm{CH}^k\to H^{2k}$ and bijective maps $L\colon H^m\to H^{m+2}$, and classes $0_m\in H^m$, such that $\cl(z)=0_{2k}$ for all $k$ and $z$, and there is a class $\gamma\in H^4$ with $\gamma\neq0_4$ and $\cl(z)\neq\gamma$ for all $z\in\mathrm{CH}^2$."
-/
def paper_claim_l_iso_cl_zero : Prop :=
  ∃ (H CH : ℕ → Type) (cl : ∀ k, CH k → H (2 * k)) (L : ∀ m, H m → H (m + 2))
    (zero : ∀ m, H m) (γ : H 4),
    (∀ m, Function.Bijective (L m)) ∧ (∀ k z, cl k z = zero (2 * k)) ∧ γ ≠ zero 4 ∧
      ∀ z : CH 2, cl 2 z ≠ γ

/-- Paper statement for `Hodge.FourfoldMiss.no_constructor`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "There are a type of fourfolds and, for every fourfold $X$, a type of classes and a type of surfaces, a surface-class map $[\cdot]$, an addition of classes, a multiplication of classes by rationals $a$ (Lean's \texttt{Std.Internal.Rat}) and a zero class, such that every class of every fourfold equals a finite combination $a_1[S_1]+(a_2[S_2]+(\cdots+(a_r[S_r]+0)))$ of surface classes."
-/
def paper_claim_no_uniform_miss_term : Prop :=
  ∃ (F : Type) (Cls Srf : F → Type) (cyc : ∀ X, Srf X → Cls X) (add : ∀ X, Cls X → Cls X → Cls X)
    (smul : ∀ X, Std.Internal.Rat → Cls X → Cls X) (zero : ∀ X, Cls X),
    ∀ X (γ : Cls X), ∃ zs : List (Std.Internal.Rat × Srf X),
      zs.foldr (fun p acc => add X (smul X p.1 (cyc X p.2)) acc) (zero X) = γ

/-- Paper statement for `Hodge.FourfoldFilter.nontrivial_does_not_kill_Rat`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "Over the rationals $Q$ (Lean's \texttt{Std.Internal.Rat}) there are a predicate \emph{Hodge} on $Q$ and a map $\cl\colon Q\to Q$ such that two distinct elements of $Q$ are Hodge, $\cl(z)=0$ for all $z$, and some Hodge class $\gamma$ satisfies $\cl(z)\neq\gamma$ for all $z$."
-/
def paper_claim_filter_rat : Prop :=
  ∃ (isH : Std.Internal.Rat → Prop) (cl : Std.Internal.Rat → Std.Internal.Rat),
    (∃ v₁ v₂, v₁ ≠ v₂ ∧ isH v₁ ∧ isH v₂) ∧ (∀ z, cl z = 0) ∧ ∃ γ, isH γ ∧ ∀ z, cl z ≠ γ

/-- Paper statement for `Hodge.Geometric.X5_is_a_label`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "There are $\mathbb{Q}$-vector spaces $\mathrm{CH}$ and $H$ in Lean's lowest universe, a linear map $\cl\colon\mathrm{CH}\to H$ and a subspace $\Hdg\subseteq H$ with $\cl(z)\in\Hdg$ for all $z$ and $\Hdg\subseteq\cl(\mathrm{CH})$; and there are such data with $\Hdg\not\subseteq\cl(\mathrm{CH})$."
-/
def paper_claim_x5_label : Prop :=
  (∃ (CH H : Type) (_ : AddCommGroup CH) (_ : Module ℚ CH) (_ : AddCommGroup H) (_ : Module ℚ H)
      (cl : CH →ₗ[ℚ] H) (hdg : Submodule ℚ H), (∀ z, cl z ∈ hdg) ∧ hdg ≤ LinearMap.range cl) ∧
    ∃ (CH H : Type) (_ : AddCommGroup CH) (_ : Module ℚ CH) (_ : AddCommGroup H) (_ : Module ℚ H)
      (cl : CH →ₗ[ℚ] H) (hdg : Submodule ℚ H), (∀ z, cl z ∈ hdg) ∧ ¬ hdg ≤ LinearMap.range cl

/-- Paper statement for `Hodge.ThomSebastiani.thom_sebastiani_tensor`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "Let $R$ be a commutative ring, $f,g\in R$, $A_1,B_1$ square matrices over $R$ (indexed by a finite type) with $A_1B_1=B_1A_1=f\cdot1$, and $A_2,B_2$ square matrices with $A_2B_2=B_2A_2=g\cdot1$. With $\otimes$ the Kronecker product, the block matrices $D=\begin{pmatrix}A_1\otimes1&1\otimes A_2\\-(1\otimes B_2)&B_1\otimes1\end{pmatrix}$ and $E=\begin{pmatrix}B_1\otimes1&-(1\otimes A_2)\\1\otimes B_2&A_1\otimes1\end{pmatrix}$ satisfy $DE=(f+g)\cdot1$ and $ED=(f+g)\cdot1$."
-/
def paper_claim_thom_sebastiani : Prop :=
  ∀ (R : Type u) [CommRing R] (n : Type v) (m : Type w) [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] (f g : R) (A₁ B₁ : Matrix n n R) (A₂ B₂ : Matrix m m R),
    A₁ * B₁ = f • (1 : Matrix n n R) → B₁ * A₁ = f • (1 : Matrix n n R) →
    A₂ * B₂ = g • (1 : Matrix m m R) → B₂ * A₂ = g • (1 : Matrix m m R) →
    Matrix.fromBlocks (Matrix.kronecker A₁ (1 : Matrix m m R)) (Matrix.kronecker (1 : Matrix n n R) A₂)
        (-Matrix.kronecker (1 : Matrix n n R) B₂) (Matrix.kronecker B₁ (1 : Matrix m m R)) *
      Matrix.fromBlocks (Matrix.kronecker B₁ (1 : Matrix m m R)) (-Matrix.kronecker (1 : Matrix n n R) A₂)
        (Matrix.kronecker (1 : Matrix n n R) B₂) (Matrix.kronecker A₁ (1 : Matrix m m R)) = (f + g) • 1 ∧
    Matrix.fromBlocks (Matrix.kronecker B₁ (1 : Matrix m m R)) (-Matrix.kronecker (1 : Matrix n n R) A₂)
        (Matrix.kronecker (1 : Matrix n n R) B₂) (Matrix.kronecker A₁ (1 : Matrix m m R)) *
      Matrix.fromBlocks (Matrix.kronecker A₁ (1 : Matrix m m R)) (Matrix.kronecker (1 : Matrix n n R) A₂)
        (-Matrix.kronecker (1 : Matrix n n R) B₂) (Matrix.kronecker B₁ (1 : Matrix m m R)) = (f + g) • 1

/-- Paper statement for `Hodge.LowDimensionCores.locallyConstant_eq_sum_components`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "Let $X$ be a compact, locally connected topological space and $f\colon X\to\mathbb{Q}$ a locally constant function. Then there is a finite set $S\subseteq X$ of points lying in pairwise distinct connected components, such that the components $C(y)$, $y\in S$, cover $X$ and $f=\sum_{y\in S}f(y)\,\mathbf{1}_{C(y)}$, where $\mathbf{1}_C$ is the indicator function of $C$."
-/
def paper_claim_h0_components : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [LocallyConnectedSpace X] (f : X → ℚ),
    IsLocallyConstant f → ∃ S : Finset X,
      (∀ x, ∃ y ∈ S, x ∈ connectedComponent y) ∧
      (∀ y ∈ S, ∀ y' ∈ S, connectedComponent y = connectedComponent y' → y = y') ∧
      ∀ x, f x = ∑ y ∈ S, f y * (connectedComponent y).indicator (fun _ => (1 : ℚ)) x

/-- Paper statement for `Hodge.LowDimensionCores.exp_surjective_on_nonvanishing_germs`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "Let $E$ be a normed space over $\mathbb{C}$, $z_0\in E$, and $g\colon E\to\mathbb{C}$ analytic at $z_0$ with $g(z_0)\neq0$. Then there is $h\colon E\to\mathbb{C}$, analytic at $z_0$, with $\exp(h(z))=g(z)$ for all $z$ in a neighbourhood of $z_0$."
-/
def paper_claim_exp_germs : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (z₀ : E),
    AnalyticAt ℂ g z₀ → g z₀ ≠ 0 →
      ∃ h : E → ℂ, AnalyticAt ℂ h z₀ ∧ ∀ᶠ z in nhds z₀, Complex.exp (h z) = g z

/-- Paper statement for `Hodge.LowDimensionCores.hard_lefschetz_of_sl2`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "Let $K$ be a field of characteristic $0$, $V$ a finite-dimensional $K$-vector space, and $H,L,\Lambda$ linear endomorphisms of $V$ with $HL-LH=2L$, $H\Lambda-\Lambda H=-2\Lambda$ and $L\Lambda-\Lambda L=H$. For $\mu\in K$ let $V_\mu=\{v\in V: Hv=\mu v\}$. Then for every $k\in\mathbb{N}$ the map $L^k$ sends $V_{-k}$ into $V_k$, and this map $V_{-k}\to V_k$ is bijective."
-/
def paper_claim_sl2_lefschetz : Prop :=
  ∀ (K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (H L Λ : V →ₗ[K] V),
    (∀ v, H (L v) - L (H v) = (2 : K) • L v) →
    (∀ v, H (Λ v) - Λ (H v) = -((2 : K) • Λ v)) →
    (∀ v, L (Λ v) - Λ (L v) = H v) →
    ∀ k : ℕ,
      (∀ v, H v = (-(k : K)) • v → H ((L ^ k) v) = (k : K) • (L ^ k) v) ∧
      (∀ v v', H v = (-(k : K)) • v → H v' = (-(k : K)) • v' → (L ^ k) v = (L ^ k) v' → v = v') ∧
      (∀ w, H w = (k : K) • w → ∃ v, H v = (-(k : K)) • v ∧ (L ^ k) v = w)

/-- Paper-side iterate (Section 3, Sharp Threshold of the Graded Weil Interface): for a family of
`ℚ`-linear maps `L k : E k → E (k + 1)`, the `m`-fold composite `E k → E (k + m)`, with the
identity for `m = 0`. -/
def weilPow (E : ℕ → Type) [∀ k, AddCommGroup (E k)] [∀ k, Module ℚ (E k)]
    (L : ∀ k, E k →ₗ[ℚ] E (k + 1)) (k : ℕ) : (m : ℕ) → E k →ₗ[ℚ] E (k + m)
  | 0 => LinearMap.id
  | m + 1 => (L (k + m)).comp (weilPow E L k m)

/-- Paper-side transcription of "graded Weil datum of dimension `n`" (Section 3, Sharp Threshold
of the Graded Weil Interface). Written from the paper's definition, field by field; the four
assumed conditions are `hardL` (HL), `invL` (IL), `deg0` (D0) and `deg1` (D1). -/
structure WeilDatum (n : ℕ) where
  CH : ℕ → Type
  H : ℕ → Type
  [addCH : ∀ k, AddCommGroup (CH k)]
  [modCH : ∀ k, Module ℚ (CH k)]
  [addH : ∀ k, AddCommGroup (H k)]
  [modH : ∀ k, Module ℚ (H k)]
  finDim : ∀ k, FiniteDimensional ℚ (H k)
  hdg : ∀ k, Submodule ℚ (H k)
  cl : ∀ k, CH k →ₗ[ℚ] H k
  cl_mem : ∀ k z, cl k z ∈ hdg k
  vanH : ∀ k, n < k → Subsingleton (H k)
  vanCH : ∀ k, n < k → Subsingleton (CH k)
  fund : CH 0
  cl_fund : cl 0 fund ≠ 0
  hyp : CH 1
  LH : ∀ k, H k →ₗ[ℚ] H (k + 1)
  LCH : ∀ k, CH k →ₗ[ℚ] CH (k + 1)
  comm : ∀ k z, cl (k + 1) (LCH k z) = LH k (cl k z)
  LH_mem : ∀ k γ, γ ∈ hdg k → LH k γ ∈ hdg (k + 1)
  trace : H n ≃ₗ[ℚ] ℚ
  pair : ∀ k, k ≤ n → H k →ₗ[ℚ] (H (n - k) →ₗ[ℚ] ℚ)
  pair_inj : ∀ k (hk : k ≤ n), Function.Injective (pair k hk)
  hardL : ∀ k (hk : 2 * k ≤ n), ∃ e : H k ≃ₗ[ℚ] H (n - k),
    ∀ γ, (by omega : k + (n - 2 * k) = n - k) ▸ weilPow H LH k (n - 2 * k) γ = e γ
  invL : ∀ k (hk1 : k ≤ 1) (hk2 : 2 * k ≤ n) (γ : H (n - k)), γ ∈ hdg (n - k) →
    ∃ α ∈ hdg k, (by omega : k + (n - 2 * k) = n - k) ▸ weilPow H LH k (n - 2 * k) α = γ
  deg0 : ∀ γ ∈ hdg 0, ∃ z, cl 0 z = γ
  deg1 : ∀ γ ∈ hdg 1, ∃ z, cl 1 z = γ

attribute [instance] WeilDatum.addCH WeilDatum.modCH WeilDatum.addH WeilDatum.modH

/-- Paper statement for `Hodge.Interface.ch0_nontrivial`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "A graded Weil datum of dimension $n\in\mathbb{N}$ consists of $\mathbb{Q}$-vector spaces $\mathrm{CH}^k$ and $H^k$ ($k\in\mathbb{N}$, all in Lean's lowest universe, each $H^k$ finite-dimensional), subspaces $\Hdg^k\subseteq H^k$, linear maps $\cl_k\colon\mathrm{CH}^k\to H^k$ with values in $\Hdg^k$, linear maps $L_k\colon H^k\to H^{k+1}$ and $L'_k\colon\mathrm{CH}^k\to\mathrm{CH}^{k+1}$ with $\cl_{k+1}\circ L'_k=L_k\circ\cl_k$ and $L_k(\Hdg^k)\subseteq\Hdg^{k+1}$, such that $H^k$ and $\mathrm{CH}^k$ have at most one element for $k>n$, together with a class $[X]\in\mathrm{CH}^0$ with $\cl_0[X]\neq0$, a class $h\in\mathrm{CH}^1$, a linear isomorphism $H^n\cong\mathbb{Q}$ and, for $k\le n$, an injective linear map $H^k\to\mathrm{Hom}(H^{n-k},\mathbb{Q})$, satisfying four assumed conditions: (HL) for $2k\le n$ the iterate $L^{n-2k}\colon H^k\to H^{n-k}$ is a linear isomorphism; (IL) for $k\le1$ and $2k\le n$ every class of $\Hdg^{n-k}$ is $L^{n-2k}(\alpha)$ for some $\alpha\in\Hdg^k$; (D0) every class of $\Hdg^0$ is $\cl_0(z)$ for some $z$; (D1) every class of $\Hdg^1$ is $\cl_1(z)$ for some $z$. Here $L^m\colon H^k\to H^{k+m}$ is the $m$-fold composite $L_{k+m-1}\circ\cdots\circ L_k$ ($L^0$ is the identity), $L'^m$ is defined in the same way, and $H^{k+m}$ is read as $H^{n-k}$ when $k+m=n-k$."
@quote: "In every graded Weil datum, $\mathrm{CH}^0$ is nontrivial."
-/
def paper_claim_weil_ch0 : Prop :=
  ∀ (n : ℕ) (D : WeilDatum n), Nontrivial (D.CH 0)

/-- Paper statement for `Hodge.Interface.cl_comm_iterL`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "Let $E^k$ and $F^k$ ($k\in\mathbb{N}$) be $\mathbb{Q}$-vector spaces in Lean's lowest universe with linear maps $L_k\colon E^k\to E^{k+1}$, $L'_k\colon F^k\to F^{k+1}$ and $c_k\colon F^k\to E^k$ such that $c_{k+1}\circ L'_k=L_k\circ c_k$ for all $k$. Then $c_{k+m}(L'^m z)=L^m(c_k z)$ for all $k$, $m$ and $z\in F^k$, where $L^m$ and $L'^m$ are the $m$-fold composites."
-/
def paper_claim_weil_cl_comm : Prop :=
  ∀ (E F : ℕ → Type) [∀ k, AddCommGroup (E k)] [∀ k, Module ℚ (E k)]
    [∀ k, AddCommGroup (F k)] [∀ k, Module ℚ (F k)]
    (L : ∀ k, E k →ₗ[ℚ] E (k + 1)) (L' : ∀ k, F k →ₗ[ℚ] F (k + 1)) (c : ∀ k, F k →ₗ[ℚ] E k),
    (∀ k z, c (k + 1) (L' k z) = L k (c k z)) →
      ∀ (k m : ℕ) (z : F k), c (k + m) (weilPow F L' k m z) = weilPow E L k m (c k z)

/-- Paper statement for `Hodge.Interface.hodge_true_in_dim_le_three`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "A graded Weil datum of dimension $n\in\mathbb{N}$ consists of $\mathbb{Q}$-vector spaces $\mathrm{CH}^k$ and $H^k$ ($k\in\mathbb{N}$, all in Lean's lowest universe, each $H^k$ finite-dimensional), subspaces $\Hdg^k\subseteq H^k$, linear maps $\cl_k\colon\mathrm{CH}^k\to H^k$ with values in $\Hdg^k$, linear maps $L_k\colon H^k\to H^{k+1}$ and $L'_k\colon\mathrm{CH}^k\to\mathrm{CH}^{k+1}$ with $\cl_{k+1}\circ L'_k=L_k\circ\cl_k$ and $L_k(\Hdg^k)\subseteq\Hdg^{k+1}$, such that $H^k$ and $\mathrm{CH}^k$ have at most one element for $k>n$, together with a class $[X]\in\mathrm{CH}^0$ with $\cl_0[X]\neq0$, a class $h\in\mathrm{CH}^1$, a linear isomorphism $H^n\cong\mathbb{Q}$ and, for $k\le n$, an injective linear map $H^k\to\mathrm{Hom}(H^{n-k},\mathbb{Q})$, satisfying four assumed conditions: (HL) for $2k\le n$ the iterate $L^{n-2k}\colon H^k\to H^{n-k}$ is a linear isomorphism; (IL) for $k\le1$ and $2k\le n$ every class of $\Hdg^{n-k}$ is $L^{n-2k}(\alpha)$ for some $\alpha\in\Hdg^k$; (D0) every class of $\Hdg^0$ is $\cl_0(z)$ for some $z$; (D1) every class of $\Hdg^1$ is $\cl_1(z)$ for some $z$. Here $L^m\colon H^k\to H^{k+m}$ is the $m$-fold composite $L_{k+m-1}\circ\cdots\circ L_k$ ($L^0$ is the identity), $L'^m$ is defined in the same way, and $H^{k+m}$ is read as $H^{n-k}$ when $k+m=n-k$."
@quote: "For every graded Weil datum of dimension $n\le3$, every $k\le n$ and every $\gamma\in\Hdg^k$ there is $z\in\mathrm{CH}^k$ with $\cl_k(z)=\gamma$."
-/
def paper_claim_weil_dim_le_three : Prop :=
  ∀ (n : ℕ) (D : WeilDatum n), n ≤ 3 → ∀ k, k ≤ n → ∀ γ ∈ D.hdg k, ∃ z, D.cl k z = γ

/-- Paper statement for `Hodge.Interface.low_dim_disproof_isEmpty`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "A graded Weil datum of dimension $n\in\mathbb{N}$ consists of $\mathbb{Q}$-vector spaces $\mathrm{CH}^k$ and $H^k$ ($k\in\mathbb{N}$, all in Lean's lowest universe, each $H^k$ finite-dimensional), subspaces $\Hdg^k\subseteq H^k$, linear maps $\cl_k\colon\mathrm{CH}^k\to H^k$ with values in $\Hdg^k$, linear maps $L_k\colon H^k\to H^{k+1}$ and $L'_k\colon\mathrm{CH}^k\to\mathrm{CH}^{k+1}$ with $\cl_{k+1}\circ L'_k=L_k\circ\cl_k$ and $L_k(\Hdg^k)\subseteq\Hdg^{k+1}$, such that $H^k$ and $\mathrm{CH}^k$ have at most one element for $k>n$, together with a class $[X]\in\mathrm{CH}^0$ with $\cl_0[X]\neq0$, a class $h\in\mathrm{CH}^1$, a linear isomorphism $H^n\cong\mathbb{Q}$ and, for $k\le n$, an injective linear map $H^k\to\mathrm{Hom}(H^{n-k},\mathbb{Q})$, satisfying four assumed conditions: (HL) for $2k\le n$ the iterate $L^{n-2k}\colon H^k\to H^{n-k}$ is a linear isomorphism; (IL) for $k\le1$ and $2k\le n$ every class of $\Hdg^{n-k}$ is $L^{n-2k}(\alpha)$ for some $\alpha\in\Hdg^k$; (D0) every class of $\Hdg^0$ is $\cl_0(z)$ for some $z$; (D1) every class of $\Hdg^1$ is $\cl_1(z)$ for some $z$. Here $L^m\colon H^k\to H^{k+m}$ is the $m$-fold composite $L_{k+m-1}\circ\cdots\circ L_k$ ($L^0$ is the identity), $L'^m$ is defined in the same way, and $H^{k+m}$ is read as $H^{n-k}$ when $k+m=n-k$."
@quote: "There is no graded Weil datum of dimension $n\le3$ with a degree $k\le n$ and a class $\gamma\in\Hdg^k$ with $\cl_k(z)\neq\gamma$ for all $z$."
-/
def paper_claim_weil_low_dim_empty : Prop :=
  ¬ ∃ (n : ℕ) (D : WeilDatum n) (k : ℕ) (γ : D.H k),
    n ≤ 3 ∧ k ≤ n ∧ γ ∈ D.hdg k ∧ ∀ z, D.cl k z ≠ γ

/-- Paper statement for `Hodge.Interface.min_counterexample_bounds`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "A graded Weil datum of dimension $n\in\mathbb{N}$ consists of $\mathbb{Q}$-vector spaces $\mathrm{CH}^k$ and $H^k$ ($k\in\mathbb{N}$, all in Lean's lowest universe, each $H^k$ finite-dimensional), subspaces $\Hdg^k\subseteq H^k$, linear maps $\cl_k\colon\mathrm{CH}^k\to H^k$ with values in $\Hdg^k$, linear maps $L_k\colon H^k\to H^{k+1}$ and $L'_k\colon\mathrm{CH}^k\to\mathrm{CH}^{k+1}$ with $\cl_{k+1}\circ L'_k=L_k\circ\cl_k$ and $L_k(\Hdg^k)\subseteq\Hdg^{k+1}$, such that $H^k$ and $\mathrm{CH}^k$ have at most one element for $k>n$, together with a class $[X]\in\mathrm{CH}^0$ with $\cl_0[X]\neq0$, a class $h\in\mathrm{CH}^1$, a linear isomorphism $H^n\cong\mathbb{Q}$ and, for $k\le n$, an injective linear map $H^k\to\mathrm{Hom}(H^{n-k},\mathbb{Q})$, satisfying four assumed conditions: (HL) for $2k\le n$ the iterate $L^{n-2k}\colon H^k\to H^{n-k}$ is a linear isomorphism; (IL) for $k\le1$ and $2k\le n$ every class of $\Hdg^{n-k}$ is $L^{n-2k}(\alpha)$ for some $\alpha\in\Hdg^k$; (D0) every class of $\Hdg^0$ is $\cl_0(z)$ for some $z$; (D1) every class of $\Hdg^1$ is $\cl_1(z)$ for some $z$. Here $L^m\colon H^k\to H^{k+m}$ is the $m$-fold composite $L_{k+m-1}\circ\cdots\circ L_k$ ($L^0$ is the identity), $L'^m$ is defined in the same way, and $H^{k+m}$ is read as $H^{n-k}$ when $k+m=n-k$."
@quote: "If a graded Weil datum of dimension $n$ has a degree $k\le n$ and a class $\gamma\in\Hdg^k$ with $\cl_k(z)\neq\gamma$ for all $z$, then $4\le n$, $2\le k$ and $k+2\le n$."
-/
def paper_claim_weil_min_bounds : Prop :=
  ∀ (n : ℕ) (D : WeilDatum n) (k : ℕ) (γ : D.H k),
    k ≤ n → γ ∈ D.hdg k → (∀ z, D.cl k z ≠ γ) → 4 ≤ n ∧ 2 ≤ k ∧ k + 2 ≤ n

/-- Paper statement for `Hodge.Interface.fourfold_codim2_inhabited_under_weil_axioms`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "A graded Weil datum of dimension $n\in\mathbb{N}$ consists of $\mathbb{Q}$-vector spaces $\mathrm{CH}^k$ and $H^k$ ($k\in\mathbb{N}$, all in Lean's lowest universe, each $H^k$ finite-dimensional), subspaces $\Hdg^k\subseteq H^k$, linear maps $\cl_k\colon\mathrm{CH}^k\to H^k$ with values in $\Hdg^k$, linear maps $L_k\colon H^k\to H^{k+1}$ and $L'_k\colon\mathrm{CH}^k\to\mathrm{CH}^{k+1}$ with $\cl_{k+1}\circ L'_k=L_k\circ\cl_k$ and $L_k(\Hdg^k)\subseteq\Hdg^{k+1}$, such that $H^k$ and $\mathrm{CH}^k$ have at most one element for $k>n$, together with a class $[X]\in\mathrm{CH}^0$ with $\cl_0[X]\neq0$, a class $h\in\mathrm{CH}^1$, a linear isomorphism $H^n\cong\mathbb{Q}$ and, for $k\le n$, an injective linear map $H^k\to\mathrm{Hom}(H^{n-k},\mathbb{Q})$, satisfying four assumed conditions: (HL) for $2k\le n$ the iterate $L^{n-2k}\colon H^k\to H^{n-k}$ is a linear isomorphism; (IL) for $k\le1$ and $2k\le n$ every class of $\Hdg^{n-k}$ is $L^{n-2k}(\alpha)$ for some $\alpha\in\Hdg^k$; (D0) every class of $\Hdg^0$ is $\cl_0(z)$ for some $z$; (D1) every class of $\Hdg^1$ is $\cl_1(z)$ for some $z$. Here $L^m\colon H^k\to H^{k+m}$ is the $m$-fold composite $L_{k+m-1}\circ\cdots\circ L_k$ ($L^0$ is the identity), $L'^m$ is defined in the same way, and $H^{k+m}$ is read as $H^{n-k}$ when $k+m=n-k$."
@quote: "There is a graded Weil datum of dimension $4$ with a class $\gamma\in\Hdg^2$ such that $\cl_2(z)\neq\gamma$ for all $z\in\mathrm{CH}^2$."
-/
def paper_claim_weil_fourfold_model : Prop :=
  ∃ (D : WeilDatum 4) (γ : D.H 2), γ ∈ D.hdg 2 ∧ ∀ z, D.cl 2 z ≠ γ

/-- Paper statement for `Hodge.Interface.dim4_codim2_not_forced_by_interface`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "A graded Weil datum of dimension $n\in\mathbb{N}$ consists of $\mathbb{Q}$-vector spaces $\mathrm{CH}^k$ and $H^k$ ($k\in\mathbb{N}$, all in Lean's lowest universe, each $H^k$ finite-dimensional), subspaces $\Hdg^k\subseteq H^k$, linear maps $\cl_k\colon\mathrm{CH}^k\to H^k$ with values in $\Hdg^k$, linear maps $L_k\colon H^k\to H^{k+1}$ and $L'_k\colon\mathrm{CH}^k\to\mathrm{CH}^{k+1}$ with $\cl_{k+1}\circ L'_k=L_k\circ\cl_k$ and $L_k(\Hdg^k)\subseteq\Hdg^{k+1}$, such that $H^k$ and $\mathrm{CH}^k$ have at most one element for $k>n$, together with a class $[X]\in\mathrm{CH}^0$ with $\cl_0[X]\neq0$, a class $h\in\mathrm{CH}^1$, a linear isomorphism $H^n\cong\mathbb{Q}$ and, for $k\le n$, an injective linear map $H^k\to\mathrm{Hom}(H^{n-k},\mathbb{Q})$, satisfying four assumed conditions: (HL) for $2k\le n$ the iterate $L^{n-2k}\colon H^k\to H^{n-k}$ is a linear isomorphism; (IL) for $k\le1$ and $2k\le n$ every class of $\Hdg^{n-k}$ is $L^{n-2k}(\alpha)$ for some $\alpha\in\Hdg^k$; (D0) every class of $\Hdg^0$ is $\cl_0(z)$ for some $z$; (D1) every class of $\Hdg^1$ is $\cl_1(z)$ for some $z$. Here $L^m\colon H^k\to H^{k+m}$ is the $m$-fold composite $L_{k+m-1}\circ\cdots\circ L_k$ ($L^0$ is the identity), $L'^m$ is defined in the same way, and $H^{k+m}$ is read as $H^{n-k}$ when $k+m=n-k$."
@quote: "It is not the case that in every graded Weil datum of dimension $4$ every class $\gamma\in\Hdg^2$ equals $\cl_2(z)$ for some $z$."
-/
def paper_claim_weil_dim4_not_forced : Prop :=
  ¬ ∀ (D : WeilDatum 4), ∀ γ ∈ D.hdg 2, ∃ z, D.cl 2 z = γ

/-- Paper statement for `Hodge.Interface.weil_axioms_sharp_threshold`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "A graded Weil datum of dimension $n\in\mathbb{N}$ consists of $\mathbb{Q}$-vector spaces $\mathrm{CH}^k$ and $H^k$ ($k\in\mathbb{N}$, all in Lean's lowest universe, each $H^k$ finite-dimensional), subspaces $\Hdg^k\subseteq H^k$, linear maps $\cl_k\colon\mathrm{CH}^k\to H^k$ with values in $\Hdg^k$, linear maps $L_k\colon H^k\to H^{k+1}$ and $L'_k\colon\mathrm{CH}^k\to\mathrm{CH}^{k+1}$ with $\cl_{k+1}\circ L'_k=L_k\circ\cl_k$ and $L_k(\Hdg^k)\subseteq\Hdg^{k+1}$, such that $H^k$ and $\mathrm{CH}^k$ have at most one element for $k>n$, together with a class $[X]\in\mathrm{CH}^0$ with $\cl_0[X]\neq0$, a class $h\in\mathrm{CH}^1$, a linear isomorphism $H^n\cong\mathbb{Q}$ and, for $k\le n$, an injective linear map $H^k\to\mathrm{Hom}(H^{n-k},\mathbb{Q})$, satisfying four assumed conditions: (HL) for $2k\le n$ the iterate $L^{n-2k}\colon H^k\to H^{n-k}$ is a linear isomorphism; (IL) for $k\le1$ and $2k\le n$ every class of $\Hdg^{n-k}$ is $L^{n-2k}(\alpha)$ for some $\alpha\in\Hdg^k$; (D0) every class of $\Hdg^0$ is $\cl_0(z)$ for some $z$; (D1) every class of $\Hdg^1$ is $\cl_1(z)$ for some $z$. Here $L^m\colon H^k\to H^{k+m}$ is the $m$-fold composite $L_{k+m-1}\circ\cdots\circ L_k$ ($L^0$ is the identity), $L'^m$ is defined in the same way, and $H^{k+m}$ is read as $H^{n-k}$ when $k+m=n-k$."
@quote: "The following three statements hold together: if a graded Weil datum of dimension $n$ has a degree $k\le n$ and a class $\gamma\in\Hdg^k$ with $\cl_k(z)\neq\gamma$ for all $z$, then $4\le n$, $2\le k$ and $k+2\le n$; for no $m\le3$ is there a graded Weil datum of dimension $m$ with a degree $k\le m$ and a class $\gamma\in\Hdg^k$ with $\cl_k(z)\neq\gamma$ for all $z$; and there is a graded Weil datum of dimension $4$ with a class $\gamma\in\Hdg^2$ such that $\cl_2(z)\neq\gamma$ for all $z$."
-/
def paper_claim_weil_sharp_threshold : Prop :=
  (∀ (n : ℕ) (D : WeilDatum n) (k : ℕ) (γ : D.H k),
      k ≤ n → γ ∈ D.hdg k → (∀ z, D.cl k z ≠ γ) → 4 ≤ n ∧ 2 ≤ k ∧ k + 2 ≤ n) ∧
    (∀ m, m ≤ 3 → ¬ ∃ (D : WeilDatum m) (k : ℕ) (γ : D.H k),
      k ≤ m ∧ γ ∈ D.hdg k ∧ ∀ z, D.cl k z ≠ γ) ∧
    (∃ (D : WeilDatum 4) (γ : D.H 2), γ ∈ D.hdg 2 ∧ ∀ z, D.cl 2 z ≠ γ)

/-- Paper statement for `Hodge.Interface.zero_is_algebraic`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "A graded Weil datum of dimension $n\in\mathbb{N}$ consists of $\mathbb{Q}$-vector spaces $\mathrm{CH}^k$ and $H^k$ ($k\in\mathbb{N}$, all in Lean's lowest universe, each $H^k$ finite-dimensional), subspaces $\Hdg^k\subseteq H^k$, linear maps $\cl_k\colon\mathrm{CH}^k\to H^k$ with values in $\Hdg^k$, linear maps $L_k\colon H^k\to H^{k+1}$ and $L'_k\colon\mathrm{CH}^k\to\mathrm{CH}^{k+1}$ with $\cl_{k+1}\circ L'_k=L_k\circ\cl_k$ and $L_k(\Hdg^k)\subseteq\Hdg^{k+1}$, such that $H^k$ and $\mathrm{CH}^k$ have at most one element for $k>n$, together with a class $[X]\in\mathrm{CH}^0$ with $\cl_0[X]\neq0$, a class $h\in\mathrm{CH}^1$, a linear isomorphism $H^n\cong\mathbb{Q}$ and, for $k\le n$, an injective linear map $H^k\to\mathrm{Hom}(H^{n-k},\mathbb{Q})$, satisfying four assumed conditions: (HL) for $2k\le n$ the iterate $L^{n-2k}\colon H^k\to H^{n-k}$ is a linear isomorphism; (IL) for $k\le1$ and $2k\le n$ every class of $\Hdg^{n-k}$ is $L^{n-2k}(\alpha)$ for some $\alpha\in\Hdg^k$; (D0) every class of $\Hdg^0$ is $\cl_0(z)$ for some $z$; (D1) every class of $\Hdg^1$ is $\cl_1(z)$ for some $z$. Here $L^m\colon H^k\to H^{k+m}$ is the $m$-fold composite $L_{k+m-1}\circ\cdots\circ L_k$ ($L^0$ is the identity), $L'^m$ is defined in the same way, and $H^{k+m}$ is read as $H^{n-k}$ when $k+m=n-k$."
@quote: "In every graded Weil datum, for every $k$ there is $z\in\mathrm{CH}^k$ with $\cl_k(z)=0$."
-/
def paper_claim_weil_zero_alg : Prop :=
  ∀ (n : ℕ) (D : WeilDatum n) (k : ℕ), ∃ z, D.cl k z = 0

/-- Paper statement for `Hodge.Interface.hyperplane_power_is_algebraic`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "A graded Weil datum of dimension $n\in\mathbb{N}$ consists of $\mathbb{Q}$-vector spaces $\mathrm{CH}^k$ and $H^k$ ($k\in\mathbb{N}$, all in Lean's lowest universe, each $H^k$ finite-dimensional), subspaces $\Hdg^k\subseteq H^k$, linear maps $\cl_k\colon\mathrm{CH}^k\to H^k$ with values in $\Hdg^k$, linear maps $L_k\colon H^k\to H^{k+1}$ and $L'_k\colon\mathrm{CH}^k\to\mathrm{CH}^{k+1}$ with $\cl_{k+1}\circ L'_k=L_k\circ\cl_k$ and $L_k(\Hdg^k)\subseteq\Hdg^{k+1}$, such that $H^k$ and $\mathrm{CH}^k$ have at most one element for $k>n$, together with a class $[X]\in\mathrm{CH}^0$ with $\cl_0[X]\neq0$, a class $h\in\mathrm{CH}^1$, a linear isomorphism $H^n\cong\mathbb{Q}$ and, for $k\le n$, an injective linear map $H^k\to\mathrm{Hom}(H^{n-k},\mathbb{Q})$, satisfying four assumed conditions: (HL) for $2k\le n$ the iterate $L^{n-2k}\colon H^k\to H^{n-k}$ is a linear isomorphism; (IL) for $k\le1$ and $2k\le n$ every class of $\Hdg^{n-k}$ is $L^{n-2k}(\alpha)$ for some $\alpha\in\Hdg^k$; (D0) every class of $\Hdg^0$ is $\cl_0(z)$ for some $z$; (D1) every class of $\Hdg^1$ is $\cl_1(z)$ for some $z$. Here $L^m\colon H^k\to H^{k+m}$ is the $m$-fold composite $L_{k+m-1}\circ\cdots\circ L_k$ ($L^0$ is the identity), $L'^m$ is defined in the same way, and $H^{k+m}$ is read as $H^{n-k}$ when $k+m=n-k$."
@quote: "In every graded Weil datum, for every $k$ there is $z\in\mathrm{CH}^k$ with $\cl_k(z)=L^k(\cl_0[X])$, where $L^k(\cl_0[X])\in H^{0+k}$ is read in $H^k$."
-/
def paper_claim_weil_hyperplane_alg : Prop :=
  ∀ (n : ℕ) (D : WeilDatum n) (k : ℕ),
    ∃ z, D.cl k z = (Nat.zero_add k ▸ weilPow D.H D.LH 0 k (D.cl 0 D.fund))

/-- Paper-side transcription of "Bloch–Srinivas datum on a graded Weil datum `D`" (Section 3, The
Bloch–Srinivas Factorization Field). The assumed condition (BS) is the field `decomp`. -/
structure WeilBSData {n : ℕ} (D : WeilDatum n) where
  P : ℕ → Type
  Q : ℕ → Type
  [addP : ∀ k, AddCommGroup (P k)]
  [modP : ∀ k, Module ℚ (P k)]
  [addQ : ∀ k, AddCommGroup (Q k)]
  [modQ : ∀ k, Module ℚ (Q k)]
  clP : ∀ k, P k →ₗ[ℚ] Q k
  deg : D.CH n →ₗ[ℚ] ℚ
  deg_compat : ∀ z, deg z = D.trace (D.cl n z)
  diag : P n
  act : ∀ k, P n →ₗ[ℚ] (D.H k →ₗ[ℚ] D.H k)
  act_id : ∀ k γ, act k diag γ = γ
  decomp : Function.Injective deg → ∀ k, 1 ≤ k → k ≤ n →
    ∃ (m : ℕ) (E : WeilDatum m) (pushCH : E.CH (k - 1) →ₗ[ℚ] D.CH k)
      (pushH : E.H (k - 1) →ₗ[ℚ] D.H k) (pullH : D.H k →ₗ[ℚ] E.H (k - 1)),
      m < n ∧ (∀ w, D.cl k (pushCH w) = pushH (E.cl (k - 1) w)) ∧
      (∀ γ ∈ D.hdg k, pullH γ ∈ E.hdg (k - 1)) ∧ ∀ γ, pushH (pullH γ) = act k diag γ

attribute [instance] WeilBSData.addP WeilBSData.modP WeilBSData.addQ WeilBSData.modQ

/-- Paper statement for `Hodge.Interface.hodge_fourfold_of_trivial_ch0`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "A Bloch--Srinivas datum on a graded Weil datum $D$ of dimension $n$ consists of $\mathbb{Q}$-vector spaces $P^k$ and $Q^k$ ($k\in\mathbb{N}$, in Lean's lowest universe) with linear maps $P^k\to Q^k$, a linear map $\deg\colon\mathrm{CH}^n\to\mathbb{Q}$ with $\deg(z)$ equal to the image of $\cl_n(z)$ under $H^n\cong\mathbb{Q}$, a class $\Delta\in P^n$, and linear maps $a_k\colon P^n\to\mathrm{Hom}(H^k,H^k)$ with $a_k(\Delta)$ the identity, satisfying the assumed condition (BS): if $\deg$ is injective then for every $k$ with $1\le k\le n$ there are a graded Weil datum $E$ of some dimension $m<n$ and linear maps $p_*\colon\mathrm{CH}^{k-1}_E\to\mathrm{CH}^k$, $p_*\colon H^{k-1}_E\to H^k$ and $p^*\colon H^k\to H^{k-1}_E$ with $\cl_k\circ p_*=p_*\circ\cl^E_{k-1}$, $p^*(\Hdg^k)\subseteq\Hdg^{k-1}_E$ and $p_*\circ p^*=a_k(\Delta)$."
@quote: "Assuming the Bloch--Srinivas factorization condition (BS): for every graded Weil datum of dimension $4$ with a Bloch--Srinivas datum whose map $\deg$ is injective, every $\gamma\in\Hdg^2$ equals $\cl_2(z)$ for some $z$."
-/
def paper_claim_bs_fourfold : Prop :=
  ∀ (D : WeilDatum 4) (B : WeilBSData D), Function.Injective B.deg →
    ∀ γ ∈ D.hdg 2, ∃ z, D.cl 2 z = γ

/-- Paper statement for `Hodge.Interface.no_bloch_srinivas_of_missed_class`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "A Bloch--Srinivas datum on a graded Weil datum $D$ of dimension $n$ consists of $\mathbb{Q}$-vector spaces $P^k$ and $Q^k$ ($k\in\mathbb{N}$, in Lean's lowest universe) with linear maps $P^k\to Q^k$, a linear map $\deg\colon\mathrm{CH}^n\to\mathbb{Q}$ with $\deg(z)$ equal to the image of $\cl_n(z)$ under $H^n\cong\mathbb{Q}$, a class $\Delta\in P^n$, and linear maps $a_k\colon P^n\to\mathrm{Hom}(H^k,H^k)$ with $a_k(\Delta)$ the identity, satisfying the assumed condition (BS): if $\deg$ is injective then for every $k$ with $1\le k\le n$ there are a graded Weil datum $E$ of some dimension $m<n$ and linear maps $p_*\colon\mathrm{CH}^{k-1}_E\to\mathrm{CH}^k$, $p_*\colon H^{k-1}_E\to H^k$ and $p^*\colon H^k\to H^{k-1}_E$ with $\cl_k\circ p_*=p_*\circ\cl^E_{k-1}$, $p^*(\Hdg^k)\subseteq\Hdg^{k-1}_E$ and $p_*\circ p^*=a_k(\Delta)$."
@quote: "A graded Weil datum of dimension $4$ for which $z\mapsto(\text{image of }\cl_4(z)\text{ under }H^4\cong\mathbb{Q})$ is injective and which has a class $\gamma\in\Hdg^2$ with $\cl_2(z)\neq\gamma$ for all $z$ carries no Bloch--Srinivas datum."
-/
def paper_claim_bs_no_data : Prop :=
  ∀ (D : WeilDatum 4), Function.Injective (fun z => D.trace (D.cl 4 z)) →
    ∀ γ ∈ D.hdg 2, (∀ z, D.cl 2 z ≠ γ) → IsEmpty (WeilBSData D)

/-- Paper statement for `Hodge.Interface.surviving_fourfold_has_nontrivial_ch0`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "A Bloch--Srinivas datum on a graded Weil datum $D$ of dimension $n$ consists of $\mathbb{Q}$-vector spaces $P^k$ and $Q^k$ ($k\in\mathbb{N}$, in Lean's lowest universe) with linear maps $P^k\to Q^k$, a linear map $\deg\colon\mathrm{CH}^n\to\mathbb{Q}$ with $\deg(z)$ equal to the image of $\cl_n(z)$ under $H^n\cong\mathbb{Q}$, a class $\Delta\in P^n$, and linear maps $a_k\colon P^n\to\mathrm{Hom}(H^k,H^k)$ with $a_k(\Delta)$ the identity, satisfying the assumed condition (BS): if $\deg$ is injective then for every $k$ with $1\le k\le n$ there are a graded Weil datum $E$ of some dimension $m<n$ and linear maps $p_*\colon\mathrm{CH}^{k-1}_E\to\mathrm{CH}^k$, $p_*\colon H^{k-1}_E\to H^k$ and $p^*\colon H^k\to H^{k-1}_E$ with $\cl_k\circ p_*=p_*\circ\cl^E_{k-1}$, $p^*(\Hdg^k)\subseteq\Hdg^{k-1}_E$ and $p_*\circ p^*=a_k(\Delta)$."
@quote: "If a graded Weil datum of dimension $4$ has a class $\gamma\in\Hdg^2$ with $\cl_2(z)\neq\gamma$ for all $z$, then for every Bloch--Srinivas datum on it the map $\deg$ is not injective."
-/
def paper_claim_bs_surviving : Prop :=
  ∀ (D : WeilDatum 4) (γ : D.H 2), γ ∈ D.hdg 2 → (∀ z, D.cl 2 z ≠ γ) →
    ∀ B : WeilBSData D, ¬ Function.Injective B.deg

/-- Paper statement for `Hodge.Interface.blochSrinivasData_nonempty_example`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: a9cf7910618d7438179ab1e92296c7b49cd736d869a0a0e19b5e5e55d741810d
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "A Bloch--Srinivas datum on a graded Weil datum $D$ of dimension $n$ consists of $\mathbb{Q}$-vector spaces $P^k$ and $Q^k$ ($k\in\mathbb{N}$, in Lean's lowest universe) with linear maps $P^k\to Q^k$, a linear map $\deg\colon\mathrm{CH}^n\to\mathbb{Q}$ with $\deg(z)$ equal to the image of $\cl_n(z)$ under $H^n\cong\mathbb{Q}$, a class $\Delta\in P^n$, and linear maps $a_k\colon P^n\to\mathrm{Hom}(H^k,H^k)$ with $a_k(\Delta)$ the identity, satisfying the assumed condition (BS): if $\deg$ is injective then for every $k$ with $1\le k\le n$ there are a graded Weil datum $E$ of some dimension $m<n$ and linear maps $p_*\colon\mathrm{CH}^{k-1}_E\to\mathrm{CH}^k$, $p_*\colon H^{k-1}_E\to H^k$ and $p^*\colon H^k\to H^{k-1}_E$ with $\cl_k\circ p_*=p_*\circ\cl^E_{k-1}$, $p^*(\Hdg^k)\subseteq\Hdg^{k-1}_E$ and $p_*\circ p^*=a_k(\Delta)$."
@quote: "There are a graded Weil datum and a Bloch--Srinivas datum on it whose map $\deg$ is injective."
-/
def paper_claim_bs_nonempty : Prop :=
  ∃ (n : ℕ) (D : WeilDatum n) (B : WeilBSData D), Function.Injective B.deg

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

/-- The statement of `Hodge.InterfaceObstructions.clayDisproofTerm_interface_inhabited`, in the development's own definitions. -/
def formal_claim_clay_term : Prop :=
  Nonempty Hodge.Geometric.ClayDisproofTerm

theorem intended_correspondence_clay_term :
    formal_claim_clay_term ↔ paper_claim_clay_term := by
  constructor
  · rintro ⟨T⟩
    exact ⟨T.X.name, T.X.presentation, T.X.dim, T.k, T.C.CH, T.C.H2k, T.C.addCH, T.C.modCH,
      T.C.addH, T.C.modH, T.C.cl, T.C.hdg, T.γ_Hdg, T.C.cl_isHodge, T.γ_isHodge,
      fun z hz => T.false_of_geometric_miss z hz⟩
  · rintro ⟨s, t, n, k, CH, H, iA, mA, iB, mB, cl, hdg, γ, hcl, hγ, hmiss⟩
    exact ⟨{ X := ⟨s, n, t⟩, k := k,
             C := { CH := CH, H2k := H, addCH := iA, modCH := mA, addH := iB, modH := mB,
                    cl := cl, hdg := hdg, cl_isHodge := hcl },
             γ_Hdg := γ, γ_isHodge := hγ, false_of_geometric_miss := fun z hz => hmiss z hz }⟩

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem clay_term_locked : paper_claim_clay_term :=
  (intended_correspondence_clay_term).mp Hodge.InterfaceObstructions.clayDisproofTerm_interface_inhabited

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

/-- The statement of `Hodge.ClayBlueprint.gadget_does_not_unify`, in the development's own definitions. -/
def formal_claim_gadget : Prop :=
  ∃ B : Hodge.ClayBlueprint.BlueprintData, ¬ Hodge.ClayBlueprint.ClayDisproofStatement B

theorem intended_correspondence_gadget :
    formal_claim_gadget ↔ paper_claim_gadget := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B.ComplexProjectiveVariety, B.IsSmooth, B.RationalChowGroup, B.RationalCohomology,
      fun _ _ γ => B.IsHodgeClass γ, B.geometric_cl, B.geometric_cl_is_hodge, ?_⟩
    rintro ⟨X, hX, k, γ, hγ, hmiss⟩
    exact hB ⟨X, hX, k, γ, hγ, fun z hz => hmiss z hz⟩
  · rintro ⟨Var, smooth, CH, H, isH, cl, hcl, hno⟩
    refine ⟨{ ComplexProjectiveVariety := Var, IsSmooth := smooth, RationalChowGroup := CH,
               RationalCohomology := H, IsHodgeClass := fun {X k} γ => isH X k γ,
               geometric_cl := cl, geometric_cl_is_hodge := hcl }, ?_⟩
    rintro ⟨X, hX, k, γ, hγ, hmiss⟩
    exact hno ⟨X, hX, k, γ, hγ, fun z hz => hmiss z hz⟩

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem gadget_locked : paper_claim_gadget :=
  (intended_correspondence_gadget).mp @Hodge.ClayBlueprint.gadget_does_not_unify

/-- The statement of `Hodge.ConjugateFiltration.cl_image_in_hodge_filtration`, in the development's own definitions. -/
def formal_claim_cl_easy_arrow : Prop :=
  ∀ (W : Type) [Zero W] (conj : W → W), conj 0 = 0 → ∀ (k : Nat) (c : Nat → W),
    (∀ p, p < k → c p = 0) → (∀ p, p ≤ 2 * k → c (2 * k - p) = conj (c p)) →
      ∀ p, p ≤ 2 * k → p ≠ k → c p = 0

theorem intended_correspondence_cl_easy_arrow :
    formal_claim_cl_easy_arrow ↔ paper_claim_cl_easy_arrow := by
  constructor
  · intro h W zero conj hz k c hF hC p q hpq hne
    letI : Zero W := ⟨zero⟩
    exact h W conj hz k c hF (fun p hp => hC p (2 * k - p) (by omega)) p (by omega) hne
  · intro h W _ conj hz k c hF hC p hp hne
    refine h W 0 conj hz k c hF (fun p q hpq => ?_) p (2 * k - p) (by omega) hne
    have h' := hC p (by omega)
    rwa [show 2 * k - p = q by omega] at h'

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem cl_easy_arrow_locked : paper_claim_cl_easy_arrow :=
  (intended_correspondence_cl_easy_arrow).mp @Hodge.ConjugateFiltration.cl_image_in_hodge_filtration

/-- The statement of `Hodge.ConjugateFiltration.easy_arrow_is_not_the_conjecture`, in the development's own definitions. -/
def formal_claim_easy_arrow_converse : Prop :=
  ∃ (B : Hodge.ClayBlueprint.BlueprintData) (X : B.ComplexProjectiveVariety) (hX : B.IsSmooth X)
    (k : Nat), ¬ Hodge.ConjugateFiltration.HodgeConverse B X hX k

theorem intended_correspondence_easy_arrow_converse :
    formal_claim_easy_arrow_converse ↔ paper_claim_easy_arrow_converse := by
  constructor
  · rintro ⟨B, X, _, k, h⟩
    exact ⟨B.RationalChowGroup X k, B.RationalCohomology X k, fun γ => B.IsHodgeClass γ,
      B.geometric_cl X k, B.geometric_cl_is_hodge X k, fun h' => h fun γ hγ => h' γ hγ⟩
  · rintro ⟨CH, H, isH, cl, hcl, hn⟩
    exact ⟨{ ComplexProjectiveVariety := Unit, IsSmooth := fun _ => True,
              RationalChowGroup := fun _ _ => CH, RationalCohomology := fun _ _ => H,
              IsHodgeClass := fun γ => isH γ, geometric_cl := fun _ _ => cl,
              geometric_cl_is_hodge := fun _ _ => hcl }, (), trivial, 0, fun h => hn fun γ hγ => h γ hγ⟩

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem easy_arrow_converse_locked : paper_claim_easy_arrow_converse :=
  (intended_correspondence_easy_arrow_converse).mp @Hodge.ConjugateFiltration.easy_arrow_is_not_the_conjecture

/-- The statement of `Hodge.HardLefschetz.low_dimension_is_not_a_counterexample_host`, in the development's own definitions. -/
def formal_claim_low_dim : Prop :=
  ∀ (B : Hodge.ClayBlueprint.BlueprintData) (dim : B.ComplexProjectiveVariety → Nat),
    (∀ X (hX : B.IsSmooth X), Hodge.ClayBlueprint.ClayHodge B X hX 0) →
    (∀ X (hX : B.IsSmooth X), Hodge.ClayBlueprint.ClayHodge B X hX 1) →
    (∀ X (hX : B.IsSmooth X) (k : Nat), dim X ≤ k + 1 → Hodge.ClayBlueprint.ClayHodge B X hX k) →
    ∀ X (hX : B.IsSmooth X), dim X ≤ 3 → ∀ k, Hodge.ClayBlueprint.ClayHodge B X hX k

theorem intended_correspondence_low_dim :
    formal_claim_low_dim ↔ paper_claim_low_dim := by
  constructor
  · intro h Var smooth n P h0 h1 hh X hX hd k
    let B : Hodge.ClayBlueprint.BlueprintData :=
      { ComplexProjectiveVariety := Var, IsSmooth := smooth,
        RationalChowGroup := fun X k => PLift (P X k), RationalCohomology := fun _ _ => Unit,
        IsHodgeClass := fun _ => True, geometric_cl := fun _ _ _ => (),
        geometric_cl_is_hodge := fun _ _ _ => trivial }
    have ofP : ∀ X (hX : smooth X) k, P X k → Hodge.ClayBlueprint.ClayHodge B X hX k :=
      fun _ _ _ p _ _ => ⟨⟨p⟩, rfl⟩
    obtain ⟨⟨p⟩, _⟩ := h B n (fun X hX => ofP X hX 0 (h0 X hX)) (fun X hX => ofP X hX 1 (h1 X hX))
      (fun X hX k hk => ofP X hX k (hh X k hX hk)) X hX hd k () trivial
    exact p
  · intro h B dim h0 h1 hh X hX hd k
    exact h B.ComplexProjectiveVariety B.IsSmooth dim
      (fun X k => ∀ γ : B.RationalCohomology X k, B.IsHodgeClass γ → ∃ z, B.geometric_cl X k z = γ)
      (fun X hX => h0 X hX) (fun X hX => h1 X hX) (fun X k hX hk => hh X hX k hk) X hX hd k

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem low_dim_locked : paper_claim_low_dim :=
  (intended_correspondence_low_dim).mp @Hodge.HardLefschetz.low_dimension_is_not_a_counterexample_host

/-- The statement of `Hodge.Integrated.L_iso_does_not_block_cl_zero`, in the development's own definitions. -/
def formal_claim_l_iso_cl_zero : Prop :=
  ∃ (M : Hodge.Integrated.SmoothComplexManifold) (HT : Hodge.Integrated.HodgeTheory M)
    (CS : Hodge.Integrated.ChowSystem M HT)
    (L : ∀ m, HT.H m → HT.H (m + 2)) (Linv : ∀ m, HT.H (m + 2) → HT.H m)
    (zero : ∀ m, HT.H m) (γ : HT.H 4),
    (∀ m x, Linv m (L m x) = x) ∧ (∀ m y, L m (Linv m y) = y) ∧
    (∀ k z, CS.cl k z = zero (2 * k)) ∧ γ ≠ zero 4 ∧ ∀ z : CS.CH 2, CS.cl 2 z ≠ γ

theorem intended_correspondence_l_iso_cl_zero :
    formal_claim_l_iso_cl_zero ↔ paper_claim_l_iso_cl_zero := by
  constructor
  · rintro ⟨_, HT, CS, L, Linv, zero, γ, hl, hr, hcl, hγ, hmiss⟩
    exact ⟨HT.H, CS.CH, CS.cl, L, zero, γ,
      fun m => Function.bijective_iff_has_inverse.mpr ⟨Linv m, hl m, hr m⟩, hcl, hγ, hmiss⟩
  · rintro ⟨H, CH, cl, L, zero, γ, hb, hcl, hγ, hmiss⟩
    choose Linv hl hr using fun m => Function.bijective_iff_has_inverse.mp (hb m)
    exact ⟨⟨4, Unit⟩, ⟨H, True, True, True⟩, ⟨True, CH, cl⟩, L, Linv, zero, γ,
      fun m x => hl m x, fun m y => hr m y, hcl, hγ, hmiss⟩

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem l_iso_cl_zero_locked : paper_claim_l_iso_cl_zero :=
  (intended_correspondence_l_iso_cl_zero).mp @Hodge.Integrated.L_iso_does_not_block_cl_zero

/-- The statement of `Hodge.FourfoldMiss.no_constructor`, in the development's own definitions. -/
def formal_claim_no_uniform_miss_term : Prop :=
  ∃ (D : Hodge.FourfoldMiss.FourfoldData) (zeroClass : (X : D.SmoothProjFourfold) → D.HodgeClass X),
    ¬ Hodge.FourfoldMiss.rational_hodge_conjecture_is_false D zeroClass

theorem intended_correspondence_no_uniform_miss_term :
    formal_claim_no_uniform_miss_term ↔ paper_claim_no_uniform_miss_term := by
  have hfold : ∀ (D : Hodge.FourfoldMiss.FourfoldData) (zc : (X : D.SmoothProjFourfold) → D.HodgeClass X)
      (X : D.SmoothProjFourfold) (zs : List (Std.Internal.Rat × D.Surface X)),
      Hodge.FourfoldMiss.surfaceCombination D zc X zs =
        zs.foldr (fun p acc => D.HodgeClassAdd X (D.HodgeClassSmul X p.1 (D.cycleClass X p.2)) acc) (zc X) := by
    intro D zc X zs
    induction zs with
    | nil => rfl
    | cons a zs ih => rw [Hodge.FourfoldMiss.surfaceCombination, ih]; rfl
  constructor
  · rintro ⟨D, zc, hn⟩
    refine ⟨D.SmoothProjFourfold, D.HodgeClass, D.Surface, D.cycleClass, D.HodgeClassAdd,
      D.HodgeClassSmul, zc, fun X γ => ?_⟩
    by_contra hne
    exact hn ⟨X, γ, fun zs h => hne ⟨zs, (hfold D zc X zs) ▸ h⟩⟩
  · rintro ⟨F, Cls, Srf, cyc, add, smul, zero, hall⟩
    refine ⟨{ SmoothProjFourfold := F, HodgeClass := Cls, Surface := Srf, cycleClass := cyc,
               HodgeClassAdd := add, HodgeClassSmul := smul }, zero, ?_⟩
    rintro ⟨X, γ, hmiss⟩
    obtain ⟨zs, hzs⟩ := hall X γ
    exact hmiss zs ((hfold _ zero X zs).trans hzs)

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem no_uniform_miss_term_locked : paper_claim_no_uniform_miss_term :=
  (intended_correspondence_no_uniform_miss_term).mp @Hodge.FourfoldMiss.no_constructor

/-- The statement of `Hodge.FourfoldFilter.nontrivial_does_not_kill_Rat`, in the development's own definitions. -/
def formal_claim_filter_rat : Prop :=
  ∃ D : Hodge.FourfoldFilter.ProjectiveFourfoldSpace Std.Internal.Rat Std.Internal.Rat Std.Internal.Rat,
    (∃ v₁ v₂ : Std.Internal.Rat, v₁ ≠ v₂ ∧ D.isHodge v₁ ∧ D.isHodge v₂) ∧ (∀ z, D.cl z = 0) ∧
      ∃ γ : Std.Internal.Rat, D.isHodge γ ∧ ∀ z, D.cl z ≠ γ

theorem intended_correspondence_filter_rat :
    formal_claim_filter_rat ↔ paper_claim_filter_rat := by
  constructor
  · rintro ⟨D, h2, h0, hm⟩
    exact ⟨D.isHodge, D.cl, h2, h0, hm⟩
  · rintro ⟨isH, cl, h2, h0, hm⟩
    exact ⟨{ cl := cl, isHodge := isH, two_classes := ∃ v₁ v₂ : Std.Internal.Rat, v₁ ≠ v₂,
              nontrivial_V := (0 : Std.Internal.Rat) ≠ 1 }, h2, h0, hm⟩

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem filter_rat_locked : paper_claim_filter_rat :=
  (intended_correspondence_filter_rat).mp @Hodge.FourfoldFilter.nontrivial_does_not_kill_Rat

/-- The statement of `Hodge.Geometric.X5_is_a_label`, in the development's own definitions. -/
def formal_claim_x5_label : Prop :=
  (∃ C : Hodge.Geometric.CycleClassData Hodge.Geometric.X5 2, C.HodgeConjecture) ∧
    ∃ C : Hodge.Geometric.CycleClassData Hodge.Geometric.X5 2, ¬ C.HodgeConjecture

theorem intended_correspondence_x5_label :
    formal_claim_x5_label ↔ paper_claim_x5_label := by
  constructor
  · rintro ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩
    exact ⟨⟨C.CH, C.H2k, C.addCH, C.modCH, C.addH, C.modH, C.cl, C.hdg, C.cl_isHodge, hC⟩,
      ⟨C'.CH, C'.H2k, C'.addCH, C'.modCH, C'.addH, C'.modH, C'.cl, C'.hdg, C'.cl_isHodge, hC'⟩⟩
  · rintro ⟨⟨CH, H, i₁, i₂, i₃, i₄, cl, hdg, hcl, hle⟩, ⟨CH', H', j₁, j₂, j₃, j₄, cl', hdg', hcl', hn⟩⟩
    exact ⟨⟨{ CH := CH, H2k := H, addCH := i₁, modCH := i₂, addH := i₃, modH := i₄, cl := cl,
               hdg := hdg, cl_isHodge := hcl }, hle⟩,
      ⟨{ CH := CH', H2k := H', addCH := j₁, modCH := j₂, addH := j₃, modH := j₄, cl := cl',
          hdg := hdg', cl_isHodge := hcl' }, hn⟩⟩

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem x5_label_locked : paper_claim_x5_label :=
  (intended_correspondence_x5_label).mp @Hodge.Geometric.X5_is_a_label

/-- The statement of `Hodge.ThomSebastiani.thom_sebastiani_tensor`, in the development's own definitions. -/
def formal_claim_thom_sebastiani : Prop :=
  ∀ (R : Type u) [CommRing R] (n : Type v) (m : Type w) [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] (f g : R) (A₁ B₁ : Matrix n n R) (A₂ B₂ : Matrix m m R),
    A₁ * B₁ = f • (1 : Matrix n n R) → B₁ * A₁ = f • (1 : Matrix n n R) →
    A₂ * B₂ = g • (1 : Matrix m m R) → B₂ * A₂ = g • (1 : Matrix m m R) →
    Hodge.ThomSebastiani.tensorD A₁ B₁ A₂ B₂ * Hodge.ThomSebastiani.tensorE A₁ B₁ A₂ B₂ = (f + g) • 1 ∧
      Hodge.ThomSebastiani.tensorE A₁ B₁ A₂ B₂ * Hodge.ThomSebastiani.tensorD A₁ B₁ A₂ B₂ = (f + g) • 1

theorem intended_correspondence_thom_sebastiani :
    formal_claim_thom_sebastiani.{u, v, w} ↔ paper_claim_thom_sebastiani.{u, v, w} := by
  constructor
  · intro h R _ n m _ _ _ _ f g A₁ B₁ A₂ B₂ h₁ h₁' h₂ h₂'
    obtain ⟨hDE, hED⟩ := h R n m f g A₁ B₁ A₂ B₂ h₁ h₁' h₂ h₂'
    rw [Hodge.ThomSebastiani.tensorD, Hodge.ThomSebastiani.tensorE] at hDE hED
    exact ⟨hDE, hED⟩
  · intro h R _ n m _ _ _ _ f g A₁ B₁ A₂ B₂ h₁ h₁' h₂ h₂'
    obtain ⟨hDE, hED⟩ := h R n m f g A₁ B₁ A₂ B₂ h₁ h₁' h₂ h₂'
    rw [Hodge.ThomSebastiani.tensorD, Hodge.ThomSebastiani.tensorE]
    exact ⟨hDE, hED⟩

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem thom_sebastiani_locked : paper_claim_thom_sebastiani.{u, v, w} :=
  (intended_correspondence_thom_sebastiani).mp @Hodge.ThomSebastiani.thom_sebastiani_tensor

/-- The statement of `Hodge.LowDimensionCores.locallyConstant_eq_sum_components`, in the development's own definitions. -/
def formal_claim_h0_components : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [LocallyConnectedSpace X]
    (f : LocallyConstant X ℚ), ∃ s : Finset X,
      (∀ x, ∃ y ∈ s, x ∈ connectedComponent y) ∧
      (∀ y ∈ s, ∀ y' ∈ s, connectedComponent y = connectedComponent y' → y = y') ∧
      ∀ x, f x = ∑ y ∈ s, f y * (connectedComponent y).indicator (fun _ => (1 : ℚ)) x

theorem intended_correspondence_h0_components :
    formal_claim_h0_components ↔ paper_claim_h0_components := by
  constructor
  · intro h X _ _ _ f hf
    exact h X ⟨f, hf⟩
  · intro h X _ _ _ f
    exact h X f f.isLocallyConstant

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem h0_components_locked : paper_claim_h0_components :=
  (intended_correspondence_h0_components).mp @Hodge.LowDimensionCores.locallyConstant_eq_sum_components

/-- The statement of `Hodge.LowDimensionCores.exp_surjective_on_nonvanishing_germs`, in the development's own definitions. -/
def formal_claim_exp_germs : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → ℂ} {z₀ : E},
    AnalyticAt ℂ g z₀ → g z₀ ≠ 0 →
      ∃ h : E → ℂ, AnalyticAt ℂ h z₀ ∧ ∀ᶠ z in nhds z₀, Complex.exp (h z) = g z

theorem intended_correspondence_exp_germs :
    formal_claim_exp_germs ↔ paper_claim_exp_germs := by
  constructor
  · intro h E _ _ g z₀ hg h0
    exact h hg h0
  · intro h E _ _ g z₀ hg h0
    exact h E g z₀ hg h0

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem exp_germs_locked : paper_claim_exp_germs :=
  (intended_correspondence_exp_germs).mp @Hodge.LowDimensionCores.exp_surjective_on_nonvanishing_germs

/-- The statement of `Hodge.LowDimensionCores.hard_lefschetz_of_sl2`, in the development's own definitions. -/
def formal_claim_sl2_lefschetz : Prop :=
  ∀ {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (Hh L Lam : V →ₗ[K] V) [FiniteDimensional K V],
    (∀ v, Hh (L v) - L (Hh v) = (2 : K) • L v) →
    (∀ v, Hh (Lam v) - Lam (Hh v) = -((2 : K) • Lam v)) →
    (∀ v, L (Lam v) - Lam (L v) = Hh v) → ∀ k : ℕ,
    ∃ e : Module.End.eigenspace Hh (-(k : K)) ≃ₗ[K] Module.End.eigenspace Hh (k : K),
      ∀ v, (e v : V) = (L ^ k) v

theorem intended_correspondence_sl2_lefschetz :
    formal_claim_sl2_lefschetz ↔ paper_claim_sl2_lefschetz := by
  constructor
  · intro h K V _ _ _ _ _ H L Λ hHL hHΛ hLΛ k
    obtain ⟨e, he⟩ := h H L Λ hHL hHΛ hLΛ k
    refine ⟨fun v hv => ?_, fun v v' hv hv' hvv => ?_, fun w hw => ?_⟩
    · have := (e ⟨v, Module.End.mem_eigenspace_iff.mpr hv⟩).2
      rw [Module.End.mem_eigenspace_iff, he] at this
      exact this
    · have h1 := he ⟨v, Module.End.mem_eigenspace_iff.mpr hv⟩
      have h2 := he ⟨v', Module.End.mem_eigenspace_iff.mpr hv'⟩
      have : e ⟨v, Module.End.mem_eigenspace_iff.mpr hv⟩ = e ⟨v', Module.End.mem_eigenspace_iff.mpr hv'⟩ :=
        Subtype.ext (by rw [h1, h2]; exact hvv)
      exact congrArg Subtype.val (e.injective this)
    · obtain ⟨⟨v, hv⟩, hev⟩ := e.surjective ⟨w, Module.End.mem_eigenspace_iff.mpr hw⟩
      refine ⟨v, Module.End.mem_eigenspace_iff.mp hv, ?_⟩
      have := he ⟨v, hv⟩
      rw [hev] at this
      exact this.symm
  · intro h K V _ _ _ _ Hh L Lam _ hHL hHΛ hLΛ k
    obtain ⟨hmaps, hinj, hsurj⟩ := h K V Hh L Lam hHL hHΛ hLΛ k
    let f : Module.End.eigenspace Hh (-(k : K)) →ₗ[K] Module.End.eigenspace Hh (k : K) :=
      (L ^ k).restrict (fun v hv => Module.End.mem_eigenspace_iff.mpr
        (hmaps v (Module.End.mem_eigenspace_iff.mp hv)))
    have fbij : Function.Bijective f := by
      refine ⟨fun a b hab => Subtype.ext (hinj a b (Module.End.mem_eigenspace_iff.mp a.2)
        (Module.End.mem_eigenspace_iff.mp b.2) (congrArg Subtype.val hab)), fun w => ?_⟩
      obtain ⟨v, hv, hvw⟩ := hsurj w (Module.End.mem_eigenspace_iff.mp w.2)
      exact ⟨⟨v, Module.End.mem_eigenspace_iff.mpr hv⟩, Subtype.ext hvw⟩
    exact ⟨LinearEquiv.ofBijective f fbij, fun v => rfl⟩

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem sl2_lefschetz_locked : paper_claim_sl2_lefschetz :=
  (intended_correspondence_sl2_lefschetz).mp @Hodge.LowDimensionCores.hard_lefschetz_of_sl2


/-! ### Graded Weil interface: reading between `Hodge.Interface.GradedCycleData` and the
paper-side `WeilDatum` (used only by the correspondences below). -/

/-- The host used to read a paper-side datum: the one-point space labelled with dimension `n`. -/
def weilHost (n : ℕ) : Hodge.Interface.SmoothComplexProj where
  carrier := PUnit
  nonempty := ⟨PUnit.unit⟩
  compact := inferInstance
  connected :=
    { isPreconnected_univ := Set.subsingleton_of_subsingleton.isPreconnected
      toNonempty := ⟨PUnit.unit⟩ }
  dim := n
  name := ""
  presentation := ""

theorem weil_iterL_eq (E : ℕ → Hodge.Interface.QVecSpace)
    (L : ∀ k, E k →ₗ[ℚ] E (k + 1)) (k m : ℕ) :
    Hodge.Interface.iterL E L k m = weilPow (fun j => (E j).carrier) L k m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show (L (k + m)).comp (Hodge.Interface.iterL E L k m) = (L (k + m)).comp (weilPow _ L k m)
    rw [ih]

theorem weil_iterLCH_eq (E : ℕ → Hodge.Interface.QVecSpace)
    (L : ∀ k, E k →ₗ[ℚ] E (k + 1)) (k m : ℕ) :
    Hodge.Interface.iterLCH E L k m = weilPow (fun j => (E j).carrier) L k m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show (L (k + m)).comp (Hodge.Interface.iterLCH E L k m) = (L (k + m)).comp (weilPow _ L k m)
    rw [ih]

/-- A paper-side datum as interface data on `weilHost n`. -/
def WeilDatum.toGraded {n : ℕ} (D : WeilDatum n) : Hodge.Interface.GradedCycleData (weilHost n) where
  CH := fun k => ⟨D.CH k⟩
  H2k := fun k => ⟨D.H k⟩
  finDimH := D.finDim
  hdg := D.hdg
  cl := D.cl
  cl_isHodge := D.cl_mem
  vanishing_H := D.vanH
  vanishing_CH := D.vanCH
  fundClass := D.fund
  cl_fund_ne_zero := D.cl_fund
  hyperplane := D.hyp
  L_H := D.LH
  L_CH := D.LCH
  cl_comm_L := D.comm
  L_preserves_hdg := D.LH_mem
  trace := D.trace
  poincare := D.pair
  poincare_nondeg := D.pair_inj
  hard_lefschetz := fun k hk => by
    obtain ⟨e, he⟩ := D.hardL k hk
    exact ⟨e, fun γ => by rw [weil_iterL_eq]; exact he γ⟩
  lefschetz_inv_le_one := fun k hk1 hk2 γ hγ => by
    obtain ⟨α, hα, he⟩ := D.invL k hk1 hk2 γ hγ
    exact ⟨α, hα, by rw [weil_iterL_eq]; exact he⟩
  hodge_deg0 := D.deg0
  lefschetz_1_1 := D.deg1

/-- Interface data as a paper-side datum of dimension `X.dim`. -/
def weilDatumOf {X : Hodge.Interface.SmoothComplexProj} (C : Hodge.Interface.GradedCycleData X) :
    WeilDatum X.dim where
  CH := fun k => C.CH k
  H := fun k => C.H2k k
  finDim := C.finDimH
  hdg := C.hdg
  cl := C.cl
  cl_mem := C.cl_isHodge
  vanH := C.vanishing_H
  vanCH := C.vanishing_CH
  fund := C.fundClass
  cl_fund := C.cl_fund_ne_zero
  hyp := C.hyperplane
  LH := C.L_H
  LCH := C.L_CH
  comm := C.cl_comm_L
  LH_mem := C.L_preserves_hdg
  trace := C.trace
  pair := C.poincare
  pair_inj := C.poincare_nondeg
  hardL := fun k hk => by
    obtain ⟨e, he⟩ := C.hard_lefschetz k hk
    exact ⟨e, fun γ => by rw [← weil_iterL_eq]; exact he γ⟩
  invL := fun k hk1 hk2 γ hγ => by
    obtain ⟨α, hα, he⟩ := C.lefschetz_inv_le_one k hk1 hk2 γ hγ
    exact ⟨α, hα, by rw [← weil_iterL_eq]; exact he⟩
  deg0 := C.hodge_deg0
  deg1 := C.lefschetz_1_1

/-- The statement of `Hodge.Interface.ch0_nontrivial`, in the development's own definitions. -/
def formal_claim_weil_ch0 : Prop :=
  ∀ (X : Hodge.Interface.SmoothComplexProj) (C : Hodge.Interface.GradedCycleData X),
    Nontrivial (C.CH 0)

theorem intended_correspondence_weil_ch0 :
    formal_claim_weil_ch0 ↔ paper_claim_weil_ch0 := by
  constructor
  · intro h n D
    exact h (weilHost n) D.toGraded
  · intro h X C
    exact h X.dim (weilDatumOf C)

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem weil_ch0_locked : paper_claim_weil_ch0 :=
  (intended_correspondence_weil_ch0).mp @Hodge.Interface.ch0_nontrivial

/-- The statement of `Hodge.Interface.cl_comm_iterL`, in the development's own definitions. -/
def formal_claim_weil_cl_comm : Prop :=
  ∀ {H2k CH : ℕ → Hodge.Interface.QVecSpace}
    (L_H : ∀ k, H2k k →ₗ[ℚ] H2k (k + 1)) (L_CH : ∀ k, CH k →ₗ[ℚ] CH (k + 1))
    (cl : ∀ k, CH k →ₗ[ℚ] H2k k),
    (∀ k (z : CH k), cl (k + 1) (L_CH k z) = L_H k (cl k z)) →
      ∀ (k m : ℕ) (z : CH k),
        cl (k + m) (Hodge.Interface.iterLCH CH L_CH k m z) =
          Hodge.Interface.iterL H2k L_H k m (cl k z)

theorem intended_correspondence_weil_cl_comm :
    formal_claim_weil_cl_comm ↔ paper_claim_weil_cl_comm := by
  constructor
  · intro h E F _ _ _ _ L L' c hc k m z
    have := @h (fun j => ⟨E j⟩) (fun j => ⟨F j⟩) L L' c hc k m z
    rw [weil_iterL_eq, weil_iterLCH_eq] at this
    exact this
  · intro h H2k CH L_H L_CH cl hc k m z
    rw [weil_iterL_eq, weil_iterLCH_eq]
    exact h (fun j => H2k j) (fun j => CH j) L_H L_CH cl hc k m z

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem weil_cl_comm_locked : paper_claim_weil_cl_comm :=
  (intended_correspondence_weil_cl_comm).mp @Hodge.Interface.cl_comm_iterL

/-- The statement of `Hodge.Interface.hodge_true_in_dim_le_three`, in the development's own definitions. -/
def formal_claim_weil_dim_le_three : Prop :=
  ∀ (X : Hodge.Interface.SmoothComplexProj) (C : Hodge.Interface.GradedCycleData X),
    X.dim ≤ 3 → ∀ (k : ℕ), k ≤ X.dim → ∀ (γ : C.H2k k), γ ∈ C.hdg k → ∃ z : C.CH k, C.cl k z = γ

theorem intended_correspondence_weil_dim_le_three :
    formal_claim_weil_dim_le_three ↔ paper_claim_weil_dim_le_three := by
  constructor
  · intro h n D hn k hk γ hγ
    exact h (weilHost n) D.toGraded hn k hk γ hγ
  · intro h X C hn k hk γ hγ
    exact h X.dim (weilDatumOf C) hn k hk γ hγ

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem weil_dim_le_three_locked : paper_claim_weil_dim_le_three :=
  (intended_correspondence_weil_dim_le_three).mp @Hodge.Interface.hodge_true_in_dim_le_three

/-- The statement of `Hodge.Interface.low_dim_disproof_isEmpty`, in the development's own definitions. -/
def formal_claim_weil_low_dim_empty : Prop :=
  IsEmpty { t : Hodge.Interface.GradedClayDisproofTerm // t.X.dim ≤ 3 }

theorem intended_correspondence_weil_low_dim_empty :
    formal_claim_weil_low_dim_empty ↔ paper_claim_weil_low_dim_empty := by
  constructor
  · rintro h ⟨n, D, k, γ, hn, hk, hγ, hmiss⟩
    exact h.false ⟨⟨weilHost n, D.toGraded, k, hk, γ, hγ, hmiss⟩, hn⟩
  · intro h
    refine ⟨fun ⟨t, ht⟩ => h ⟨t.X.dim, weilDatumOf t.C, t.k, t.γ_Hdg, ht, t.hk, t.γ_isHodge, t.miss⟩⟩

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem weil_low_dim_empty_locked : paper_claim_weil_low_dim_empty :=
  (intended_correspondence_weil_low_dim_empty).mp @Hodge.Interface.low_dim_disproof_isEmpty

/-- The statement of `Hodge.Interface.min_counterexample_bounds`, in the development's own definitions. -/
def formal_claim_weil_min_bounds : Prop :=
  ∀ (t : Hodge.Interface.GradedClayDisproofTerm), 4 ≤ t.X.dim ∧ 2 ≤ t.k ∧ t.k + 2 ≤ t.X.dim

theorem intended_correspondence_weil_min_bounds :
    formal_claim_weil_min_bounds ↔ paper_claim_weil_min_bounds := by
  constructor
  · intro h n D k γ hk hγ hmiss
    exact h ⟨weilHost n, D.toGraded, k, hk, γ, hγ, hmiss⟩
  · intro h t
    exact h t.X.dim (weilDatumOf t.C) t.k t.γ_Hdg t.hk t.γ_isHodge t.miss

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem weil_min_bounds_locked : paper_claim_weil_min_bounds :=
  (intended_correspondence_weil_min_bounds).mp @Hodge.Interface.min_counterexample_bounds

/-- The statement of `Hodge.Interface.fourfold_codim2_inhabited_under_weil_axioms`, in the development's own definitions. -/
def formal_claim_weil_fourfold_model : Prop :=
  Nonempty { t : Hodge.Interface.GradedClayDisproofTerm // t.X.dim = 4 ∧ t.k = 2 }

theorem intended_correspondence_weil_fourfold_model :
    formal_claim_weil_fourfold_model ↔ paper_claim_weil_fourfold_model := by
  constructor
  · rintro ⟨⟨⟨⟨_, _, _, _, dim, _, _⟩, C, k, _, γ, hγ, miss⟩, hd, hk⟩⟩
    dsimp only at hd hk
    subst hd hk
    exact ⟨weilDatumOf C, γ, hγ, miss⟩
  · rintro ⟨D, γ, hγ, hmiss⟩
    exact ⟨⟨⟨weilHost 4, D.toGraded, 2, by decide, γ, hγ, hmiss⟩, rfl, rfl⟩⟩

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem weil_fourfold_model_locked : paper_claim_weil_fourfold_model :=
  (intended_correspondence_weil_fourfold_model).mp @Hodge.Interface.fourfold_codim2_inhabited_under_weil_axioms

/-- The statement of `Hodge.Interface.dim4_codim2_not_forced_by_interface`, in the development's own definitions. -/
def formal_claim_weil_dim4_not_forced : Prop :=
  ¬ ∀ (X : Hodge.Interface.SmoothComplexProj) (C : Hodge.Interface.GradedCycleData X), X.dim = 4 →
      ∀ γ ∈ C.hdg 2, ∃ z : C.CH 2, C.cl 2 z = γ

theorem intended_correspondence_weil_dim4_not_forced :
    formal_claim_weil_dim4_not_forced ↔ paper_claim_weil_dim4_not_forced := by
  constructor
  · intro h hp
    apply h
    rintro ⟨_, _, _, _, dim, _, _⟩ C hd γ hγ
    dsimp only at hd
    subst hd
    exact hp (weilDatumOf C) γ hγ
  · intro h hf
    apply h
    intro D γ hγ
    exact hf (weilHost 4) D.toGraded rfl γ hγ

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem weil_dim4_not_forced_locked : paper_claim_weil_dim4_not_forced :=
  (intended_correspondence_weil_dim4_not_forced).mp @Hodge.Interface.dim4_codim2_not_forced_by_interface

/-- The statement of `Hodge.Interface.weil_axioms_sharp_threshold`, in the development's own definitions. -/
def formal_claim_weil_sharp_threshold : Prop :=
  (∀ t : Hodge.Interface.GradedClayDisproofTerm, 4 ≤ t.X.dim ∧ 2 ≤ t.k ∧ t.k + 2 ≤ t.X.dim) ∧
    (∀ n ≤ 3, IsEmpty { t : Hodge.Interface.GradedClayDisproofTerm // t.X.dim = n }) ∧
    Nonempty { t : Hodge.Interface.GradedClayDisproofTerm // t.X.dim = 4 ∧ t.k = 2 }

theorem intended_correspondence_weil_sharp_threshold :
    formal_claim_weil_sharp_threshold ↔ paper_claim_weil_sharp_threshold := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨intended_correspondence_weil_min_bounds.mp h1, ?_,
      intended_correspondence_weil_fourfold_model.mp h3⟩
    rintro m hm ⟨D, k, γ, hk, hγ, hmiss⟩
    exact (h2 m hm).false ⟨⟨weilHost m, D.toGraded, k, hk, γ, hγ, hmiss⟩, rfl⟩
  · rintro ⟨p1, p2, p3⟩
    refine ⟨intended_correspondence_weil_min_bounds.mpr p1, fun n hn => ⟨fun ⟨t, ht⟩ => ?_⟩,
      intended_correspondence_weil_fourfold_model.mpr p3⟩
    exact p2 t.X.dim (ht ▸ hn) ⟨weilDatumOf t.C, t.k, t.γ_Hdg, t.hk, t.γ_isHodge, t.miss⟩

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem weil_sharp_threshold_locked : paper_claim_weil_sharp_threshold :=
  (intended_correspondence_weil_sharp_threshold).mp @Hodge.Interface.weil_axioms_sharp_threshold

/-- The statement of `Hodge.Interface.zero_is_algebraic`, in the development's own definitions. -/
def formal_claim_weil_zero_alg : Prop :=
  ∀ {X : Hodge.Interface.SmoothComplexProj} (C : Hodge.Interface.GradedCycleData X) (k : ℕ),
    ∃ z : C.CH k, C.cl k z = 0

theorem intended_correspondence_weil_zero_alg :
    formal_claim_weil_zero_alg ↔ paper_claim_weil_zero_alg := by
  constructor
  · intro h n D k
    exact h D.toGraded k
  · intro h X C k
    exact h X.dim (weilDatumOf C) k

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem weil_zero_alg_locked : paper_claim_weil_zero_alg :=
  (intended_correspondence_weil_zero_alg).mp @Hodge.Interface.zero_is_algebraic

/-- The statement of `Hodge.Interface.hyperplane_power_is_algebraic`, in the development's own definitions. -/
def formal_claim_weil_hyperplane_alg : Prop :=
  ∀ {X : Hodge.Interface.SmoothComplexProj} (C : Hodge.Interface.GradedCycleData X) (k : ℕ),
    ∃ z : C.CH k, C.cl k z =
      (Nat.zero_add k ▸ Hodge.Interface.iterL C.H2k C.L_H 0 k (C.cl 0 C.fundClass))

theorem intended_correspondence_weil_hyperplane_alg :
    formal_claim_weil_hyperplane_alg ↔ paper_claim_weil_hyperplane_alg := by
  constructor
  · intro h n D k
    obtain ⟨z, hz⟩ := h D.toGraded k
    rw [weil_iterL_eq] at hz
    exact ⟨z, hz⟩
  · intro h X C k
    obtain ⟨z, hz⟩ := h X.dim (weilDatumOf C) k
    refine ⟨z, ?_⟩
    rw [weil_iterL_eq]
    exact hz

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem weil_hyperplane_alg_locked : paper_claim_weil_hyperplane_alg :=
  (intended_correspondence_weil_hyperplane_alg).mp @Hodge.Interface.hyperplane_power_is_algebraic


/-! ### Bloch–Srinivas field: reading between `Hodge.Interface.BlochSrinivasData` and the
paper-side `WeilBSData`. -/

/-- A paper-side Bloch–Srinivas datum as interface data. -/
def WeilBSData.toInterface {n : ℕ} {D : WeilDatum n} (B : WeilBSData D) :
    Hodge.Interface.BlochSrinivasData D.toGraded where
  CH_prod := fun k => ⟨B.P k⟩
  H2k_prod := fun k => ⟨B.Q k⟩
  cl_prod := B.clP
  deg0 := B.deg
  deg0_compat := B.deg_compat
  diagonal := B.diag
  corrAction := B.act
  diag_acts_id := B.act_id
  bloch_srinivas_decomp := fun hinj k h1 h2 => by
    obtain ⟨m, E, a, b, c, hm, h1', h2', h3'⟩ := B.decomp hinj k h1 h2
    exact ⟨weilHost m, E.toGraded, a, b, c, hm, h1', h2', h3'⟩

/-- Interface Bloch–Srinivas data as a paper-side datum. -/
def weilBSDataOf {X : Hodge.Interface.SmoothComplexProj} {C : Hodge.Interface.GradedCycleData X}
    (B : Hodge.Interface.BlochSrinivasData C) : WeilBSData (weilDatumOf C) where
  P := fun k => B.CH_prod k
  Q := fun k => B.H2k_prod k
  clP := B.cl_prod
  deg := B.deg0
  deg_compat := B.deg0_compat
  diag := B.diagonal
  act := B.corrAction
  act_id := B.diag_acts_id
  decomp := fun hinj k h1 h2 => by
    obtain ⟨Y, CY, a, b, c, hY, h1', h2', h3'⟩ := B.bloch_srinivas_decomp hinj k h1 h2
    exact ⟨Y.dim, weilDatumOf CY, a, b, c, hY, h1', h2', h3'⟩

/-- The statement of `Hodge.Interface.hodge_fourfold_of_trivial_ch0`, in the development's own definitions. -/
def formal_claim_bs_fourfold : Prop :=
  ∀ (X : Hodge.Interface.SmoothComplexProj) (C : Hodge.Interface.GradedCycleData X)
    (B : Hodge.Interface.BlochSrinivasData C), X.dim = 4 → Function.Injective B.deg0 →
      ∀ (γ : C.H2k 2), γ ∈ C.hdg 2 → ∃ z : C.CH 2, C.cl 2 z = γ

theorem intended_correspondence_bs_fourfold :
    formal_claim_bs_fourfold ↔ paper_claim_bs_fourfold := by
  constructor
  · intro h D B hinj γ hγ
    exact h (weilHost 4) D.toGraded B.toInterface rfl hinj γ hγ
  · rintro h ⟨_, _, _, _, dim, _, _⟩ C B hd hinj γ hγ
    dsimp only at hd
    subst hd
    exact h (weilDatumOf C) (weilBSDataOf B) hinj γ hγ

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem bs_fourfold_locked : paper_claim_bs_fourfold :=
  (intended_correspondence_bs_fourfold).mp @Hodge.Interface.hodge_fourfold_of_trivial_ch0

/-- The statement of `Hodge.Interface.no_bloch_srinivas_of_missed_class`, in the development's own definitions. -/
def formal_claim_bs_no_data : Prop :=
  ∀ (X : Hodge.Interface.SmoothComplexProj) (C : Hodge.Interface.GradedCycleData X), X.dim = 4 →
    Function.Injective (fun z => C.trace (C.cl X.dim z)) →
      ∀ (γ : C.H2k 2), γ ∈ C.hdg 2 → (∀ z, C.cl 2 z ≠ γ) →
        IsEmpty (Hodge.Interface.BlochSrinivasData C)

theorem intended_correspondence_bs_no_data :
    formal_claim_bs_no_data ↔ paper_claim_bs_no_data := by
  constructor
  · intro h D hinj γ hγ hmiss
    exact ⟨fun B => (h (weilHost 4) D.toGraded rfl hinj γ hγ hmiss).false B.toInterface⟩
  · rintro h ⟨_, _, _, _, dim, _, _⟩ C hd hinj γ hγ hmiss
    dsimp only at hd
    subst hd
    exact ⟨fun B => (h (weilDatumOf C) hinj γ hγ hmiss).false (weilBSDataOf B)⟩

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem bs_no_data_locked : paper_claim_bs_no_data :=
  (intended_correspondence_bs_no_data).mp @Hodge.Interface.no_bloch_srinivas_of_missed_class

/-- The statement of `Hodge.Interface.surviving_fourfold_has_nontrivial_ch0`, in the development's own definitions. -/
def formal_claim_bs_surviving : Prop :=
  ∀ (t : Hodge.Interface.GradedClayDisproofTerm), t.X.dim = 4 ∧ t.k = 2 →
    ∀ (B : Hodge.Interface.BlochSrinivasData t.C), ¬ Function.Injective B.deg0

theorem intended_correspondence_bs_surviving :
    formal_claim_bs_surviving ↔ paper_claim_bs_surviving := by
  constructor
  · intro h D γ hγ hmiss B
    exact h ⟨weilHost 4, D.toGraded, 2, by decide, γ, hγ, hmiss⟩ ⟨rfl, rfl⟩ B.toInterface
  · rintro h ⟨⟨_, _, _, _, dim, _, _⟩, C, k, _, γ, hγ, miss⟩ ⟨hd, hk⟩ B
    dsimp only at hd hk B
    subst hd hk
    exact h (weilDatumOf C) γ hγ miss (weilBSDataOf B)

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem bs_surviving_locked : paper_claim_bs_surviving :=
  (intended_correspondence_bs_surviving).mp @Hodge.Interface.surviving_fourfold_has_nontrivial_ch0

/-- The statement of `Hodge.Interface.blochSrinivasData_nonempty_example`, in the development's own definitions. -/
def formal_claim_bs_nonempty : Prop :=
  ∃ (X : Hodge.Interface.SmoothComplexProj) (C : Hodge.Interface.GradedCycleData X)
    (B : Hodge.Interface.BlochSrinivasData C), Function.Injective B.deg0

theorem intended_correspondence_bs_nonempty :
    formal_claim_bs_nonempty ↔ paper_claim_bs_nonempty := by
  constructor
  · rintro ⟨X, C, B, hinj⟩
    exact ⟨X.dim, weilDatumOf C, weilBSDataOf B, hinj⟩
  · rintro ⟨n, D, B, hinj⟩
    exact ⟨weilHost n, D.toGraded, B.toInterface, hinj⟩

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem bs_nonempty_locked : paper_claim_bs_nonempty :=
  (intended_correspondence_bs_nonempty).mp @Hodge.Interface.blochSrinivasData_nonempty_example

end Hodge.Semantics
