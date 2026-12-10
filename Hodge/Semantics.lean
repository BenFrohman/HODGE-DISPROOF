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
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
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
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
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
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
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
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "For $Z=V=N=\mathbb{Q}$ with $\obs=0$ and $\cl=0$ (the sentinel datum, which is not a variety), the class $1$ satisfies $\obs(1)=0$ and $\cl(z)\neq1$ for all $z\in\mathbb{Q}$."
-/
def paper_claim_zero_sentinel : Prop :=
  ((0 : ℚ →ₗ[ℚ] ℚ) (1 : ℚ) = 0) ∧ ∀ z : ℚ, (0 : ℚ →ₗ[ℚ] ℚ) z ≠ 1

/-- Paper statement for `Hodge.Geometric.isGeometricDisproof.not_hodge`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "Let $\mathrm{CH}$ and $H$ be $\mathbb{Q}$-vector spaces in Lean's lowest universe, $\cl\colon\mathrm{CH}\to H$ linear and $\Hdg\subseteq H$ a subspace with $\cl(z)\in\Hdg$ for all $z$. If $\gamma\in\Hdg$ and $\cl(z)\neq\gamma$ for all $z$, then $\Hdg\not\subseteq\cl(\mathrm{CH})$."
-/
def paper_claim_geometric_disproof : Prop :=
  ∀ (CH H : Type) [AddCommGroup CH] [Module ℚ CH] [AddCommGroup H] [Module ℚ H]
    (cl : CH →ₗ[ℚ] H) (hdg : Submodule ℚ H),
    (∀ z, cl z ∈ hdg) → ∀ γ : H, γ ∈ hdg → (∀ z, cl z ≠ γ) → ¬ (hdg ≤ LinearMap.range cl)

/-- Paper statement for `Hodge.InterfaceObstructions.labelledP4_has_abstract_miss`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "For $H=\mathbb{Q}$ with $\Hdg=\mathbb{Q}$ and $\cl=0\colon\mathbb{Q}\to\mathbb{Q}$ (data that the interface accepts under the label P4), $\Hdg\not\subseteq\cl(\mathbb{Q})$."
-/
def paper_claim_labelled_p4 : Prop :=
  ¬ ((⊤ : Submodule ℚ ℚ) ≤ LinearMap.range (0 : ℚ →ₗ[ℚ] ℚ))

/-- Paper statement for `Hodge.InterfaceObstructions.abstractClayDisproof_interface_inhabited`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "There are $\mathbb{Q}$-vector spaces $\mathrm{CH}$ and $H$ in Lean's lowest universe, a linear map $\cl\colon\mathrm{CH}\to H$, a subspace $\Hdg\subseteq H$ with $\cl(z)\in\Hdg$ for all $z$, and a class $\gamma\in\Hdg$ with $\cl(z)\neq\gamma$ for all $z$."
-/
def paper_claim_clay_interface : Prop :=
  ∃ (CH H : Type) (_ : AddCommGroup CH) (_ : Module ℚ CH) (_ : AddCommGroup H) (_ : Module ℚ H)
    (cl : CH →ₗ[ℚ] H) (hdg : Submodule ℚ H) (γ : H),
    (∀ z, cl z ∈ hdg) ∧ γ ∈ hdg ∧ ∀ z, cl z ≠ γ

/-- Paper statement for `Hodge.InterfaceObstructions.clayDisproofTerm_interface_inhabited`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "There are strings $s$ and $t$, natural numbers $n$ and $k$, $\mathbb{Q}$-vector spaces $\mathrm{CH}$ and $H$ in Lean's lowest universe, a linear map $\cl\colon\mathrm{CH}\to H$, a subspace $\Hdg\subseteq H$ with $\cl(z)\in\Hdg$ for all $z$, and a class $\gamma\in\Hdg$ with $\cl(z)\neq\gamma$ for all $z$."
-/
def paper_claim_clay_term : Prop :=
  ∃ (_s _t : String) (_n _k : ℕ) (CH H : Type) (_ : AddCommGroup CH) (_ : Module ℚ CH)
    (_ : AddCommGroup H) (_ : Module ℚ H) (cl : CH →ₗ[ℚ] H) (hdg : Submodule ℚ H) (γ : H),
    (∀ z, cl z ∈ hdg) ∧ γ ∈ hdg ∧ ∀ z, cl z ≠ γ

/-- Paper statement for `Hodge.InterfaceObstructions.rational_two_mul_surjective`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "For every $y\in\mathbb{Q}$ there is $x\in\mathbb{Q}$ with $x\cdot2=y$."
-/
def paper_claim_two_mul : Prop :=
  ∀ y : ℚ, ∃ x : ℚ, x * 2 = y

/-- Paper statement for `Hodge.InterfaceObstructions.cycle_map_ne_zero_of_nonzero_class`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "If $\cl\colon Z\to V$ is $\mathbb{Q}$-linear and $\cl(z)\neq0$ for some $z$, then it is not the case that $\cl(w)=0$ for all $w$."
-/
def paper_claim_cycle_map_ne_zero : Prop :=
  ∀ (Z : Type u) (V : Type v) [AddCommGroup Z] [Module ℚ Z] [AddCommGroup V] [Module ℚ V]
    (cl : Z →ₗ[ℚ] V), (∃ z, cl z ≠ 0) → ¬ (∀ w, cl w = 0)

/-- Paper statement for `Hodge.InterfaceObstructions.rational_cycle_map_surjective_of_nonzero_class`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "If $\cl\colon Z\to\mathbb{Q}$ is $\mathbb{Q}$-linear and $\cl(z)\neq0$ for some $z$, then for every $y\in\mathbb{Q}$ there is $w$ with $\cl(w)=y$."
-/
def paper_claim_rank_one_surj : Prop :=
  ∀ (Z : Type u) [AddCommGroup Z] [Module ℚ Z] (cl : Z →ₗ[ℚ] ℚ),
    (∃ z, cl z ≠ 0) → ∀ y : ℚ, ∃ w, cl w = y

/-- Paper statement for `Hodge.Fields123.field1_string`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "The Field-1 label string \texttt{X = V(F) subset P\textasciicircum 5} has 19 characters."
-/
def paper_claim_field1_string : Prop :=
  "X = V(F) subset P^5".length = 19

/-- Paper statement for `Hodge.ClayBlueprint.gadget_does_not_unify`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "There is an \emph{interface} (a type of hosts with a smoothness predicate and, for every host $X$ and degree $k$, types $\mathrm{CH}$ and $H$, a predicate \emph{Hodge} on $H$ and a map $\cl\colon\mathrm{CH}\to H$ all of whose values are Hodge) in which no smooth host carries, in any degree, a Hodge class $\gamma$ with $\cl(z)\neq\gamma$ for all $z$."
-/
def paper_claim_gadget : Prop :=
  ∃ (Var : Type) (smooth : Var → Prop) (CH H : Var → ℕ → Type) (isH : ∀ X k, H X k → Prop)
    (cl : ∀ X k, CH X k → H X k),
    (∀ X k z, isH X k (cl X k z)) ∧ ¬ ∃ X, smooth X ∧ ∃ k γ, isH X k γ ∧ ∀ z, cl X k z ≠ γ

/-- Paper statement for `Hodge.ConjugateFiltration.cl_image_in_hodge_filtration`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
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
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "There are types $\mathrm{CH}$ and $H$, a predicate \emph{Hodge} on $H$ and a map $\cl\colon\mathrm{CH}\to H$ all of whose values are Hodge, such that not every Hodge class equals $\cl(z)$ for some $z$."
-/
def paper_claim_easy_arrow_converse : Prop :=
  ∃ (CH H : Type) (isH : H → Prop) (cl : CH → H),
    (∀ z, isH (cl z)) ∧ ¬ ∀ γ, isH γ → ∃ z, cl z = γ

/-- Paper statement for `Hodge.HardLefschetz.low_dimension_is_not_a_counterexample_host`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "Let hosts carry a smoothness predicate and a dimension $n(X)\in\mathbb{N}$, and let $P(X,k)$ be any property of a host and a degree. If $P(X,0)$ and $P(X,1)$ hold for every smooth $X$, and $P(X,k)$ holds for every smooth $X$ and every $k$ with $n(X)\le k+1$, then $P(X,k)$ holds for every smooth $X$ with $n(X)\le3$ and every $k$."
-/
def paper_claim_low_dim : Prop :=
  ∀ (Var : Type) (smooth : Var → Prop) (n : Var → ℕ) (P : Var → ℕ → Prop),
    (∀ X, smooth X → P X 0) → (∀ X, smooth X → P X 1) →
    (∀ X k, smooth X → n X ≤ k + 1 → P X k) → ∀ X, smooth X → n X ≤ 3 → ∀ k, P X k

/-- Paper statement for `Hodge.Integrated.L_iso_does_not_block_cl_zero`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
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
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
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
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "Over the rationals $Q$ (Lean's \texttt{Std.Internal.Rat}) there are a predicate \emph{Hodge} on $Q$ and a map $\cl\colon Q\to Q$ such that two distinct elements of $Q$ are Hodge, $\cl(z)=0$ for all $z$, and some Hodge class $\gamma$ satisfies $\cl(z)\neq\gamma$ for all $z$."
-/
def paper_claim_filter_rat : Prop :=
  ∃ (isH : Std.Internal.Rat → Prop) (cl : Std.Internal.Rat → Std.Internal.Rat),
    (∃ v₁ v₂, v₁ ≠ v₂ ∧ isH v₁ ∧ isH v₂) ∧ (∀ z, cl z = 0) ∧ ∃ γ, isH γ ∧ ∀ z, cl z ≠ γ

/-- Paper statement for `Hodge.Geometric.X5_is_a_label`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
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
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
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
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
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
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
@section: Section 3 (What Is Lean-Checked), The formal theorem statements
@quote: "Let $E$ be a normed space over $\mathbb{C}$, $z_0\in E$, and $g\colon E\to\mathbb{C}$ analytic at $z_0$ with $g(z_0)\neq0$. Then there is $h\colon E\to\mathbb{C}$, analytic at $z_0$, with $\exp(h(z))=g(z)$ for all $z$ in a neighbourhood of $z_0$."
-/
def paper_claim_exp_germs : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (z₀ : E),
    AnalyticAt ℂ g z₀ → g z₀ ≠ 0 →
      ∃ h : E → ℂ, AnalyticAt ℂ h z₀ ∧ ∀ᶠ z in nhds z₀, Complex.exp (h z) = g z

/-- Paper statement for `Hodge.LowDimensionCores.hard_lefschetz_of_sl2`.
@paper: paper/HODGE_DISPROOF_Technical_Monograph_2026.tex
@sha256: d9f6755a581b0595dc744786844adb6d0c400f44d1af3b60bd4f011a06f7a3e6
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

end Hodge.Semantics
