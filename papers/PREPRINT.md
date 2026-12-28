<!-- Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under CC BY 4.0. -->
# The type of a Hodge counterexample term

**Author:** Benjamin Stanley Frohman (@BenFrohman)
**Date:** 23 September 2026. Integral correction: 28 September 2026.
**License:** CC BY 4.0 (text); the Lean code is Apache-2.0
**Repository:** https://github.com/BenFrohman/hodge-counterexample-audit-schema
**Clay tag:** `clay-statement-open` / `v1.1.0-schema`

> This note records a Lean 4 *type*. It is not a disproof of the Clay Hodge conjecture. The Clay statement is rational. The integral Hodge conjecture is a different sentence, and it is already false for other reasons.

## 1. Official statement (Π, not Σ)

The Hodge conjecture is a Π-sentence over smooth complex projective varieties:

```
∀ X, ∀ γ ∈ Hdg(X), ∃ z, cl_X(z) = γ
```

A disproof would require a geometric Σ-tuple: a concrete smooth complex
projective variety `X`, a valid rational Hodge class `γ`, and a closed
lemma proving non-algebraicity.

Deligne / Clay: every class in `H^{2k}(X,ℚ) ∩ H^{k,k}(X)` is a `ℚ`-linear
combination of classes of algebraic cycles. The coefficients are rational.
Replacing `ℚ` by `ℤ` is the integral Hodge conjecture, stated in §8.
It is not the Clay problem.

## 2. What a local kernel check certifies

In `BenFrohman/HODGE` and this repository, checking

```
⟨D_bad, γ_bad, λ z h_cl => false_of_bad_cl h_cl⟩
```

does not achieve congruence with the Clay statement. The kernel certifies
consistency relative to the custom definitions provided.

On `zeroCycle`, `cl` unfolds to the zero linear map and `γ_bad = 1`.
The kernel equation reduces by δ-unfolding to `0 = 1`, closed by
`zero_ne_one`.

Open arithmetic such as `z.deg * 2 = 5` does not reduce by `decide`
(which requires closed numerals). It is closed by linear integer arithmetic
(`omega`). That even/odd model is the same species as `zeroCycle`: the
obstruction is written into the definition of `cl`.

See `docs/KERNEL_CHECK.md`.

## 3. Datum interface

```lean
def isHodgeDisproof (D : Datum Z V N) (γ : V) : Prop :=
  γ ∈ D.hodgeClasses ∧ ∀ z : Z, D.cl z = γ → False
```

A packed term is `HodgeDisproof` (`D_bad`, `γ_bad`, `γ_isHodge`, `no_cycle`).
`isHodgeDisproof D γ` implies `¬ D.HodgeConjecture`.

On `zeroCycle` (`cl = 0`, `γ = 1`) the third field reduces definitionally
to `0 = 1`. `rfl` proves `cl z = 0`; it does not prove `0 = 1`.

On `ℝ^4`, the Klein quadric, and `ℝ^2 × ℝ^2` the encoding uses `cl = id`,
so `rfl` constructs the cycle. There, `false_of_bad_cl` has no proof for any γ
(`no_false_of_bad_cl_on_P4`, `no_false_of_bad_cl_on_klein`, `no_false_of_bad_cl_on_product`
in `Hodge/FalseOfBadCl.lean`, a legacy module that lake does not build).

## 4. Host comparison

| Host | Definition of `cl` | Normal form of `cl z` | Goal `cl z = γ` | Tactic | Status |
| --- | --- | --- | --- | --- | --- |
| `zeroCycle` | `0` | `0` | `0 = 1` | `exact zero_ne_one` | gadget |
| even/odd model | `z → 2 · deg(z)` | `z.deg * 2` | `z.deg * 2 = 5` | `omega` | gadget; `decide` fails |
| `ℝ^4` | `LinearMap.id` | `z` | `z = γ` | `rfl` | Hodge holds in the encoding |
| Klein `Q^4` | `id` | `z` | `z = γ` | `rfl` | Hodge holds in the encoding |
| `ℝ^2 × ℝ^2` | `id` | `z` | `z = γ` | `rfl` | Hodge holds in the encoding |
| geometric host | `CH^k(X)_ℚ → H^{2k}(X,ℚ)` | not a numeral | `cl_X z = γ` | not `rfl` / not `decide` | missing |

## 5. Geometric host type

The map that would matter for Clay is

```
cl_X : CH^k(X)_ℚ → H^{2k}(X,ℚ)
```

on a named smooth complex projective fourfold, with `γ` in `H^{2k} ∩ H^{k,k}`.

`Hodge/GeometricHost.lean` records those names as `SmoothComplexProj` and
`CycleClassData`. Mathlib 4.22 does not implement Chow groups or Hodge
decomposition over `ℂ`. Declaring the type does not inhabit it.

Named fourfolds recorded as labels: `ℝ^4`, Klein `Q^4`, `ℝ^2 × ℝ^2`.
In the sister encoding they satisfy `HodgeConjecture`.

## 6. Three primitives still required for a Clay close

1. A named nonsingular complex projective variety `X`, given by explicit
   polynomial equations in `ℝ^n` (or an equivalent construction), with a
   nonsingularity proof (Jacobian criterion).
2. A named class `γ ∈ H^{2k}(X,ℚ) ∩ H^{k,k}(X)`: a verified rational
   cohomology class in the Hodge lattice.
3. A global non-algebraicity lemma: a proof that geometric `cl_X` misses
   `γ`. That implication cannot reduce to a numeral identity and cannot be
   evaluated by `rfl` or `decide`.

None of the three is supplied. The Σ-type `ClayDisproof` in `GeometricHost.lean` is inhabited by
labelled rational data (`Hodge.InterfaceObstructions.abstractClayDisproof_interface_inhabited`);
that inhabitant is interface insufficiency, not a counterexample.

## 7. Evidence ledger

Exists:

- the type `isHodgeDisproof` / `HodgeDisproof`;
- gadget inhabitant `zeroCycle` (`cl = 0`, `γ = 1`);
- integral Hodge is independently false (Atiyah–Hirzebruch, Kollár);
- compact Kähler non-projective Hodge is independently false (Voisin 2002).

Does not exist:

- a geometric inhabitant of `isGeometricDisproof`;
- Mathlib congruence of `cl` with `CH^k(X)_ℚ → H^{2k}(X,ℚ)`.

Firewall: missing instance ≠ Hodge is false; `zeroCycle` ≠ a fourfold;
mentioning `cl_X` ≠ a close.

Clay status: **open**.

## 8. Integral Hodge is not this conjecture

Full note: `docs/INTEGRAL_HODGE.md`.

The integral Hodge conjecture asks for surjectivity of

```text
cl_Z : CH^k(X) → H^{2k}(X, Z)
```

onto `H^{2k}(X,Z) ∩ H^{k,k}(X)`. It is false in general: Atiyah–Hirzebruch gave torsion counterexamples, and Kollár gave non-torsion counterexamples on very general hypersurfaces in `P^4`. A class that becomes algebraic after multiplying by an integer is a rational algebraic class, so those counterexamples do not touch Clay.

On the three-chain sextic the rational primitive projection

```text
α = [Π] − (1/6) h^2
```

is not an integral class. Clearing the denominator gives the integral class

```text
β = 6α = h^2 − 6[Π] = [S] − 5[Π],
```

which is orthogonal to `h^2` and is an integral combination of two surfaces. So `β` lies in the image of `cl_Z`. It is not an integral counterexample, and `α = β/6` is not a rational counterexample.

The lattice `Z h^2 + Z[Π]` has discriminant `125`. Whether that lattice is saturated in `H^4(X,Z)` is not decided here. An unsaturated class would be an integral question only. It would still lie in `Q⟨h^2, [Π]⟩`, so it would not be a rational miss.
