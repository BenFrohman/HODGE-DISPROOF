<!-- Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under CC BY 4.0. -->
# The coefficient ring of the Clay Hodge sentence

**Author:** Benjamin Stanley Frohman (@BenFrohman)
**Date:** 29 September 2026
**License:** CC BY 4.0 (text); the Lean code is Apache-2.0
**Repository:** https://github.com/BenFrohman/hodge-counterexample-audit-schema
**Clay tag:** `clay-statement-open`

## Statement

The Clay Millennium problem is the rational Hodge conjecture:

> For every nonsingular complex projective variety `X` and every integer `k ≥ 0`,
> every class in `H^{2k}(X, Q) ∩ H^{k,k}(X)` is a `Q`-linear combination of classes of algebraic cycles.

The coefficient ring is `Q`. This is not a computation. It is the official sentence.

The integral Hodge conjecture replaces `Q` by `Z`. That sentence is already false in general. It is not Clay.

## Ledger letter `Z`

On the special sextic `X = V(F) ⊂ P^5`,

```
F = x0^5 x3 + x3^6 + x1^5 x4 + x4^6 + x2^5 x5 + x5^6,
```

the rational remainder is

```
Z = dim_Q( Hdg^{2}(X) / (im(cl_X) ∩ Hdg^{2}(X)) ).
```

Proved on this host: a rank-3 algebraic span from

```
Gram(h^{2}, [Π], [Π_{-1}]) = [[6,1,1],[1,21,0],[1,0,21]], det = 2604.
```

So `ρ ≥ 3` and `dim im(cl) ≥ 3`. The difference `Z` is uncomputed.

## Status

What the Lean currently says:

```lean
-- Hodge/ClaySpec.lean: the Lean type of a Clay-level counterexample term
structure ClayDisproofTerm where
  X        : SmoothComplexProj
  k        : ℕ
  C        : CycleClassData X k
  γ_Hdg    : C.H2k
  γ_isHodge : γ_Hdg ∈ C.hdg
  false_of_geometric_miss : ∀ z : C.CH, C.cl z = γ_Hdg → False

-- Hodge/InterfaceObstructions.lean (built, locked as `clay_term`; approved by the author on 2026-12-10)
theorem clayDisproofTerm_interface_inhabited : Nonempty Geometric.ClayDisproofTerm
```

The structure is inhabited: the label P4 in degree 2 with `CH = H2k = ℚ`, `hdg = ⊤`, `cl = 0` and `γ = 1` fills every field. That inhabitant is not a counterexample, because no field ties `CycleClassData` to the Chow group, cohomology, Hodge classes or cycle-class map of the variety the label names. No term whose cycle-class data is the geometric cycle-class map of a variety is supplied. (The former `True` marker `no_ClayDisproofTerm_supplied` was removed; see "No `True` statements" in the README.)

Clay remains open.
