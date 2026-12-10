<!-- Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0. -->
# Fermat quintic fourfold label X_5

**Author:** Benjamin Stanley Frohman (@BenFrohman)
**License:** Apache-2.0
**Clay tag:** `clay-statement-open`
**Sister algebra:** `BenFrohman/HODGE` `Hodge/FermatQuintic.lean`

`X5` is a `SmoothComplexProj` label for

```text
X_5 = V(x0^5 + x1^5 + x2^5 + x3^5 + x4^5 + x5^5) ⊂ P^5.
```

It is not `T_F`. It is not `∑ x_i^5 - 5 ∏_{i=0}^5 x_i`.
That product is degree 6 and does not cut a projective hypersurface.

Hodge numbers of a smooth quintic fourfold: `h^{3,1}=120`, not 0.
AMV: integral Hodge holds on this named Fermat host. Island, not a miss.
Ledger `Z` on the chain sextic `V(F)` stays uncomputed.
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
