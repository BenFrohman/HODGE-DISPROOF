# Graded Weil interface: sharp threshold (Truth Gate firewall note)

Module: `Hodge/WeilInterface.lean` (namespace `Hodge.Interface`), built by lake and covered by the
kernel-certificate workflow (every theorem of every built module is audited; no skip lists).
Paper: Section 3, subsection "Sharp Threshold of the Graded Weil Interface".
Lock: ten entries `weil_*` in `truth-gate.lock.json` / `Hodge/Semantics.lean`, all
approved by the author on 2026-12-10 ("approve it all! i do.", 2026-12-10 3:41 PM CT).

## Firewall (read this first)

- These are theorems about the `GradedCycleData` interface only. They are not theorems about
  varieties, their Chow groups or their cohomology.
- `hodge_deg0`, `lefschetz_1_1`, `lefschetz_inv_le_one` and `hard_lefschetz` are **assumed
  structure fields**. They are hypotheses, not proofs. Nothing in this repository proves them for
  any variety.
- Relative to those assumed fields, the interface narrows any counterexample
  (`GradedClayDisproofTerm`) to `dim ≥ 4` and `2 ≤ k ≤ dim − 2`
  (`Hodge.Interface.min_counterexample_bounds`). Where a class is "forced to be algebraic", that
  is forced **within the interface, given its assumed fields**, not unconditionally.
- Under these interface axioms the boundary is exactly dimension 4: in dimension 4, degree 2 the
  interface is inhabited by `Hodge.Interface.fakeCycleData` on `Hodge.Interface.fakeFourfold`
  (`Hodge.Interface.fourfold_codim2_inhabited_under_weil_axioms`). That model is
  **non-geometric**: an abstract graded ℚ-vector space with Betti numbers 1, 1, 2, 1, 1 on a
  one-point space labelled `dim = 4`. It is a model of the abstract interface, not a variety. It
  is **not** a counterexample to the Hodge conjecture and **not** an inhabitant of the original
  `ClayDisproofTerm`. It shows only that the four assumed fields do not settle dimension 4,
  codimension 2, so new geometric input is needed there.
- This is an independence boundary for these interface axioms. It neither proves nor refutes the
  Hodge conjecture. The original `ClayDisproofTerm` and the general rational Hodge conjecture
  remain **open**.

## Theorems (all kernel-checked, axioms only `propext`, `Classical.choice`, `Quot.sound`)

| Lean name | Statement (about the interface only) |
|---|---|
| `Hodge.Interface.ch0_nontrivial` | `CH 0` is nontrivial in every `GradedCycleData` |
| `Hodge.Interface.cl_comm_iterL` | `cl` commutes with every iterate of the Lefschetz maps if it commutes with one step |
| `Hodge.Interface.hodge_true_in_dim_le_three` | relative to the assumed fields: every class of `hdg k` is in the range of `cl k` when `dim ≤ 3` |
| `Hodge.Interface.low_dim_disproof_isEmpty` | relative to the assumed fields: no `GradedClayDisproofTerm` with `dim ≤ 3` |
| `Hodge.Interface.min_counterexample_bounds` | relative to the assumed fields: every `GradedClayDisproofTerm` has `4 ≤ dim`, `2 ≤ k`, `k + 2 ≤ dim` |
| `Hodge.Interface.fourfold_codim2_inhabited_under_weil_axioms` | a `GradedClayDisproofTerm` with `dim = 4`, `k = 2` exists (non-geometric model) |
| `Hodge.Interface.dim4_codim2_not_forced_by_interface` | the interface does not force every class of `hdg 2` to be algebraic when `dim = 4` |
| `Hodge.Interface.weil_axioms_sharp_threshold` | the three facts above together: bounds, empty for every `dim = n ≤ 3`, inhabited at `dim = 4`, `k = 2` |
| `Hodge.Interface.zero_is_algebraic` | `cl k 0 = 0` |
| `Hodge.Interface.hyperplane_power_is_algebraic` | the classes `L^k (cl [X])` are in the range of `cl k` |

Design remarks (not theorems): the interface has ℚ-coefficients (`Module ℚ`), so integral torsion
(for example Atiyah–Hirzebruch torsion classes) is invisible to it by design; the Lefschetz
operator field restricts it to projective-style models (Voisin's non-projective Kähler examples
are outside it by design). `zero_is_algebraic` and `hyperplane_power_is_algebraic` are not
theorems about Atiyah–Hirzebruch or Voisin.

The proof of `min_counterexample_bounds` excludes the cases `k = 0`, `k = 1` (fields
`hodge_deg0`, `lefschetz_1_1`), `k = dim` and, when `dim ≥ 2`, `k = dim − 1` (pull back along hard
Lefschetz with `lefschetz_inv_le_one`), and closes with `omega`. An outside draft of this proof
failed at `dim = 1`, `k = 0` (it needed `2·(dim − k) ≤ dim` there); the committed proof does not
use that inequality.

## Geometric dictionary (what the interface is a shadow of)

| Field group | Intended geometric meaning (not implemented) |
|---|---|
| `fundClass`, `cl_fund_ne_zero` | the class of `X` in `CH^0`, with nonzero cycle class |
| `hyperplane`, `L_H`, `L_CH`, `cl_comm_L` | a hyperplane class and cup/intersection product with it |
| `trace`, `poincare`, `poincare_nondeg` | the trace map and Poincaré duality |
| `hard_lefschetz`, `lefschetz_inv_le_one` | hard Lefschetz, and its inverse on Hodge classes in degrees ≤ 1 |
| `hodge_deg0`, `lefschetz_1_1` | the Hodge conjecture in degree 0 and the Lefschetz (1,1) theorem |

Eliminated regime (within the interface): `dim ≤ 3`, or `k ≤ 1`, or `k ≥ dim − 1`
(`low_dim_disproof_isEmpty`, `min_counterexample_bounds`). Minimal surviving threshold: `dim = 4`,
`k = 2` (`fourfold_codim2_inhabited_under_weil_axioms`). The gap: the interface is only the
linear-algebraic shadow. Real `CH^k(X)` (cycles modulo rational equivalence), singular
`H^{2k}(X(ℂ), ℚ)` and the geometric cycle class map are not in it. Closing the gap needs a
`GradedCycleData` instantiated from actual algebraic geometry, which this repository does not
provide.

## Next layers (FUTURE WORK, not implemented)

None of the following is implemented in this repository. Each item would replace assumed fields
of `GradedCycleData` with real objects; together they would rule out the non-geometric model
`fakeFourfold`.

1. Singular cohomology, cup product and Poincaré duality of the carrier. At the pinned Mathlib
   (`v4.22.0`) `Mathlib/AlgebraicTopology/SingularHomology/Basic.lean` provides the singular chain
   complex functor and `singularHomologyFunctor` (with a computation for totally disconnected
   spaces). It does not provide singular cohomology, cup products, homotopy invariance,
   Mayer–Vietoris for singular homology or Poincaré duality.
2. Dolbeault cohomology, Kähler and Fubini–Study metrics, and the Hodge decomposition.
3. `Pic`, `c_1` via the exponential sequence, Weil = Cartier divisors, and the Lefschetz (1,1)
   theorem.
4. Chow groups as cycles modulo rational equivalence, with `ord_V` via discrete valuation rings.
5. The geometric cycle class map: fundamental classes, ℙ¹-invariance and Hodge type.

Further refinements that would also exclude `fakeFourfold`: a ring structure (cup product), the
Künneth formula and the diagonal class with Bloch–Srinivas for `CH_0 = ℚ`, functoriality
(pullback and pushforward), blowups, and the Hodge–Riemann bilinear relations (polarization).

Milestones: **M1** `H2k :=` singular cohomology of the carrier; **M2** a `GradedCycleData`
instance for ℙⁿ(ℂ); **M3** curves and surfaces.

Caveat: a ℙⁿ instance whose `CH` and `H2k` are just ℚ with the right ranks is only a model with
ℙⁿ's numbers. It is not genuine geometry unless it is built on real singular cohomology (M1).

## What Mathlib lacks

Mathlib (at the pinned `v4.22.0`) has no Chow groups, no geometric cycle class map, no Dolbeault
cohomology and no Hodge decomposition. Even with all of those, the general statement is the open
problem itself: the rational Hodge conjecture remains open.
