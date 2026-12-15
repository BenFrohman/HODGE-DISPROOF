# Bloch–Srinivas factorization field (Truth Gate firewall note)

Module: `Hodge/BlochSrinivas.lean` (namespace `Hodge.Interface`), built by lake and covered by the
kernel certificate. Paper: Section 3, "The Bloch–Srinivas Factorization Field". Lock: four entries
`bs_*`, all recorded **APPROVED** under the standing rule of 2026-12-15 (paper verified to match the proven Lean statements).

## Firewall

- `BlochSrinivasData` adds, on top of `GradedCycleData`, a product, a degree map `deg0` on
  0-cycles (equal to `trace ∘ cl`), a diagonal class acting as the identity, and the **assumed
  field** `bloch_srinivas_decomp`. That field packages Bloch–Srinivas (for `CH_0 = ℚ`, i.e.
  injective `deg0`) together with a Gysin- and Hodge-compatible factorization through a
  lower-dimensional `GradedCycleData`. It is a hypothesis, not a proof.
- `hodge_fourfold_of_trivial_ch0` holds **assuming the Bloch–Srinivas factorization field**. On a
  host with `dim = 4` and injective `deg0`, every class of `hdg 2` is in the range of `cl 2`. It is
  a short consequence of that assumption and of `lefschetz_1_1` on the lower-dimensional data.
- `no_bloch_srinivas_of_missed_class` and its instance `fakeFourfold_no_bloch_srinivas` show only
  that a datum with injective `trace ∘ cl` and a missed class of `hdg 2` cannot carry the extra
  structure. In particular the particular fake model `fakeCycleData` cannot. Other non-geometric
  models might.
- `surviving_fourfold_has_nontrivial_ch0`: assuming the field, the surviving frontier of the
  interface is `dim ≥ 4` with non-injective `deg0`.
- Non-vacuity (`blochSrinivasData_nonempty_example`): the structure is satisfiable, with an
  injective `deg0`, on `lineData`, an abstract model with the Betti numbers of ℙ¹ and the
  decomposition realized through the point model `pointData`. These models are not varieties. So
  the structure is consistent, and the theorems above are not vacuously true.
- Nothing here proves or refutes the Hodge conjecture, which remains **open**.

## `#print axioms`

Each theorem depends only on `propext`, `Classical.choice` and `Quot.sound` (see the
kernel-certificate artifact of the CI run).
