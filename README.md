[![Selected schema regressions](https://github.com/BenFrohman/hodge-counterexample-audit-schema/actions/workflows/schema.yml/badge.svg)](https://github.com/BenFrohman/hodge-counterexample-audit-schema/actions/workflows/schema.yml)

# Hodge Counterexample Audit Schema

[![DOI v1.1.4](https://zenodo.org/badge/DOI/10.5281/zenodo.25372959.svg)](https://doi.org/10.5281/zenodo.25372959) [![DOI all versions](https://zenodo.org/badge/DOI/10.5281/zenodo.23653000.svg)](https://doi.org/10.5281/zenodo.23653000) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE) [![Paper: CC BY 4.0](https://img.shields.io/badge/Paper-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)

**Author:** Benjamin Stanley Frohman (@BenFrohman)
**Copyright:** (c) 2026 Benjamin Stanley Frohman.
**License:** Lean code and scripts: Apache-2.0. Paper (`paper/`, `papers/`): Creative Commons Attribution 4.0 International (CC BY 4.0). See `LICENSE`, `NOTICE`, `NOTICE.md`, `AUTHORS.md`, `COPYRIGHT`.
**Visibility:** public. Forking allowed. Issues enabled. No repository rulesets.

https://github.com/BenFrohman/hodge-counterexample-audit-schema

This repository records the Lean 4 type of a Hodge counterexample term and an automated audit framework for candidate geometric inputs. All results are conditional on explicit structure hypotheses, and the rational Hodge conjecture remains open.

## Access

| Field | Value |
|---|---|
| Visibility | public |
| Default branch | `main` |
| Forking | allowed |
| Issues | enabled |
| Rulesets | none |
| License | Code: Apache-2.0; paper: CC BY 4.0 |
| Clone | `git clone https://github.com/BenFrohman/hodge-counterexample-audit-schema.git` |

## Lean files

| File | Role |
|---|---|
| `Hodge/Basic.lean` | `Datum`, `HodgeConjecture` |
| `Hodge/Disproof.lean` | `isHodgeDisproof`, gadget `zeroCycle` (quarantined) |
| `Hodge/FalseOfBadCl.lean` | third-field reduction on the gadget |
| `Hodge/Typecheck.lean` | Prop vs structure |
| `Hodge/GeometricHost.lean` | named fourfolds as labels |
| `Hodge/GeometricDictionary.lean` | Z/V/N/cl → Chow/Betti/OffDiag/cl_X |
| `Hodge/ClayStructure.lean` | typeclass gate; no gadget instance |
| `Hodge/ClaySpec.lean` | `ClayDisproofTerm`: inhabited by labelled rational data (`clayDisproofTerm_interface_inhabited`), so it is not uninhabited; that inhabitant is not a counterexample, and no term with the geometric cycle-class map of a variety is supplied |
| `Hodge/ClayBlueprint.lean` | Clay Σ-sentence over the explicit structure `BlueprintData` (its fields are hypotheses, not axioms); no miss axiom |
| `Hodge/WeilInterface.lean` | graded Weil interface `GradedCycleData` (four assumed fields: hypotheses, not proofs), `GradedClayDisproofTerm`, `weil_axioms_sharp_threshold`: empty for `dim ≤ 3`, inhabited at `dim = 4`, `k = 2` by the non-geometric model `fakeFourfold` / `fakeCycleData` (not a variety, not a Hodge counterexample); see `docs/WEIL_INTERFACE.md` |
| `Hodge/BlochSrinivas.lean` | `BlochSrinivasData` on `GradedCycleData`; its field `bloch_srinivas_decomp` is assumed (a hypothesis, not a proof). `hodge_fourfold_of_trivial_ch0` holds assuming that field; `fakeFourfold_no_bloch_srinivas` (this fake model only); non-vacuity witness `blochSrinivasData_nonempty_example`; see `docs/BLOCH_SRINIVAS.md` |

## No `True` statements

No theorem has the statement `True` or a `True` disjunct. Earlier editions had 28 theorems whose statement was `True` and one (`cl_image_in_hodge_filtration`) of the form `P ∨ True`. Nine of them are now real statements with full proofs and Truth Gate lock entries (see Section 3 of the paper): `gadget_does_not_unify`, `cl_image_in_hodge_filtration` (the linear algebra F^k ∩ conj(F^k) = H^{k,k} in weight 2k; applying it to an actual cycle class needs two named hypotheses, membership in F^k and reality, that are classical Hodge theory not in Mathlib), `easy_arrow_is_not_the_conjecture`, `low_dimension_is_not_a_counterexample_host` (conditional on three named hypotheses, none proved here: Hodge in degree 0; Lefschetz (1,1); hard Lefschetz in high degrees), `L_iso_does_not_block_cl_zero`, `no_constructor`, `nontrivial_does_not_kill_Rat`, `X5_is_a_label` and `thom_sebastiani_tensor`. The tenth, `miss_blocked_if_corollary`, only restated Lin-Zhang Corollary 1.2 (cited, not proved here) by modus tollens and was removed. The other nineteen recorded open or unfilled states. Each either is equivalent to, or implies, the Hodge conjecture or its negation, or needs foundations Mathlib lacks (Hodge structures, Picard groups of complex surfaces, Chow rings, hard Lefschetz, the Lin-Zhang argument), so those theorems were removed and are stated as prose below. The kernel-certificate audit also fails if any built module declares an `axiom`. `scripts/check_no_true.py` (run by the Truth Gate and the kernel-certificate workflow) and the kernel-level audit in `certificates/tools/gen_audit.py` fail if a `True` statement comes back. There are no skip lists.

The three named hypotheses of `low_dimension_is_not_a_counterexample_host` (Hodge in degree 0, Lefschetz (1,1), hard Lefschetz) are not proved, and they cannot be stated for actual varieties with Mathlib, which has no Chow groups, no cycle class map and no Hodge decomposition. `Hodge/LowDimensionCores.lean` proves, with lock entries, the parts that can be stated: on a compact, locally connected space every locally constant ℚ-valued function is a ℚ-combination of indicator functions of finitely many connected components (`locallyConstant_eq_sum_components`); every holomorphic germ that does not vanish is an exponential (`exp_surjective_on_nonvanishing_germs`, exactness of the exponential sequence at 𝒪*); and for an sl₂-triple (H, L, Λ) on a finite-dimensional space in characteristic 0, L^k maps the (−k)-eigenspace of H bijectively onto the k-eigenspace (`hard_lefschetz_of_sl2`, the linear algebra of hard Lefschetz). Still missing, and each a multi-year formalization: singular cohomology of complex varieties with H^0 = locally constant functions, Chow groups and the cycle class map; sheaf cohomology with its long exact sequence, Pic = H^1(𝒪*), the first Chern class, Dolbeault/Hodge decomposition and GAGA; the Kähler identities and the Hodge theorem on harmonic forms.

Open status (prose, not theorems): no geometric term of any counterexample target in this repository (`ClayDisproofStatement`, `ClayFourfoldNegation`, `ClayHodgeConjectureDisproof`, `RationalHodgeConjectureIsFalse`, `ClayFourfoldDisproofOnSchemes`, or `ClayDisproof` with the geometric cycle-class map of a variety) is supplied. The analytic interface, the Lefschetz index identities, the primitive decomposition and the period interface construct no such term. There is no global closure of the fourfold case and no miss axiom. The Lin-Zhang family is a positive family; outside it the fourfold case is open. The Noether-Lefschetz theorem is cited from the literature and is not formalized here. The rational Hodge conjecture remains **open**.

`ClayDisproofTerm` is not uninhabited (proved, not conditional): `Hodge.InterfaceObstructions.clayDisproofTerm_interface_inhabited : Nonempty Geometric.ClayDisproofTerm` builds a term from the label P4 in degree 2 with `CH = H2k = ℚ`, `hdg = ⊤`, `cl = 0` and `γ = 1` (lock entry `clay_term`; approved by the author on 2026-12-10). That term is not a counterexample: no field of `CycleClassData` ties it to the Chow group, the cohomology, the Hodge classes or the cycle-class map of the variety the label names, so the structure does not faithfully encode a counterexample to the Hodge conjecture. A faithful encoding needs those geometric objects, which Mathlib 4.22 does not provide; with them, proving the type empty would be the Hodge conjecture itself, which remains open.

## Paper PDF

`paper/HODGE_DISPROOF_Technical_Monograph_2026.pdf` is the official artifact (`hodge-disproof-paper-pdf`) of a successful run of the Paper CI workflow, which builds `paper/HODGE_DISPROOF_Technical_Monograph_2026.tex` with Tectonic and `paper/frohman-paper.sty`; it is committed byte for byte, not built by hand. The paper's version DOI is [10.5281/zenodo.25372959](https://doi.org/10.5281/zenodo.25372959) (version 1.1.4, 18 December 2026, the newest version; cite this one). Prior versions: v1.1.3 [10.5281/zenodo.25259152](https://doi.org/10.5281/zenodo.25259152); v1.1.2 [10.5281/zenodo.25139480](https://doi.org/10.5281/zenodo.25139480); v1.1.1 [10.5281/zenodo.25063322](https://doi.org/10.5281/zenodo.25063322); v1.1.0 [10.5281/zenodo.25010711](https://doi.org/10.5281/zenodo.25010711); v1.0.0 [10.5281/zenodo.23653001](https://doi.org/10.5281/zenodo.23653001). Concept DOI (all versions): [10.5281/zenodo.23653000](https://doi.org/10.5281/zenodo.23653000). The superseded edition of October 25, 2026, with the old "31-Module" title and its old DOI, is kept for the record in `paper/archive/` (see `paper/archive/README.md`).

## Docs

`docs/CLAY_BLUEPRINT.md`, `docs/CLAY_DISPROOF_SPEC.md`, `docs/CLAY_STRUCTURE.md`, `docs/CLAY_TAG.md`, `docs/GEOMETRIC_REPLACEMENT.md`, `docs/KERNEL_CHECK.md`, `docs/RELEASE.md`, `docs/WEIL_INTERFACE.md`, `docs/BLOCH_SRINIVAS.md`, `papers/PREPRINT.md`.

## Firewall

- missing instance ≠ Hodge is false
- `zeroCycle` ≠ a counterexample
- a typeclass or axiom naming `cl_X` ≠ a disproof
- an unconstrained `CycleClassData` inhabitant (`CH := PUnit`, `cl := 0`) ≠ a counterexample
- sharp boundary of the graded Weil interface (`Hodge.Interface.weil_axioms_sharp_threshold`): relative to the assumed fields of `GradedCycleData` (degree 0, Lefschetz (1,1), Poincaré duality, hard Lefschetz, inverse Lefschetz in degrees ≤ 1; hypotheses, not proofs) there is no `GradedClayDisproofTerm` with `dim ≤ 3`, and every one has `4 ≤ dim` and `2 ≤ k ≤ dim − 2`; a class is forced algebraic there only within the interface, given its assumed fields. At `dim = 4`, `k = 2` the interface is inhabited by `fakeFourfold`, a kernel-checked **non-geometric** model (an abstract graded ℚ-vector space with Betti numbers 1, 1, 2, 1, 1 and a missed class in degree 2). This is an independence boundary for these interface axioms only: it neither proves nor refutes the Hodge conjecture, it is not a geometric counterexample, and it is not an inhabitant of the original `ClayDisproofTerm`
- Clay status for rational Hodge remains **open**

## Graded Weil interface (sharp threshold)

`Hodge/WeilInterface.lean` proves, about the `GradedCycleData` interface only:

- These are theorems about the `GradedCycleData` interface only.
- `hodge_deg0`, `lefschetz_1_1`, `lefschetz_inv_le_one` and `hard_lefschetz` are assumed structure fields. They are hypotheses, not proofs.
- The interface narrows any counterexample to `dim ≥ 4` and `2 ≤ k ≤ dim − 2` (`min_counterexample_bounds`, `low_dim_disproof_isEmpty`, `hodge_true_in_dim_le_three`; the last is relative to the interface's assumed fields).
- Under these interface axioms the boundary is exactly dimension 4: the non-geometric model `fakeFourfold` (an abstract graded vector space, not a variety, not a Hodge counterexample) inhabits `dim = 4`, `k = 2` (`fourfold_codim2_inhabited_under_weil_axioms`, `weil_axioms_sharp_threshold`).
- The original `ClayDisproofTerm` and the general Hodge conjecture stay open. Nothing here proves or disproves Hodge.

The ten lock entries for these theorems were approved by the author on 2026-12-10 ("approve it all! i do.", 2026-12-10 3:41 PM CT). Details, the geometric dictionary and the design remarks: `docs/WEIL_INTERFACE.md`.

### Bloch–Srinivas factorization field

`Hodge/BlochSrinivas.lean`: assuming the Bloch–Srinivas factorization field `bloch_srinivas_decomp` (an assumed structure field: Bloch–Srinivas plus a Gysin- and Hodge-compatible factorization, not proved), a `dim = 4` datum with injective degree map on 0-cycles has every class of `hdg 2` algebraic within the interface. That is a short consequence of the assumption. The fake model `fakeCycleData` cannot carry this structure, but other non-geometric models might. The structure is satisfiable on an abstract ℙ¹-numbers model (non-vacuity). The surviving frontier is `dim ≥ 4` with non-injective `deg0`. The Hodge conjecture stays open. The four lock entries (`bs_*`) are recorded as APPROVED under the standing rule of 2026-12-15, after the paper was verified to match the proven Lean statements; the structure field stays assumed, not proved.

### Next layers (FUTURE WORK, not implemented)

Nothing below is implemented. Each tier would replace assumed fields of `GradedCycleData` with real objects and would rule out `fakeFourfold`:

1. singular cohomology, cup product and Poincaré duality of the carrier (pinned Mathlib has only the singular chain complex and `singularHomologyFunctor` in `Mathlib/AlgebraicTopology/SingularHomology/Basic.lean`; no singular cohomology, cup product, homotopy invariance or Mayer–Vietoris for it);
2. Dolbeault cohomology, Kähler/Fubini–Study metrics and the Hodge decomposition;
3. `Pic`, `c_1` via the exponential sequence, Weil = Cartier divisors, Lefschetz (1,1);
4. Chow groups as cycles modulo rational equivalence, `ord_V` via DVRs;
5. the geometric cycle class map: fundamental classes, ℙ¹-invariance, Hodge type.

Also needed: a ring structure, Künneth and the diagonal class with Bloch–Srinivas for `CH_0 = ℚ`, functoriality, blowups, Hodge–Riemann bilinear relations and polarization. Milestones: M1 `H2k :=` singular cohomology of the carrier; M2 a `GradedCycleData` instance for ℙⁿ(ℂ); M3 curves and surfaces. Caveat: a ℙⁿ instance whose `CH` and `H2k` are just ℚ with the right ranks is only a model with ℙⁿ's numbers, not genuine geometry, unless it is built on real singular cohomology (M1).

### What Mathlib lacks

Mathlib (pinned `v4.22.0`) has no Chow groups, no geometric cycle class map, no Dolbeault cohomology and no Hodge decomposition. Even with all of those, the general statement is the open problem itself.

---
## Archival DOI & Cryptographic Provenance

- **Zenodo version DOI (v1.1.4, newest, cite this):** [10.5281/zenodo.25372959](https://doi.org/10.5281/zenodo.25372959)
- **Zenodo concept DOI (all versions):** [10.5281/zenodo.23653000](https://doi.org/10.5281/zenodo.23653000)
- **Author:** Benjamin Stanley Frohman (ORCID: [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718))
- **License:** Lean code: Apache License, Version 2.0; paper: CC BY 4.0 (`Copyright (c) 2026 Benjamin Stanley Frohman`)
- **Earliest Commit Provenance:** `974ac90ad5b6e7b134a51a37ea1b9131f8cc77c3` (2026-09-23 02:28:40 PM CDT (UTC-5))
- **SealGuard SHA-256 Merkle Root:** `412a9c8922e6c9d698f4b8995b05b7a94be80131c053eea2e8b636ee0c22a41a` (`PROVENANCE_MERKLE_ROOT.json`)
- **Titan Audit Certificate:** `audit/TITAN_AUDIT_CERTIFICATE.json` (Ed25519 key `b428fb72676f1c52`)
- **Scope & Scientific Boundary:** Formalizes the type-theoretic verification schema and audit ledger for testing candidate counterexamples in Lean 4; explicitly records Clay status as OPEN and does not claim an inhabited unconditional disproof.

## Zenodo archive

- [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23653000.svg)](https://doi.org/10.5281/zenodo.23653000) HODGE-DISPROOF: Dependent Type-Theoretic Schema and Lean 4 Audit Framework for Rational Hodge Counterexample Candidates — all versions: [10.5281/zenodo.23653000](https://doi.org/10.5281/zenodo.23653000)
- [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23867520.svg)](https://doi.org/10.5281/zenodo.23867520) HODGE-DISPROOF: Dependent Type-Theoretic Schema and 31-Module Lean 4 Audit Framework for Rational Hodge Counterexample Candidates — all versions: [10.5281/zenodo.23867520](https://doi.org/10.5281/zenodo.23867520); latest version: [10.5281/zenodo.23867521](https://doi.org/10.5281/zenodo.23867521)

## Citation

Cite this work with [`CITATION.cff`](CITATION.cff) (GitHub's "Cite this repository" button); it points at the newest version, v1.1.4, [10.5281/zenodo.25372959](https://doi.org/10.5281/zenodo.25372959). Zenodo concept DOI (all versions): [10.5281/zenodo.23653000](https://doi.org/10.5281/zenodo.23653000).
