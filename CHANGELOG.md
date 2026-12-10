# Changelog

Author: Benjamin Stanley Frohman (@BenFrohman). Apache-2.0.

## v1.2.0-schema — 23 September 2026

- Geometric API structures recorded (`IntegratedGeometry`, `IntegratedSpec`).
- Analytic interface, conjugate filtration, Hard Lefschetz, primitive (2,2)
  fourfold case.
- Local trichotomy note promoted to `docs/TRICHOTOMY.md`.
- `ClayHodgeConjectureDisproof` (both definitions, `Hodge/IntegratedGeometry.lean` and
  `Hodge/IntegratedSpec.lean`) is parameterized by a projectivity predicate and a rational-(2,2)
  predicate, and nothing ties its carriers to geometry. No theorem proves it empty for every choice
  of these predicates. `no_disproof_without_projectivity` proves it empty when the projectivity
  predicate holds of no manifold; with a predicate that holds of a manifold, dummy carriers
  (cohomology `Unit`, Chow group `Empty`) inhabit it. No geometric witness is supplied.
- Clay tag `clay-statement-open`. Authorship © 2026 Benjamin Stanley Frohman.

## v1.0.0-schema — 23 September 2026

Public priority release.

- Lean 4 type `HodgeDisproof` and inhabitant `zeroCycleDisproof`.
- Clay tag `clay-statement-open`. Clay status: OPEN.
- Authorship, copyright 2026 Benjamin Stanley Frohman, Apache-2.0.
- Does not claim a geometric counterexample.
