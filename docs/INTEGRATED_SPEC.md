<!-- Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0. -->
# Integrated spec is not an airtight disproof

Author: Benjamin Stanley Frohman (@BenFrohman). Apache-2.0.
Date: 23 September 2026.

File: `Hodge/IntegratedSpec.lean`.

The big structure pack names a manifold, filtrations, Lefschetz data, and
Chow. `ClayHodgeConjectureDisproof` is an `∃` parameterized by a projectivity predicate and a
rational-(2,2) predicate. No geometric witness is supplied. It is empty when no manifold is
projective (`no_disproof_without_projectivity`), and dummy carriers inhabit it when the
projectivity predicate holds of a manifold.

## What is not true of the draft

* Zero holes: structures without instances are holes.
* Compilable against Mathlib 4.22: `Mathlib.Geometry.Manifold.Complex`,
  `ModelWithCorners.extI`, `HasExtChartedSpace`, `IsLinearEquivalence`
  are not those names.
* Hard Lefschetz blocks `zeroCycle`: `zeroCycle` is a `Datum`, not an
  instance of these structures. Dummy spaces can still carry dummy isos.
* No synthetic axioms: structure fields are still obligations.
* Airtight Clay close: `γ` is not required to lie in `H^4(X, Q)`, and `M`
  is not required to be projective. Compact Kähler Hodge already fails
  (Voisin 2002).

`cl_in_F` and `cl_in_Fbar` are the easy arrow. Hodge is the converse.

Clay status: **open**.
