/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

/-!
# Analytic interface (structure fields, no axioms)

Names for Stokes, sheaf cohomology, Riemann bilinear relations, the Hodge
filtration, and Griffiths intermediate Jacobians.

This file does **not** prove Hodge false.
Abel–Jacobi is defined on homologically trivial cycles (`ker cl`).
Countability of Hilbert-scheme components does not inhabit
`ClayDisproofStatement`.

No `sorry` is used as a stand-in for a miss lemma.
-/

namespace Hodge
namespace Analytic

/-- The analytic interface as one structure. Every name that used to be a global `axiom` is a
field here, so any statement that uses it takes the interface as an explicit hypothesis. None of
these fields is proved; Prop-valued fields such as `stokes` are named statements, not assertions. -/
structure AnalyticData where
  ComplexManifold : Type
  dim : ComplexManifold → Nat
  compact : ComplexManifold → Prop
  DifferentialForm : ComplexManifold → Nat → Type
  ext_d : (X : ComplexManifold) → (k : Nat) → DifferentialForm X k → DifferentialForm X (k + 1)
  Chain : ComplexManifold → Nat → Type
  chain_boundary : (X : ComplexManifold) → (m : Nat) → Chain X m → Chain X (m - 1)
  /-- Placeholder scalar; not a computation. -/
  integrate : (X : ComplexManifold) → (k : Nat) → Chain X k → DifferentialForm X k → Float
  /-- Stokes as a named statement, not a proved theorem. -/
  stokes : (X : ComplexManifold) → (k : Nat) → Chain X (k + 1) → DifferentialForm X k → Prop
  AbelianSheaf : ComplexManifold → Type
  SheafCohomology : (X : ComplexManifold) → Nat → AbelianSheaf X → Type
  HodgeForm : ComplexManifold → Nat → Nat → Type
  wedge : (X : ComplexManifold) → (k m : Nat) →
    DifferentialForm X k → DifferentialForm X m → DifferentialForm X (k + m)
  /-- Riemann bilinear relations, named. Not evaluated. -/
  riemann_first : ComplexManifold → Prop
  riemann_second : ComplexManifold → Prop
  ComplexCohomology : ComplexManifold → Nat → Type
  HodgeFiltrationStep : ComplexManifold → Nat → Nat → Type
  hodge_filtration_decreasing : ComplexManifold → Nat → Nat → Prop
  hodge_filtration_base : ComplexManifold → Nat → Prop
  hodge_filtration_vanishing : ComplexManifold → Nat → Nat → Prop
  HodgeSubspace : ComplexManifold → Nat → Nat → Type
  hodge_graded_piece : ComplexManifold → Nat → Nat → Prop
  /-- Griffiths torus. -/
  IntermediateJacobian : ComplexManifold → Nat → Type
  /-- Domain of Abel–Jacobi: cycles already in the kernel of cl. -/
  HomologicallyTrivialCycles : ComplexManifold → Nat → Type
  AbelJacobi : (X : ComplexManifold) → (k : Nat) →
    HomologicallyTrivialCycles X k → IntermediateJacobian X k
  /-- Countability of algebraic components of J^k. Different theorem. -/
  AJ_image_countable_union : ComplexManifold → Nat → Prop

-- Open status (prose, not a theorem): no field of `AnalyticData` supplies a term of
-- `ClayBlueprint.ClayDisproofStatement`; the rational Hodge conjecture remains OPEN.

end Analytic
end Hodge
