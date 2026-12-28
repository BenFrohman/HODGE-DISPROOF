/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Lake

/-!
# lakefile

Machine-checked Lean 4 module.
-/

open Lake DSL

package HodgeInterfaceObstructions

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.22.0"

-- Only the selected Mathlib-backed regression and its import closure.
-- The legacy repository as a whole is not claimed to build.
@[default_target]
lean_lib Hodge where
  roots := #[`Hodge.Basic, `Hodge.Disproof, `Hodge.GeometricHost, `Hodge.ClaySpec,
    `Hodge.InterfaceObstructions,
    -- interface modules whose former global axioms are now structure fields
    `Hodge.AnalyticInterface, `Hodge.ClayBlueprint, `Hodge.ConjugateFiltration,
    `Hodge.HardLefschetz, `Hodge.LefschetzIteration, `Hodge.PeriodInterface,
    `Hodge.PrimitiveDecomposition, `Hodge.FourfoldCase, `Hodge.IntegratedGeometry,
    `Hodge.IntegratedSpec, `Hodge.LinZhang, `Hodge.LinZhangPolynomial, `Hodge.ThomSebastiani,
    `Hodge.LowDimensionCores,
    -- graded Weil interface (assumed fields are structure hypotheses)
    `Hodge.WeilInterface,
    `Hodge.BlochSrinivas,
    `Hodge.FourfoldMissType, `Hodge.RealProjectiveFourfold, `Hodge.SchemeSpec,
    `Hodge.ProjectiveFourfoldSpace, `Hodge.SchemaRegression,
    -- former native_decide modules, now decide +kernel
    `Hodge.X5, `Hodge.Lexicon, `Hodge.Fields123,
    -- Truth Gate lock for the paper (see TRUTH_GATE.md)
    `Hodge.Semantics]

@[default_target]
lean_lib HodgeFrontier where
  roots := #[`HodgeFrontier.LefschetzDecomposition, `HodgeFrontier.ProjectiveSpace]
