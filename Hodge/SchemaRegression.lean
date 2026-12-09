/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Hodge.RealProjectiveFourfold
import Hodge.SchemeSpec
import Hodge.IntegratedSpec
import Hodge.IntegratedGeometry
import Hodge.FourfoldMissType
import Hodge.ProjectiveFourfoldSpace

-- These regression proofs check the targets' logical content, not geometric realization.

/-!
# Hodge.SchemaRegression

Machine-checked Lean 4 module.
-/

example (S : Hodge.RealFourfoldSpec.SchemeData) (C : Hodge.RealFourfoldSpec.CohomologyData S) :
    ¬ Hodge.RealFourfoldSpec.RationalHodgeConjectureIsFalse S C (fun _ _ => False) := by
  exact Hodge.RealFourfoldSpec.no_disproof_without_hodge_classes S C _ (fun _ _ h => h)

example : ¬ Hodge.IntegratedSpec.ClayHodgeConjectureDisproof
    (fun _ => False) (fun _ _ _ => True) := by
  exact Hodge.IntegratedSpec.no_disproof_without_projectivity _ _ (fun _ h => h)

example (S : Hodge.SchemeSpec.SchemeData) (C : Hodge.SchemeSpec.CohomologyData S)
    (cl : (F : Hodge.SchemeSpec.RealProjectiveFourfold S) →
    C.ChowGroupSurfacesQ F → C.SingularCohomologyQ F 4)
    (h : ∀ F γ, ∃ z, cl F z = γ) :
    ¬ Hodge.SchemeSpec.ClayFourfoldDisproofOnSchemes S C cl :=
  Hodge.SchemeSpec.no_disproof_of_surjective S C cl h

#print axioms Hodge.RealFourfoldSpec.no_disproof_without_hodge_classes
#print axioms Hodge.SchemeSpec.no_disproof_of_surjective
#print axioms Hodge.IntegratedSpec.no_disproof_without_projectivity
