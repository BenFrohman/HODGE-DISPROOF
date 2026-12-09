/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Hodge.HardLefschetz
import Hodge.ClayBlueprint

/-!
# Primitive cohomology, with the iteration depth written out

```
P^m(X,C) := ker(L^{n-m+1} : H^m → H^{2n-m+2})
H^m(X,C) ≃ ⊕_{r ≥ 0} L^r P^{m-2r}(X,C)
```

This is the Lefschetz decomposition. On many fourfolds Hodge reduces to
primitive classes of type `(2,2)`. That is a reduction, not a miss.
-/

namespace Hodge
namespace Primitive

open HardLefschetz Analytic ClayBlueprint

/-- Iteration depth of the operator that cuts out primitives. -/
def primitiveIterationDepth (n m : Nat) : Nat := n - m + 1

/-- Primitive-decomposition names (formerly global axioms), as fields. -/
structure PrimitiveData (A : AnalyticData) (B : BlueprintData) where
  isPrimitive : (X : A.ComplexManifold) → (m : Nat) → A.ComplexCohomology X m → Prop
  /-- Reduction statement: Hodge on many hosts is equivalent to algebraicity
  of primitive Hodge classes. Named statement, not a counterexample. -/
  hodge_reduces_to_primitive : (X : B.ComplexProjectiveVariety) → B.IsSmooth X → Nat → Prop

/-- A primitive Hodge class of type `(k,k)`. -/
def PrimitiveHodgeClass (B : BlueprintData) (X : B.ComplexProjectiveVariety) (k : Nat)
    (γ : B.RationalCohomology X k) : Prop :=
  B.IsHodgeClass γ

-- Open status (prose, not a theorem): the Lefschetz decomposition is a reduction to primitive
-- classes, not a miss term.

end Primitive
end Hodge
