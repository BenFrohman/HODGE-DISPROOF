/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Hodge.HardLefschetz

/-!
# Iteration indices for L^r

The compiler treats `H m` and `H (m + 2 * r)` as distinct types.
Composing `L : H^k → H^{k+2}` therefore needs an index identity

```
m + 2 * r + 2 = m + 2 * (r + 1)
```

The primitive sum is indexed by `Fin (m / 2 + 1)` so that `m - 2r ≥ 0`.
These are type-index facts. They do not construct L over ℂ and they
do not inhabit a Clay miss.
-/

namespace Hodge
namespace LefschetzIteration

/-- Definitional step used when composing L with L^r. -/
theorem lefschetz_degree_step (m r : Nat) :
    m + 2 * r + 2 = m + 2 * (r + 1) := by
  omega

theorem lefschetz_degree_zero (m : Nat) :
    m + 2 * 0 = m := by
  omega

/-- Bound on r so that m - 2r stays a Nat. -/
def primitiveSumBound (m : Nat) : Nat := m / 2 + 1

/-- Iteration names (formerly global axioms), as fields over the analytic interface. -/
structure IterationData (A : Analytic.AnalyticData) where
  /-- Named iterated map. Not a LinearMap construction. -/
  lefschetz_operator_pow : (X : A.ComplexManifold) → (m r : Nat) →
    A.ComplexCohomology X m → A.ComplexCohomology X (m + 2 * r)
  /-- Primitive sum indexed by Fin (m/2 + 1). Named, not constructed. -/
  lefschetz_primitive_decomposition_fin : A.ComplexManifold → Nat → Prop

-- Open status (prose, not a theorem): the index identities above construct no miss term.

end LefschetzIteration
end Hodge
