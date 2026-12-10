/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

/-!
# Letter lock

Clay coefficients are `Q`.
The ledger letter `Z` is a cokernel dimension, not `ℤ`.
`F` is the host polynomial. `H` is cohomology. `C` is data or `ℂ`.

This file does not inhabit a miss term.
-/

namespace Hodge
namespace Lexicon

/-- Clay coefficient field, as a name. Not a computation. -/
def clayCoefficientRing : String := "Q"

theorem clayCoefficientRing_is_Q : clayCoefficientRing = "Q" := rfl

/-- Ledger letter Z means the rational cokernel, not the integers. -/
def ledgerZMeans : String :=
  "dim_Q (Hdg^2 / (im(cl) ∩ Hdg^2)), uncomputed on V(F)"

theorem ledgerZ_not_integers : ledgerZMeans ≠ "Z" := by decide +kernel

/-- Host polynomial name. -/
def hostPolynomialName : String := "F"

theorem hostPolynomialName_is_F : hostPolynomialName = "F" := rfl

-- Status line (prose, not a theorem): the rational Hodge conjecture is OPEN.

end Lexicon
end Hodge
