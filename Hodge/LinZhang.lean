/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

/-!
# Lin-Zhang split hypersurfaces (literature host)

Citation interface for arXiv:2609.03784v1 (Lin-Zhang, 3 Sep 2026).
This is a *positive* family: Hodge is claimed to hold on `X_b`.
It is not a miss. It is not a Lean construction of the proof.
-/

namespace Hodge
namespace LinZhang

/-- Parameters of the split family. -/
structure SplitParams where
  m : Nat
  d : Nat
  m_ge : 2 ≤ m
  d_ge : 7 ≤ d

/-- Lin–Zhang citation names (formerly global axioms), as fields. -/
structure LinZhangData where
  /-- Citation name for the very-general split hypersurface in `P^{2m+1}`. -/
  SplitHypersurface : SplitParams → Type
  /-- Literature claim: Corollary 1.2, a named statement, not a Lean proof. -/
  corollary_1_2_rational_Hodge : (p : SplitParams) → SplitHypersurface p → Prop

-- Literature status (prose, not theorems): Lin-Zhang's family is a positive family (Hodge is
-- claimed to hold on it), so it is not a miss; and Hodge on one family is not Hodge for all X.

end LinZhang
end Hodge
