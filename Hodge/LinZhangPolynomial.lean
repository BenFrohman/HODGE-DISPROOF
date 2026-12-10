/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Hodge.LinZhang

/-!
# Variable count for the split polynomial

`f_b` lives in `2m+2` variables. Named, not an `MVPolynomial` object
(this lake project does not import that module).
-/

namespace Hodge
namespace LinZhangPoly

def nVars (m : Nat) : Nat := 2 * m + 2

theorem nVars_fourfold : nVars 2 = 6 := rfl

/-- Ambient projective space is `P^{2m+1}`. -/
def ambientDim (m : Nat) : Nat := 2 * m + 1

theorem ambient_fourfold : ambientDim 2 = 5 := rfl

-- Status (prose, not a theorem): Lin-Zhang Corollary 1.2 (rational Hodge on a very general split
-- hypersurface `X_b`) would exclude a miss on this family. The corollary is cited, not proved here;
-- the former theorem `miss_blocked_if_corollary` only restated it (modus tollens) and was removed.

end LinZhangPoly
end Hodge
