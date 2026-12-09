/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Hodge.Semantics

/-!
# TruthGateAudit

`#print axioms` for every public theorem of the Truth Gate lock (`Hodge.Semantics`).
Run: `lake env lean TruthGateAudit.lean`. Only `propext`, `Classical.choice`, `Quot.sound`
(or no axiom) are accepted; `scripts/verify-lock.sh` checks the output.
-/

#print axioms Hodge.Semantics.algebraic_le_hodge_locked
#print axioms Hodge.Semantics.to_neg_locked
#print axioms Hodge.Semantics.disproof_pair_locked
#print axioms Hodge.Semantics.zero_sentinel_locked
#print axioms Hodge.Semantics.geometric_disproof_locked
#print axioms Hodge.Semantics.labelled_p4_locked
#print axioms Hodge.Semantics.clay_interface_locked
#print axioms Hodge.Semantics.two_mul_locked
#print axioms Hodge.Semantics.cycle_map_ne_zero_locked
#print axioms Hodge.Semantics.rank_one_surj_locked
#print axioms Hodge.Semantics.field1_string_locked
