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
#print axioms Hodge.Semantics.clay_term_locked
#print axioms Hodge.Semantics.two_mul_locked
#print axioms Hodge.Semantics.cycle_map_ne_zero_locked
#print axioms Hodge.Semantics.rank_one_surj_locked
#print axioms Hodge.Semantics.field1_string_locked
#print axioms Hodge.Semantics.gadget_locked
#print axioms Hodge.Semantics.cl_easy_arrow_locked
#print axioms Hodge.Semantics.easy_arrow_converse_locked
#print axioms Hodge.Semantics.low_dim_locked
#print axioms Hodge.Semantics.l_iso_cl_zero_locked
#print axioms Hodge.Semantics.no_uniform_miss_term_locked
#print axioms Hodge.Semantics.filter_rat_locked
#print axioms Hodge.Semantics.x5_label_locked
#print axioms Hodge.Semantics.thom_sebastiani_locked
#print axioms Hodge.Semantics.h0_components_locked
#print axioms Hodge.Semantics.exp_germs_locked
#print axioms Hodge.Semantics.sl2_lefschetz_locked
#print axioms Hodge.Semantics.weil_ch0_locked
#print axioms Hodge.Semantics.weil_cl_comm_locked
#print axioms Hodge.Semantics.weil_dim_le_three_locked
#print axioms Hodge.Semantics.weil_low_dim_empty_locked
#print axioms Hodge.Semantics.weil_min_bounds_locked
#print axioms Hodge.Semantics.weil_fourfold_model_locked
#print axioms Hodge.Semantics.weil_dim4_not_forced_locked
#print axioms Hodge.Semantics.weil_sharp_threshold_locked
#print axioms Hodge.Semantics.weil_zero_alg_locked
#print axioms Hodge.Semantics.weil_hyperplane_alg_locked
#print axioms Hodge.Semantics.bs_fourfold_locked
#print axioms Hodge.Semantics.bs_no_data_locked
#print axioms Hodge.Semantics.bs_surviving_locked
#print axioms Hodge.Semantics.bs_nonempty_locked
