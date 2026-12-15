# TRUTH GATE: read this first

Author: Benjamin Stanley Frohman. This file is the root instruction for every person and every
automated agent that touches this repository. The Truth Gate is the highest and final gate: only
true, honestly proved theorems pass it. **Nothing from this repository is published, released,
deposited on Zenodo, cited or claimed unless the `truth-gate` check is green on the exact commit being
cited.**

Clay status: the rational Hodge conjecture is **OPEN**. This gate does not change that. It only
ensures that what the paper says the Lean kernel proves is exactly what the Lean kernel proves.

## The vacuity trap

A paper states its claim in English. Lean can check `formal_claim ↔ paper_claim` only once
`paper_claim` is itself written in Lean. If `paper_claim` were defined to be `formal_claim`, or unfolded
to it, or aliased it, `intended_correspondence` would be `Iff.rfl`: it would prove nothing, and the gate
would pass anything. That is forbidden.

## The lock

`Hodge/Semantics.lean` holds, **for every theorem that Section 3 of the paper states as Lean-checked**
(one entry per theorem, listed in `truth-gate.lock.json`):

* `paper_claim_<id>`: an independent transcription of the quoted statement. Its doc comment carries the
  quote(s) verbatim from `paper/HODGE_DISPROOF_Technical_Monograph_2026.tex`, the paper path and its sha256,
  and the section. It is written only in Mathlib vocabulary inside the `PAPER TRANSCRIPTION` region, and never
  mentions `Hodge.Datum`, `HodgeDisproof`, `CycleClassData`, `zeroCycle`, the interface structures, or
  `formal_claim`;
* `formal_claim_<id>`: the statement of the theorem as the development proves it;
* `intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>`, proved in both directions by real
  reasoning (never `Iff.rfl`, `rfl` or `id`);
* the public theorem `<id>_locked : paper_claim_<id>`, obtained only as `(intended_correspondence_<id>).mp`
  of the development's theorem.

Conditional statements keep every hypothesis explicit on both sides. `truth-gate.lock.json` records the
paper sha256, the sha256 of every statement and proof block, the transcription region and the quotes.
Changing a locked statement, the paper's tex or the quotes needs the author's explicit approval and a new
lock (a pull request whose title says "new lock"). Never edit `Semantics.lean` or the lock to make the gate
pass: a mismatch stays red and is reported.

### What is deliberately not locked

The paper lists, under "The remaining declarations in the package", the declarations it does not state as
theorems: the three conditional lemmas `no_disproof_*` whose statements mention the interface structures
themselves; index arithmetic; and string-label and tag bookkeeping. Earlier editions of the paper also listed,
in that passage, 28 bookkeeping markers whose statement was `True` and one vacuous `... ∨ True` statement.
Those were removed: 9 of the 29 are now real proved statements with their own lock entries in Section 3
(two of them, `low_dimension_is_not_a_counterexample_host` and `cl_image_in_hodge_filtration`, are
derivations from named hypotheses that are not proved here; `miss_blocked_if_corollary`, which only restated
Lin-Zhang Corollary 1.2, was removed), and the other 20, which recorded open or unfilled states,
are stated as prose. Three further entries (`h0_components`, `exp_germs`, `sl2_lefschetz`) lock the parts of
the three named hypotheses of `low_dimension_is_not_a_counterexample_host` that Mathlib can state; the
hypotheses themselves remain unproved. CI rejects any `True` statement or `True` disjunct: `scripts/check_no_true.py` (run by
this gate and by the kernel-certificate workflow) checks every tracked Lean file, and the kernel-level audit
in `certificates/tools/gen_audit.py` checks the elaborated statement of every built theorem. No skip lists.
`scripts/check_paper.py` checks that this list is complete and that the
counts in the paper are the counts in the Lean sources. A theorem that the paper adds to Section 3 gets its
lock entry in the same pull request, or the gate fails.

## What `scripts/verify-lock.sh` rejects

* a missing lock, semantics file or this file; a `paper_claim` that mentions the development's constants or
  `formal_claim`, or whose text equals the formal statement's text;
* a correspondence proved by `rfl`/`Iff.rfl`/`id`, or not proved in both directions; a public theorem not
  obtained via `.mp`;
* a quote that is not verbatim in the paper and in `Semantics.lean`; a paper hash mismatch;
* a theorem that Section 3 lists as Lean-checked but has no lock entry (and a lock entry that Section 3
  does not state);
* a failing `scripts/check_paper.py` (a `\lean{...}` name that is not a declaration, a wrong count, a stale
  file table, a reference to `Main.lean` or `EVIDENCE_LEDGER.md`, a wrong `Fields123.field1_string` length);
* `sorry`, `admit`, `native_decide` or an `axiom` declaration in any tracked Lean file (comments and strings ignored);
* a theorem, lemma or example whose statement is `True` or has a `True` disjunct, or a `Prop`-valued definition
  equal to `True`, in any tracked Lean file (`scripts/check_no_true.py`; comments and strings ignored);
  a failed `lake build`;
* any public theorem whose `#print axioms` is not a subset of `propext`, `Classical.choice`, `Quot.sound`,
  or that has `sorryAx`.

There are no skip lists and no `|| true`.

## Approval status

See the `approval` block of `truth-gate.lock.json` and the `approval` field of every entry. All 24 locked
transcriptions were approved by the author on 2026-12-10: Benjamin Stanley Frohman signed off in his own typed
words, "i sign off.", at 2026-12-10 10:38 CT, as a direct reply quoting the pending-lock list, which included
"HODGE draft 25010711 can't publish until you sign off on its 24 locked transcriptions." This covers every
entry of this lock, including the nine entries that replace former `True` markers, the three entries for the
low-dimension hypotheses and `clay_term`
(`Hodge.InterfaceObstructions.clayDisproofTerm_interface_inhabited`: the structure `ClayDisproofTerm` is
inhabited by labelled rational data, so it is not uninhabited and its inhabitant is not a counterexample).
The earlier approval recorded for the previous lock (11 entries, under the author's standing rule) is kept,
unchanged, in the `priorApproval` block. The approval covers the transcriptions only. The kernel certifies
only that the Lean development proves the locked, independently transcribed statements; it cannot check that
a transcription says what the author meant. The rational Hodge conjecture remains open. A change to a locked
statement needs the author's explicit approval again and a new lock.

### Graded Weil interface entries

The ten entries `weil_ch0`, `weil_cl_comm`, `weil_dim_le_three`, `weil_low_dim_empty`, `weil_min_bounds`,
`weil_fourfold_model`, `weil_dim4_not_forced`, `weil_sharp_threshold`, `weil_zero_alg` and `weil_hyperplane_alg`
(theorems of `Hodge/WeilInterface.lean`; paper Section 3, "Sharp Threshold of the Graded Weil Interface") were added
after that sign-off and were approved by the author on 2026-12-10, in Benjamin Stanley Frohman's own typed
words, "approve it all! i do.", at 2026-12-10 3:41 PM CT, as a direct reply in the Zenodo Depositor chat quoting the
message that listed the 10 pending Weil-interface results in Sections 3.2-3.3 of the paper (`approval` field of each
entry and the `pendingApproval` block of the lock, which records this sign-off). Their `paper_claim`s quantify over the paper-side structure `WeilDatum`, written from the paper's
definition inside the transcription region; the correspondences read `GradedCycleData` into `WeilDatum` and back.
They are theorems about the interface only: its four fields `hodge_deg0`, `lefschetz_1_1`, `lefschetz_inv_le_one` and
`hard_lefschetz` are hypotheses, the model `fakeCycleData` is non-geometric (not a variety, not a counterexample, not an
inhabitant of `ClayDisproofTerm`), and the Hodge conjecture remains open. `scripts/verify-lock.sh` prints the approval
status of every entry and rejects any entry whose status is hand-set to `VERIFIED`.

### Bloch–Srinivas factorization field entries

The four entries `bs_fourfold`, `bs_no_data`, `bs_surviving` and `bs_nonempty` (theorems of `Hodge/BlochSrinivas.lean`;
paper Section 3, "The Bloch–Srinivas Factorization Field") are recorded as **APPROVED** under the standing rule of 2026-12-15 (no paper waits on a per-paper sign-off; the paper was verified to match the proven Lean statements; see the `standingRuleApproval` block and the `approval` field of each entry in `truth-gate.lock.json`). Their `paper_claim`s
quantify over the paper-side structures `WeilDatum` and `WeilBSData`. The field `bloch_srinivas_decomp` (paper: condition
(BS)) is assumed, not proved.

## Running the gate locally

```
lake exe cache get
bash scripts/verify-lock.sh
```

Reports are written to `truth-gate-report/`.
