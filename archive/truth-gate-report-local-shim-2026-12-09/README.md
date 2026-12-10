# Accidentally committed local output (archived, not evidence)

These four files were written by a local run of `scripts/verify-lock.sh` on 2026-12-09 in which
`lake` was replaced by a no-op shim (CI is authoritative; no local lake build was run). They were
committed by mistake in 7c08c4b2678e3f38f806c4efeb3d339b71b69bc9 and are archived here instead of
deleted. They are NOT a Truth Gate result: `axioms.txt` and `lake-build.log` contain only shim
output. The authoritative report is the `truth-gate-report` artifact of the Truth Gate CI run.
`truth-gate-report/` is now in `.gitignore`.
