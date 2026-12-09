#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
"""Regenerate truth-gate.lock.json from Hodge/Semantics.lean, the paper tex and scripts/lock-entries.json.

Changing a locked statement needs the author's explicit approval and a new lock (TRUTH_GATE.md).
Pass --keep-approval to carry the approval block of the existing lock over unchanged.
"""
import hashlib, json, re, sys

SEM_PATH = "Hodge/Semantics.lean"
PAPER = "paper/HODGE_DISPROOF_Technical_Monograph_2026.tex"
sha = lambda b: hashlib.sha256(b).hexdigest()
sem = open(SEM_PATH, encoding="utf-8").read()


def block(kind, name):
    m = re.search(r"^(%s %s\b.*?)(?=^\S|\Z)" % (kind, re.escape(name)), sem, re.S | re.M)
    if not m:
        sys.exit("missing %s %s" % (kind, name))
    return m.group(1).rstrip() + "\n"


region = re.search(r"-- BEGIN PAPER TRANSCRIPTION\n(.*?)-- END PAPER TRANSCRIPTION", sem, re.S).group(1)
entries = json.load(open("scripts/lock-entries.json", encoding="utf-8"))
approval = {
    "status": "PENDING AUTHOR APPROVAL",
    "note": "Every paper_claim transcription awaits the author's sign-off (TRUTH_GATE.md). The kernel "
            "certifies only that the Lean development inhabits the locked, independently transcribed statements.",
}
if "--keep-approval" in sys.argv:
    approval = json.load(open("truth-gate.lock.json", encoding="utf-8"))["approval"]
lock = {
    "schema": 2,
    "repo": "BenFrohman/HODGE-DISPROOF",
    "toolchain": open("lean-toolchain").read().strip(),
    "semantics": SEM_PATH,
    "approval": approval,
    "standard_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "paper": {"path": PAPER, "sha256": sha(open(PAPER, "rb").read()),
              "section": "Section 3 (What Is Lean-Checked), The formal theorem statements"},
    "transcriptionRegionSha256": sha(region.encode()),
    "entries": [],
}
for e in entries:
    i, n = e["id"], e["name"]
    lock["entries"].append({
        "id": i, "leanTheorem": n, "publicTheorem": "Hodge.Semantics.%s_locked" % i,
        "quotes": e["quotes"],
        "paperClaimSha256": sha(block("def", "paper_claim_" + i).encode()),
        "formalClaimSha256": sha(block("def", "formal_claim_" + i).encode()),
        "correspondenceSha256": sha(block("theorem", "intended_correspondence_" + i).encode()),
        "publicTheoremSha256": sha(block("theorem", i + "_locked").encode()),
    })
json.dump(lock, open("truth-gate.lock.json", "w", encoding="utf-8"), indent=2, ensure_ascii=False)
open("truth-gate.lock.json", "a").write("\n")
print("wrote truth-gate.lock.json with %d entries" % len(lock["entries"]))
