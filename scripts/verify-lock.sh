#!/usr/bin/env bash
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
#
# Truth Gate: checks that the Lean development inhabits every locked paper_claim (Hodge/Semantics.lean),
# that truth-gate.lock.json matches the sources and the paper, and that every theorem Section 3 of the paper
# states as Lean-checked has its own lock entry. Never edit Semantics.lean or the lock to make this pass.
# There are no skip lists and no `|| true`. Exit 0 = pass, 1 = reject.
set -uo pipefail
cd "$(dirname "$0")/.."
reject() { echo "TRUTH GATE: REJECT $1"; exit 1; }
stage() { echo "== $1"; }
LOCK=truth-gate.lock.json; SEM=Hodge/Semantics.lean
[ -f "$LOCK" ] || reject missing-lock
[ -f "$SEM" ] || reject missing-semantics
[ -f TRUTH_GATE.md ] || reject missing-TRUTH_GATE.md
mkdir -p truth-gate-report

stage "static checks (independence, no rfl correspondence, provenance, completeness, hashes)"
python3 - "$LOCK" "$SEM" <<'PY' || exit 1
import hashlib, json, re, sys
lock = json.load(open(sys.argv[1], encoding="utf-8")); sem = open(sys.argv[2], encoding="utf-8").read()
def die(m): print("TRUTH GATE: REJECT " + m); sys.exit(1)
sha = lambda s: hashlib.sha256(s.encode()).hexdigest()
def block(kind, name):
    m = re.search(r"^(%s %s\b.*?)(?=^\S|\Z)" % (kind, re.escape(name)), sem, re.S | re.M)
    if not m: die("missing-%s-%s" % (kind, name))
    return m.group(1).rstrip() + "\n"
rm = re.search(r"-- BEGIN PAPER TRANSCRIPTION\n(.*?)-- END PAPER TRANSCRIPTION", sem, re.S)
if not rm: die("missing-paper-transcription-region")
region = rm.group(1)
code = re.sub(r"/-.*?-/", "", region, flags=re.S)
code = re.sub(r"--[^\n]*", "", code)
# the transcription is written in Mathlib vocabulary only: it may not mention the development
for bad in [r"formal_claim", r"\bHodge\b", r"\bDatum\b", r"HodgeDisproof", r"isHodgeDisproof", r"zeroCycle",
            r"CycleClassData", r"isGeometricDisproof", r"labelledP4", r"Geometric", r"field1_named",
            r"ClayDisproof", r"SmoothComplexProj", r"intended_correspondence", r"\bSemantics\b", r"_locked",
            r"HodgeConjecture", r"hodgeClasses", r"algebraicClasses", r"InterfaceObstructions", r"Fields123"]:
    if re.search(bad, code): die("alias: paper transcription mentions %s" % bad)
if sha(region) != lock["transcriptionRegionSha256"]: die("hash-transcription-region")
paper = lock["paper"]
pbytes = open(paper["path"], "rb").read()
if hashlib.sha256(pbytes).hexdigest() != paper["sha256"]: die("paper-sha256-mismatch")
tex = pbytes.decode("utf-8")
flat = lambda s: re.sub(r"\s+", " ", s)
ids = set()
for e in lock["entries"]:
    i, n = e["id"], e["leanTheorem"]
    if i in ids: die("duplicate-id-" + i)
    ids.add(i)
    pc, fc = block("def", "paper_claim_" + i), block("def", "formal_claim_" + i)
    ic, tl = block("theorem", "intended_correspondence_" + i), block("theorem", i + "_locked")
    if not re.search(r"theorem intended_correspondence_%s\s*:\s*formal_claim_%s(\.\{[^}]*\})?\s*↔\s*paper_claim_%s(\.\{[^}]*\})?\s*:=" % (i, i, i), ic):
        die("correspondence-type-" + i)
    body = ic.split(":=", 1)[1]
    if re.search(r"\bIff\.rfl\b|^\s*rfl\s*$|by\s+rfl\b|by\s+exact\s+rfl\b|\bIff\.of_eq\b|⟨id, id⟩|Iff\.intro id id|Iff\.refl", body, re.M):
        die("rfl-correspondence-" + i)
    if "constructor" not in body: die("correspondence-not-two-directional-" + i)
    if not re.search(r"\(intended_correspondence_%s\)\.mp\s+\(?@?%s\b" % (i, re.escape(n)), tl):
        die("public-theorem-not-via-mp-" + i)
    if re.search(r"formal_claim", pc): die("alias-paper-claim-mentions-formal-" + i)
    if re.search(r"\bpaper_claim_%s\b" % i, fc): die("formal-claim-mentions-paper-claim-" + i)
    if flat(pc.split(":=", 1)[1]) == flat(fc.split(":=", 1)[1]): die("paper-claim-equals-formal-claim-" + i)
    if sha(pc) != e["paperClaimSha256"]: die("hash-paperClaim-" + i)
    if sha(fc) != e["formalClaimSha256"]: die("hash-formalClaim-" + i)
    if sha(ic) != e["correspondenceSha256"]: die("hash-correspondence-" + i)
    if sha(tl) != e["publicTheoremSha256"]: die("hash-publicTheorem-" + i)
    docm = re.search(r"/--((?:(?!-/).)*?)-/\s*\ndef paper_claim_%s\b" % i, sem, re.S)
    if not docm: die("missing-provenance-doc-" + i)
    doc = docm.group(1)
    if "@paper: " + paper["path"] not in doc: die("provenance-paper-" + i)
    if "@sha256: " + paper["sha256"] not in doc: die("provenance-sha-" + i)
    if not e["quotes"]: die("no-quote-" + i)
    for q in e["quotes"]:
        if '@quote: "%s"' % q not in doc: die("quote-not-in-Semantics-%s: %s" % (i, q))
        if q not in tex: die("quote-not-in-paper-%s: %s" % (i, q))
    if ("\\item[\\lean{%s}] " % n) not in tex: die("theorem-not-an-item-of-the-paper-" + i)
# completeness: every theorem named as an item of the paper's list of formal theorem statements has its own entry
m = re.search(r"\\subsection\{The formal theorem statements\}(.*?)\\subsection\{The remaining declarations in the package\}", tex, re.S)
if not m: die("paper-statement-list-not-found")
listed = re.findall(r"\\item\[\\lean\{([^}]*)\}\]", m.group(1))
locked = [e["leanTheorem"] for e in lock["entries"]]
if len(set(listed)) != len(listed): die("paper-lists-a-theorem-twice")
missing = sorted(set(listed) - set(locked))
if missing: die("paper-states-lean-checked-but-no-lock-entry: " + ", ".join(missing))
extra = sorted(set(locked) - set(listed))
if extra: die("lock-entry-not-stated-in-paper: " + ", ".join(extra))
# every statement in a lock entry names a declaration that exists in the sources
allsrc = "\n".join(open(f, encoding="utf-8").read() for f in __import__("subprocess").check_output(["git", "ls-files", "Hodge/*.lean"]).decode().split())
for n in locked:
    short = n.split(".")[-1]
    if not re.search(r"^theorem\s+(\S+\.)?%s\b" % re.escape(short), allsrc, re.M): die("locked-name-is-not-a-theorem-" + n)
print("static checks: PASS (%d entries; %d theorems stated in Section 3, all locked)" % (len(lock["entries"]), len(set(listed))))
from collections import Counter
tally = Counter(e.get("approval", {}).get("status", lock["approval"]["status"]) for e in lock["entries"])
if any(st == "VERIFIED" for st in tally): die("approval-status-VERIFIED-is-not-an-author-approval")
print("approval status: " + "; ".join("%s (%d entries)" % (st, c) for st, c in sorted(tally.items())))
PY

stage "paper checks (names, counts and file table against the Lean sources)"
python3 scripts/check_paper.py | tee truth-gate-report/paper-checks.txt
[ "${PIPESTATUS[0]}" -eq 0 ] || reject paper-checks-failed

stage "scan: sorry / admit / native_decide / axiom (every tracked .lean file; comments and strings ignored)"
python3 - <<'PY' || reject forbidden-token
import re, subprocess, sys
def strip(s):
    out = []; i = 0; d = 0
    while i < len(s):
        if s.startswith('/-', i): d += 1; i += 2; continue
        if d and s.startswith('-/', i): d -= 1; i += 2; continue
        if d: i += 1; continue
        if s.startswith('--', i):
            j = s.find('\n', i); i = len(s) if j < 0 else j; continue
        if s[i] == '"':
            j = i + 1
            while j < len(s) and s[j] != '"': j += 2 if s[j] == '\\' else 1
            out.append('""'); i = j + 1; continue
        out.append(s[i]); i += 1
    return ''.join(out)
files = subprocess.check_output(['git', 'ls-files', '*.lean']).decode().split()
bad = []
for f in files:
    for n, l in enumerate(strip(open(f, encoding='utf-8').read()).split('\n'), 1):
        if re.search(r'\b(sorry|admit|native_decide)\b', l) or re.match(r'\s*(@\[[^\]]*\]\s*)?((private|protected|noncomputable|public)\s+)*axiom\s', l):
            bad.append('%s:%d: %s' % (f, n, l.strip()))
print('scanned %d tracked .lean files' % len(files))
print('\n'.join(bad) if bad else 'ok: none found')
sys.exit(1 if bad else 0)
PY

stage "scan: no theorem, lemma or example states True or has a True disjunct; no Prop defined as True"
python3 scripts/check_no_true.py | tee truth-gate-report/no-true.txt
[ "${PIPESTATUS[0]}" -eq 0 ] || reject vacuous-statement

stage "lake build"
lake build 2>&1 | tee truth-gate-report/lake-build.log
[ "${PIPESTATUS[0]}" -eq 0 ] || reject lake-build-failed
if grep -Eq "declaration uses 'sorry'|error:" truth-gate-report/lake-build.log; then reject lake-build-reported-error-or-sorry; fi

stage "axiom audit of every public theorem"
lake env lean TruthGateAudit.lean > truth-gate-report/axioms.txt 2>&1 || { cat truth-gate-report/axioms.txt; reject axiom-audit-failed; }
python3 - truth-gate-report/axioms.txt "$LOCK" <<'PY' || reject nonstandard-axioms
import json, re, sys
text = open(sys.argv[1], encoding="utf-8").read()
lock = json.load(open(sys.argv[2], encoding="utf-8"))
ok = re.compile(r"depends on axioms: \[((propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*)?\]$|does not depend on any axioms$")
lines = []
for l in text.splitlines():
    if lines and l[:1].isspace(): lines[-1] += " " + l.strip()
    else: lines.append(l)
lines = [l for l in lines if l.strip()]
bad = [l for l in lines if not ok.search(l)]
names = {e["publicTheorem"] for e in lock["entries"]}
seen = {m.group(1) for l in lines for m in [re.match(r"'([^']+)' ", l)] if m}
print(f"axiom audit: {len(lines)} reports, {len(bad)} not a standard-axiom report")
for b in bad: print("BAD:", b)
if "sorryAx" in text: print("sorryAx present"); sys.exit(1)
if names - seen: print("missing reports for:", sorted(names - seen)); sys.exit(1)
sys.exit(1 if bad else 0)
PY
tail -3 truth-gate-report/axioms.txt
sha256sum truth-gate.lock.json "$SEM" paper/HODGE_DISPROOF_Technical_Monograph_2026.tex > truth-gate-report/sha256.txt
echo "TRUTH GATE PASS at $(git rev-parse HEAD 2>/dev/null || echo unknown) toolchain $(cat lean-toolchain)"
