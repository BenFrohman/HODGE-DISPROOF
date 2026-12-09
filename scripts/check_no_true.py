#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
"""Fail if any Lean declaration states nothing.

Scans EVERY tracked .lean file (built or not; comments and string literals ignored) and rejects
  * a theorem, lemma or example whose statement is the proposition `True`,
  * a theorem, lemma or example whose statement has a `∨ True` or `True ∨` disjunct,
  * a `Prop`-valued definition whose body is `True` (a vacuous name for `True`).
There is no skip list and no allow list. The kernel-level counterpart is the VACUOUS check in
certificates/tools/gen_audit.py, which inspects the elaborated type of every theorem the build produces.
Exit 0 = none found, 1 = found (each hit is printed).
"""
import re, subprocess, sys


def strip(s):
    out, i, d = [], 0, 0
    while i < len(s):
        if s.startswith("/-", i):
            d += 1; i += 2; continue
        if d and s.startswith("-/", i):
            d -= 1; i += 2; continue
        if d:
            out.append("\n" if s[i] == "\n" else " "); i += 1; continue
        if s.startswith("--", i):
            j = s.find("\n", i); i = len(s) if j < 0 else j; continue
        if s[i] == '"':
            j = i + 1
            while j < len(s) and s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            out.append('""'); i = j + 1; continue
        out.append(s[i]); i += 1
    return "".join(out)


files = sorted(f for f in subprocess.check_output(["git", "ls-files", "*.lean"]).decode().split() if f)
hits = []
DECL = re.compile(r"^[ \t]*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|example)\b(.*?)(:=|\bwhere\b|\|)", re.M | re.S)
PROPDEF = re.compile(r"^[ \t]*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(?:def|abbrev)\s+(\S+)[^\n]*?:\s*Prop\s*:=\s*True\b", re.M)
for f in files:
    src = strip(open(f, encoding="utf-8").read())
    for m in DECL.finditer(src):
        stmt = m.group(2)
        line = src.count("\n", 0, m.start()) + 1
        name = (stmt.split() or ["?"])[0]
        if re.search(r":\s*True\s*$", stmt):
            hits.append("%s:%d: %s %s has the statement True" % (f, line, m.group(1), name))
        if re.search(r"∨\s*True\b|\bTrue\s*∨|\bOr\s+True\b|\bOr\s+\S+\s+True\b", stmt):
            hits.append("%s:%d: %s %s has a True disjunct" % (f, line, m.group(1), name))
    for m in PROPDEF.finditer(src):
        hits.append("%s:%d: def %s is a Prop defined as True" % (f, src.count("\n", 0, m.start()) + 1, m.group(1)))
print("scanned %d tracked .lean files for True statements, True disjuncts and Prop := True definitions" % len(files))
print("\n".join(hits) if hits else "ok: none found")
sys.exit(1 if hits else 0)
