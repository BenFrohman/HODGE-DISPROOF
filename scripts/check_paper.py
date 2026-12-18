#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
"""Checks that the paper says exactly what the repository contains. No skip lists.

  python3 scripts/check_paper.py              run every check (exit 1 on any failure)
  python3 scripts/check_paper.py --print-table  print the LaTeX rows of the Hodge/*.lean table

The checks read the Lean sources and the tex file only; they do not build anything.
"""
import hashlib, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEX = ROOT / "paper" / "HODGE_DISPROOF_Technical_Monograph_2026.tex"
tex = TEX.read_text(encoding="utf-8")


def strip_lean(s):
    """Remove comments and string literals (keeps line structure)."""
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


def lean_files():
    names = subprocess.check_output(["git", "ls-files", "Hodge/*.lean"], cwd=ROOT).decode().split()
    return sorted(names)


def table_files():
    # Semantics.lean quotes the paper and carries its sha256, so it cannot be hashed inside the paper.
    return [f for f in lean_files() if f != "Hodge/Semantics.lean"]


def table_rows():
    rows = []
    for f in table_files():
        b = (ROOT / f).read_bytes()
        rows.append((f, len(b), hashlib.sha256(b).hexdigest()[:16]))
    return rows


def tex_row(f, n, h):
    return "\\texttt{%s} & %d B & \\texttt{%s...} \\\\" % (f.replace("_", "\\_"), n, h)


def built_modules():
    """Modules lake builds: lakefile roots plus their Hodge.* import closure (excluding the Lake file itself)."""
    lake = (ROOT / "lakefile.lean").read_text(encoding="utf-8")
    roots = re.findall(r"`(Hodge\.[A-Za-z0-9_]+)", re.sub(r"--[^\n]*", "", lake))
    seen, todo = set(), list(roots)
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        p = ROOT / (m.replace(".", "/") + ".lean")
        for imp in re.findall(r"^import\s+(Hodge\.[A-Za-z0-9_]+)", p.read_text(encoding="utf-8"), re.M):
            todo.append(imp)
    # Hodge.Semantics quotes this paper (the Truth Gate lock); it is the only module not counted in the paper's tallies.
    seen.discard("Hodge.Semantics")
    return sorted(seen)


def theorems(module):
    """[(fullname, statement_text)] for the theorem declarations of one module (comments stripped)."""
    src = strip_lean((ROOT / (module.replace(".", "/") + ".lean")).read_text(encoding="utf-8"))
    ns, out = [], []
    for line_or_decl in re.finditer(r"^(namespace\s+(\S+)|end\s+(\S+)|(theorem|lemma)\s+(\S+)(.*?):=)", src, re.M | re.S):
        if line_or_decl.group(2):
            ns.append(line_or_decl.group(2))
        elif line_or_decl.group(3):
            if ns and ns[-1] == line_or_decl.group(3):
                ns.pop()
        else:
            out.append((".".join(ns + [line_or_decl.group(5)]), line_or_decl.group(6).strip()))
    return out


def all_declared_names():
    names = set()
    for f in lean_files():
        src = strip_lean((ROOT / f).read_text(encoding="utf-8"))
        ns = []
        for m in re.finditer(r"^(namespace\s+(\S+)|end\s+(\S+)|(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev|structure|inductive)\s+(\S+))", src, re.M):
            if m.group(2):
                ns.append(m.group(2))
            elif m.group(3):
                if ns and ns[-1] == m.group(3):
                    ns.pop()
            else:
                names.add(".".join(ns + [m.group(4)]))
    return names


results = []


def check(name, ok):
    results.append((name, bool(ok)))
    print(("PASS  " if ok else "FAIL  ") + name)


def lean_refs(section):
    return re.findall(r"\\lean\{([^}]*)\}", section)


if "--print-table" in sys.argv:
    for r in table_rows():
        print(tex_row(*r))
    sys.exit(0)

# ---- statements the paper must make, and must not make -------------------------------------------------
check("no reference to Main.lean", "Main.lean" not in tex and "Main\\_lean" not in tex)
check("no reference to EVIDENCE_LEDGER", "EVIDENCE_LEDGER" not in tex and "EVIDENCE\\_LEDGER" not in tex)
check("licence: CC BY 4.0 for the paper and Apache-2.0 for the code",
      "licensed under the Creative Commons Attribution 4.0 International License (CC BY 4.0)" in tex
      and "Apache License, Version 2.0" in tex)
check("no markdown leakage (**, backticks, pipe tables)",
      "**" not in tex and "`" not in tex and not re.search(r"^\|", tex, re.M))
check("states that the rational Hodge conjecture remains open", "remains open" in tex)
check("states that interface names are explicit structure hypotheses",
      "explicit structure hypotheses" in tex)
check("states that the results are conditional", "the results are conditional" in tex)
check("states that no counterexample to the Hodge conjecture is claimed",
      "does not claim a counterexample to the Hodge conjecture" in tex)

# ---- Fields123.field1_string: the paper must agree with the Lean source ----------------------------------
f123 = strip_lean((ROOT / "Hodge/Fields123.lean").read_text(encoding="utf-8"))
raw123 = (ROOT / "Hodge/Fields123.lean").read_text(encoding="utf-8")
m = re.search(r'def field1_named : String := "([^"]*)"', raw123)
lit = m.group(1) if m else None
check("Fields123.field1_named literal found", lit is not None)
check("Fields123.field1_string states length = 19 in the Lean source",
      re.search(r"theorem field1_string : field1_named\.length = 19 :=", f123) is not None)
check("Lean string literal really has 19 characters", lit is not None and len(lit) == 19)
check("paper states the length 19", "has 19 characters" in tex)
check("paper never states 22 as the length", not re.search(r"\b22\b[^.\n]{0,40}characters", tex)
      or "not 22" in tex)

# ---- every \lean{...} name exists in the Lean sources ------------------------------------------------------
declared = all_declared_names()
mods = built_modules()
missing = []
for ref in sorted(set(lean_refs(tex))):
    if "." in ref and ref.split(".")[0] == "Hodge":
        if ref not in declared:
            missing.append(ref)
check("every \\lean{Hodge....} name in the paper is a declaration in the Lean sources (%s)" % (", ".join(missing) or "none missing"), not missing)

# ---- counts: bookkeeping markers and classification of the hand-written theorems ------------------------------------
all_thms = []
for mod in mods:
    all_thms += theorems(mod)
is_true = [n for n, s in all_thms if re.search(r":\s*True\s*$", s)]
locked_sec = re.search(r"\\subsection\{The formal theorem statements\}(.*?)The remaining declarations in the package", tex, re.S)
check("paper has the locked-statement subsection", locked_sec is not None)
locked = re.findall(r"\\item\[\\lean\{([^}]*)\}\]", locked_sec.group(1)) if locked_sec else []
locked_set = set(locked)
check("every locked theorem is a hand-written theorem of a built module",
      all(any(n == l for n, _ in all_thms) for l in locked_set))
rem = re.search(r"The remaining declarations in the package(.*?)\\section\{", tex, re.S)
check("paper has the remaining-declarations passage", rem is not None)
rem_text = rem.group(1) if rem else ""
rem_refs = set(lean_refs(rem_text))
check("no theorem of a built module has the statement True (%s)" % (", ".join(is_true) or "none"), not is_true)
check("no theorem of a built module has a True disjunct (%s)"
      % (", ".join(n for n, st in all_thms if re.search(r"∨\s*True\b|\bTrue\s*∨", st)) or "none"),
      not any(re.search(r"∨\s*True\b|\bTrue\s*∨", st) for n, st in all_thms))
check("paper states that no theorem has the statement True or a True disjunct",
      "No theorem of the package has the statement \\texttt{True} or a \\texttt{True} disjunct" in rem_text)
total = re.search(r"The (\d+) modules that lake builds contain (\d+) hand-written theorem declarations", tex)
check("paper counts match: %d built modules, %d theorem declarations" % (len(mods), len(all_thms)),
      total is not None and int(total.group(1)) == len(mods) and int(total.group(2)) == len(all_thms))
split = re.search(r"Of these (\d+), (\d+) are the locked theorems of Section~\\ref\{sec:lean\} and (\d+) are unlocked", tex)
check("paper split matches: %d locked, %d unlocked" % (len(locked_set), len(all_thms) - len(locked_set)),
      split is not None and int(split.group(1)) == len(all_thms) and int(split.group(2)) == len(locked_set)
      and int(split.group(3)) == len(all_thms) - len(locked_set))
true_set = set(is_true)
if "--print-markers" in sys.argv:
    print("True-statement markers (non-results) in the %d built modules: %d" % (len(mods), len(is_true)))
    for n in sorted(is_true):
        print("  " + n)
    sys.exit(0)
others = {n for n, s in all_thms} - true_set - locked_set
named = {n for n in others if n in rem_refs}
check("every non-locked, non-True theorem is named in the remaining-declarations passage (unnamed: %s)"
      % (", ".join(sorted(others - named)) or "none"), others == named)
check("modules built by lake: %d; modules in Hodge/: %d (as stated in the paper)" % (len(mods), len(table_files())),
      ("%d modules in \\texttt{Hodge/}" % len(table_files())) in tex
      and ("%d of them are built by lake" % len(mods)) in tex)

# ---- title, DOI and licence consistency ---------------------------------------------------------------------
title_m = re.search(r"\\title\{(.*?)\}\}", tex, re.S) or re.search(r"^\\frohmantitle\{(.*?)\}\s*$", tex, re.M)
check("paper has a title", title_m is not None)
title_tex = title_m.group(1) if title_m else ""
check("title states no module count (the counts are in the text)", not re.search(r"\d+\s*-?\s*Module", title_tex)
      and not re.search(r"\d+-Module", tex.split("\\begin{document}")[0]))
CONCEPT = "10.5281/zenodo.23653000"
def _doi_contexts(txt):
    """Each line naming 23653001, together with the following line (CITATION.cff puts the label in the description under the value)."""
    lines = txt.splitlines()
    return [" ".join(lines[i:i + 2]) for i, ln in enumerate(lines) if "23653001" in ln]
for fn in ["CITATION.cff", "README.md", "NOTICE", ".zenodo.json"]:
    txt = (ROOT / fn).read_text(encoding="utf-8")
    # 23653001 is the DOI of the prior version v1.0.0; it may appear only on a line that labels it as that prior version.
    check("%s: 23653001 appears only as the prior version v1.0.0, never as the current DOI" % fn,
          all(("prior version" in ctx.lower() and "v1.0.0" in ctx) for ctx in _doi_contexts(txt)))
check("paper, CITATION.cff, README and NOTICE use the concept DOI " + CONCEPT,
      all(CONCEPT in (ROOT / f).read_text(encoding="utf-8") for f in ["CITATION.cff", "README.md", "NOTICE"])
      and CONCEPT in tex and "23653001" not in tex)
VERSION_DOI = "10.5281/zenodo.25372959"
check("paper states the DOI of this version " + VERSION_DOI, VERSION_DOI in tex)
cff = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
check("CITATION.cff and .zenodo.json titles state no module count",
      "-Module" not in cff.split("authors:")[0] and "-Module" not in (ROOT / ".zenodo.json").read_text(encoding="utf-8"))
readme = (ROOT / "README.md").read_text(encoding="utf-8")
check("README states that no theorem has the statement True and names the check",
      "No theorem has the statement `True`" in readme and "scripts/check_no_true.py" in readme)
check("README lists CC BY 4.0 for the paper and Apache-2.0 for the code", "CC BY 4.0" in readme and "Apache-2.0" in readme)
check("README does not call ClayBlueprint axiomatic (it is an explicit structure, not axioms)",
      "axiomatic" not in readme.lower())

# ---- the file table ---------------------------------------------------------------------------------------------
rows = [tex_row(*r) for r in table_rows()]
check("paper file table equals the current Hodge/*.lean sizes and sha256 prefixes (%d rows)" % len(rows),
      all(r in tex for r in rows)
      and len(re.findall(r"^\\texttt\{Hodge/[A-Za-z0-9\\_]+\.lean\} &", tex, re.M)) == len(rows))

failed = [n for n, ok in results if not ok]
print("\n%d/%d checks passed" % (len(results) - len(failed), len(results)))
sys.exit(1 if failed else 0)
