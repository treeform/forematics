"""Checks df- axioms of given parts of a Metamath database for soundness.

Usage:
  python3 -I tools/port/defcheck.py mm/set.mm "PART TITLE" ["PART TITLE" ...]
  python3 -I tools/port/defcheck.py --binders mm/set.mm "LAST PART TITLE"

A part is the text between a `###...` header with that title and the next
such header.  The database is read only up to the end of the last audited
part.  For every `df-` axiom inside the parts the script checks the
definition soundness rules (in the spirit of the mmj2 / metamath-knife
definition checker):

  R1  shape:  `|- NEW = RHS` or `|- ( NEW <-> RHS )` whose definiendum is a
      syntax axiom applied to distinct variables (bare constant here).
  R2  novelty:  the definiendum constant is declared by `$c` and a syntax
      axiom before the definition and occurs in no `|-` statement or `$e`
      before the definition, and in no other syntax axiom.
  R3  order:  RHS does not use the definiendum, and every syntax axiom used
      in RHS whose constant was declared in an audited part has its own
      definition earlier in the file.
  R4  bound:  every setvar of RHS not in the definiendum is bound in RHS
      (binder table below); no class or wff variable outside the
      definiendum; no `$e` hypotheses.
  R5  distinct:  dummy variables are pairwise disjoint (and disjoint from
      the definiendum variables) by `$d`.  A missing pair is a failure when
      one variable occurs in the scope of a binder of the other ("nested"),
      otherwise a note ("sibling", accepted semantically, rejected by mmj2).
  R6  parse:  the statement parses as a wff, uniquely, with the syntax
      axioms available before the definition.
"""
import re
import sys
import time

SYNTAX = ("wff", "class", "setvar")
VERBOSE = False
HEADER = re.compile(r"^\$\(\n#{20,}\n  (.+?)\n#{20,}\n", re.M)

# Binder table:  syntax label -> {setvar argument: arguments it binds in}.
# A setvar argument mapped to None is a free occurrence.  A syntax axiom
# with a setvar argument that is not in this table is reported as an
# unknown binder.  Variable names are those of the syntax axiom statement.
BINDERS = {
    "cv": {"x": None},
    "wal": {"x": ("ph",)},
    "wex": {"x": ("ph",)},
    "wnf": {"x": ("ph",)},
    "wsb": {"x": ("ph",), "y": None},
    "weu": {"x": ("ph",)},
    "wmo": {"x": ("ph",)},
    "cab": {"x": ("ph",)},
    "wnfc": {"x": ("A",)},
    "wral": {"x": ("ph",)},
    "wrex": {"x": ("ph",)},
    "wreu": {"x": ("ph",)},
    "wrmo": {"x": ("ph",)},
    "crab": {"x": ("ph",)},
    "wsbc": {"x": ("ph",)},
    "csb": {"x": ("B",)},
    "ciun": {"x": ("B",)},
    "ciin": {"x": ("B",)},
    "wdisj": {"x": ("B",)},
    "copab": {"x": ("ph",), "y": ("ph",)},
    "coprab": {"x": ("ph",), "y": ("ph",), "z": ("ph",)},
    "cmpt": {"x": ("B",)},
    "cmpo": {"x": ("B", "C"), "y": ("C",)},
    "cio": {"x": ("ph",)},
    "crio": {"x": ("ph",)},
    "cixp": {"x": ("B",)},
    "csu": {"k": ("B",)},
    "cprod": {"k": ("B",)},
    "citg": {"x": ("B",)},
    "cdit": {"x": ("C",)},
    "wcdeq": {"x": None, "y": None},
    "cmpt3": {"x": ("B", "C", "D"), "y": ("C", "D"), "z": ("D",)},
    "cesum": {"k": ("B",)},
}


def findParts(text):
    """Returns the list of (title, start, end) character ranges of parts."""
    heads = [(m.group(1).strip(), m.start()) for m in HEADER.finditer(text)]
    out = []
    for k, (title, start) in enumerate(heads):
        end = heads[k + 1][1] if k + 1 < len(heads) else len(text)
        out.append((title, start, end))
    return out


class Scan:
    """One pass over the token stream collecting what the checks need."""

    def __init__(self, toks, ranges):
        self.toks = toks
        self.ranges = ranges
        self.consts = {}
        self.syntax = {}
        self.syntaxOrder = []
        self.dfs = []
        self.allDfs = []
        self.firstUse = {}
        self.syntaxUses = {}
        self.otherAxioms = []
        self.run()

    def partOf(self, i):
        """Returns the title of the audited part containing token i."""
        for title, a, b in self.ranges:
            if a <= i < b:
                return title
        return None

    def run(self):
        toks = self.toks
        n = len(toks)
        frames = [{"d": [], "e": [], "f": []}]
        vtype = {}
        tracked = set()
        firstUse = self.firstUse
        startAudit = min(a for _, a, _ in self.ranges)
        label = None
        i = 0
        while i < n:
            t = toks[i]
            if t == "$(":
                i = toks.index("$)", i) + 1
                continue
            if t == "${":
                frames.append({"d": [], "e": [], "f": []})
            elif t == "$}":
                fr = frames.pop()
                for var, old in reversed(fr["f"]):
                    if old is None:
                        vtype.pop(var, None)
                    else:
                        vtype[var] = old
            elif t in ("$c", "$v", "$d"):
                j = toks.index("$.", i)
                body = toks[i + 1:j]
                if t == "$c":
                    part = self.partOf(i)
                    for c in body:
                        self.consts.setdefault(c, (i, part))
                        if part is not None:
                            tracked.add(c)
                elif t == "$d":
                    frames[-1]["d"].append(body)
                i = j
            elif t == "$f":
                j = toks.index("$.", i)
                tc, var = toks[i + 1], toks[i + 2]
                frames[-1]["f"].append((var, vtype.get(var)))
                vtype[var] = tc
                i = j
            elif t == "$e":
                j = toks.index("$.", i)
                stmt = toks[i + 1:j]
                frames[-1]["e"].append((label, stmt))
                if i >= startAudit:
                    for c in tracked.intersection(stmt):
                        firstUse.setdefault(c, (i, label))
                i = j
            elif t in ("$a", "$p"):
                j = i + 1
                while toks[j] not in ("$.", "$="):
                    j += 1
                stmt = toks[i + 1:j]
                if toks[j] == "$=":
                    j = toks.index("$.", j)
                if t == "$a" and stmt[0] in SYNTAX:
                    types = {s: vtype[s] for s in stmt[1:] if s in vtype}
                    if label in self.syntax:
                        raise ValueError(f"duplicate syntax label {label}")
                    self.syntax[label] = (i, stmt, types)
                    self.syntaxOrder.append(label)
                    if i >= startAudit:
                        for c in tracked.intersection(stmt[1:]):
                            self.syntaxUses.setdefault(c, []).append(label)
                else:
                    if i >= startAudit:
                        for c in tracked.intersection(stmt):
                            firstUse.setdefault(c, (i, label))
                    if t == "$a":
                        part = self.partOf(i)
                        types = {s: vtype[s] for s in stmt if s in vtype}
                        if label.startswith("df-"):
                            rec = {
                                "label": label, "idx": i, "stmt": stmt,
                                "types": types, "part": part,
                                "d": [d for f in frames for d in f["d"]],
                                "e": [e for f in frames for e in f["e"]],
                            }
                            self.allDfs.append(rec)
                            if part is not None:
                                self.dfs.append(rec)
                        elif part is not None:
                            self.otherAxioms.append((label, part))
                i = j
            elif t in ("$[", "$]"):
                raise ValueError("file inclusion is not supported")
            else:
                label = t
            i += 1


class Parser:
    """Parses token lists with the syntax axioms before a given position."""

    def __init__(self, scan):
        self.scan = scan
        self.byFirst = {}
        self.byVar = {}
        for label in scan.syntaxOrder:
            idx, stmt, types = scan.syntax[label]
            first = stmt[1] if len(stmt) > 1 else None
            if first in types:
                self.byVar.setdefault(stmt[0], []).append(label)
            else:
                self.byFirst.setdefault((stmt[0], first), []).append(label)

    def parse(self, kind, toks, varTypes, limit):
        """Returns all parse trees of toks as kind (at most a few)."""
        syn = self.scan.syntax
        memo = {}

        def at(k, i):
            key = (k, i)
            if key in memo:
                return memo[key]
            memo[key] = []
            out = []
            if i < len(toks):
                t = toks[i]
                if varTypes.get(t) == k:
                    out.append((i + 1, ("$v", t, k)))
                cands = self.byFirst.get((k, t), []) + self.byVar.get(k, [])
                for label in cands:
                    idx, stmt, types = syn[label]
                    if idx >= limit:
                        continue
                    for j, kids in seq(stmt[1:], 0, i, types):
                        out.append((j, (label, kids)))
            memo[key] = out
            return out

        def seq(pattern, p, i, types):
            if p == len(pattern):
                yield i, {}
                return
            s = pattern[p]
            if s in types:
                for j, tree in at(types[s], i):
                    for k, kids in seq(pattern, p + 1, j, types):
                        merged = dict(kids)
                        merged[s] = tree
                        yield k, merged
            elif i < len(toks) and toks[i] == s:
                yield from seq(pattern, p + 1, i + 1, types)

        return [tree for j, tree in at(kind, 0) if j == len(toks)]


def labels(tree, out):
    """Collects the syntax labels used in a tree."""
    if tree[0] == "$v":
        return out
    out.add(tree[0])
    for kid in tree[1].values():
        labels(kid, out)
    return out


def occurring(tree, out):
    """Collects all variables occurring in a tree as (name, type)."""
    if tree[0] == "$v":
        out.add((tree[1], tree[2]))
        return out
    for kid in tree[1].values():
        occurring(kid, out)
    return out


def analyze(tree, syntax, info):
    """Returns the free variables of a tree; records binders and unknowns."""
    if tree[0] == "$v":
        return {(tree[1], tree[2])}
    label, kids = tree
    stmt, types = syntax[label][1], syntax[label][2]
    setArgs = [v for v in stmt[1:] if types.get(v) == "setvar"]
    spec = BINDERS.get(label)
    if setArgs and spec is None:
        info["unknown"].add(label)
    free = set()
    bindIn = {}
    for s in setArgs:
        var = kids[s][1]
        if spec is None or s not in spec:
            if spec is not None:
                info["unknown"].add(label)
            free.add((var, "setvar"))
            continue
        if spec[s] is None:
            free.add((var, "setvar"))
            continue
        for a in spec[s]:
            bindIn.setdefault(a, set()).add(var)
        scope = set()
        for a in spec[s]:
            occurring(kids[a], scope)
        info["binders"].append((var, scope))
    for a, kid in kids.items():
        if types.get(a) == "setvar":
            continue
        f = analyze(kid, syntax, info)
        bound = bindIn.get(a, set())
        free |= {v for v in f if not (v[1] == "setvar" and v[0] in bound)}
    return free


def dPairs(dlist):
    """Returns the set of disjoint pairs from active $d statements."""
    out = set()
    for d in dlist:
        for a in d:
            for b in d:
                if a != b:
                    out.add((a, b))
    return out


def check(scan, parser, rec, defPos):
    """Checks one definition; returns (failures, notes, new symbol)."""
    fails, notes = [], []
    stmt, syn = rec["stmt"], scan.syntax
    if stmt[0] != "|-":
        return ["R1: not a |- statement"], notes, None
    trees = parser.parse("wff", stmt[1:], rec["types"], rec["idx"])
    if not trees:
        return ["R6: does not parse with earlier syntax"], notes, None
    if len(trees) > 1:
        fails.append(f"R6: ambiguous, {len(trees)} parses")
    tree = trees[0]
    root, kids = tree
    if root == "wceq":
        lhs, rhs = kids["A"], kids["B"]
    elif root == "wb":
        lhs, rhs = kids["ph"], kids["ps"]
    else:
        return fails + [f"R1: root is {root}, not = or <->"], notes, None
    if lhs[0] == "$v":
        return fails + ["R1: definiendum is a variable"], notes, None
    dLabel, dKids = lhs
    dVars = [k[1] for k in dKids.values() if k[0] == "$v"]
    if len(dVars) != len(dKids) or len(set(dVars)) != len(dVars):
        fails.append("R1: definiendum arguments are not distinct variables")
    dIdx, dStmt, dTypes = syn[dLabel]
    if scan.partOf(dIdx) is None:
        fails.append(f"R2: definiendum syntax {dLabel} is not introduced "
                     "in an audited part")
    consts = [s for s in dStmt[1:] if s not in dTypes]
    new = consts[0] if len(consts) == 1 else " ".join(consts)
    if dKids:
        notes.append(f"definiendum has arguments: {' '.join(dStmt[1:])}")
    # R2: declaration order and no earlier use.
    for c in consts:
        decl = scan.consts.get(c)
        if decl is None or decl[0] > dIdx:
            fails.append(f"R2: {c} not declared by $c before {dLabel}")
    if defPos.get(dLabel, rec["idx"]) < rec["idx"]:
        fails.append(f"R2: {dLabel} already defined earlier")
    owned = [c for c in consts
             if scan.consts.get(c, (0, None))[1] is not None and
             scan.syntaxUses.get(c, []) == [dLabel]]
    if not owned:
        notes.append("R2: no constant unique to the definiendum, "
                     "earlier use not checked by tokens")
    for c in consts:
        others = [s for s in scan.syntaxUses.get(c, []) if s != dLabel]
        if c in owned or scan.consts.get(c, (0, None))[1] is None:
            continue
        if others and len(consts) == 1:
            fails.append(f"R2: {c} also in syntax {', '.join(others)}")
    for c in owned:
        use = scan.firstUse.get(c)
        if use and use[0] < rec["idx"]:
            fails.append(f"R2: {c} used before definition in {use[1]}")
    # R3: no self reference, no forward reference.
    used = labels(rhs, set())
    if dLabel in used:
        fails.append(f"R3: RHS uses the definiendum {new}")
    for lab in sorted(used):
        sIdx, sStmt, sTypes = syn[lab]
        sConsts = [s for s in sStmt[1:] if s not in sTypes]
        audited = any(scan.consts.get(c, (0, None))[1] is not None
                      for c in sConsts)
        if not audited or lab == dLabel:
            continue
        pos = defPos.get(lab)
        if pos is None:
            fails.append(f"R3: {lab} ({' '.join(sStmt[1:])}) "
                         "has no definition")
        elif pos > rec["idx"]:
            fails.append(f"R3: {lab} defined later")
    # R4: free variables.
    info = {"unknown": set(), "binders": []}
    free = analyze(rhs, syn, info)
    if info["unknown"]:
        fails.append("R4: unknown binder, cannot decide: " +
                     ", ".join(sorted(info["unknown"])))
    lhsVars = set((k[1], k[2]) for k in dKids.values() if k[0] == "$v")
    bad = sorted(v for v in free - lhsVars)
    setFree = [v[0] for v in bad if v[1] == "setvar"]
    other = [v[0] for v in bad if v[1] != "setvar"]
    if setFree:
        fails.append("R4: free setvar " + " ".join(setFree))
    if other:
        fails.append("R4: class/wff variable " + " ".join(other))
    if rec["e"]:
        fails.append("R4: has $e hypotheses")
    # R5: disjointness of dummies.
    allVars = occurring(rhs, set())
    dummies = sorted(v[0] for v in allVars - lhsVars if v[1] == "setvar")
    pairs = dPairs(rec["d"])
    nested = set()
    for var, scope in info["binders"]:
        for v in scope:
            if v[1] == "setvar" and v[0] != var:
                nested.add(frozenset((var, v[0])))
    missN, missS = [], []
    for a_ in range(len(dummies)):
        for b_ in range(a_ + 1, len(dummies)):
            a, b = dummies[a_], dummies[b_]
            if (a, b) in pairs:
                continue
            if frozenset((a, b)) in nested:
                missN.append(f"{a},{b}")
            else:
                missS.append(f"{a},{b}")
    for a in dummies:
        for v in sorted(lhsVars):
            if (a, v[0]) not in pairs:
                missN.append(f"{a},{v[0]}")
    if VERBOSE:
        notes.append("dummies " + " ".join(dummies) + "; nested pairs " +
                     " ".join(sorted(",".join(sorted(p)) for p in nested)))
    if missN:
        fails.append("R5: missing $d (nested) " + " ".join(missN))
    if missS:
        notes.append("R5: missing $d (sibling scopes only) " +
                     " ".join(missS))
    return fails, notes, new


def lineOf(text, label, start):
    """Returns the 1-based line of a statement label after start."""
    m = re.compile(r"^[ \t]*" + re.escape(label) + r" \$a", re.M)
    m = m.search(text, start)
    return text.count("\n", 0, m.start()) + 1 if m else 0


def main():
    args = sys.argv[1:]
    global VERBOSE
    listBinders = "--binders" in args
    VERBOSE = "-v" in args
    args = [a for a in args if a not in ("--binders", "-v")]
    if len(args) < 2:
        print(__doc__)
        sys.exit(2)
    t0 = time.time()
    path, titles = args[0], args[1:]
    with open(path) as f:
        text = f.read()
    parts = {t: (a, b) for t, a, b in findParts(text)}
    for t in titles:
        if t not in parts:
            sys.exit(f"no part titled {t!r}")
    spans = sorted((parts[t][0], parts[t][1], t) for t in titles)
    end = spans[-1][1]
    toks, ranges, pos = [], [], 0
    for a, b, t in spans:
        toks.extend(text[pos:a].split())
        start = len(toks)
        toks.extend(text[a:b].split())
        ranges.append((t, start, len(toks)))
        pos = b
    scan = Scan(toks, ranges)
    parser = Parser(scan)
    if listBinders:
        for lab in scan.syntaxOrder:
            idx, stmt, types = scan.syntax[lab]
            if any(types.get(v) == "setvar" for v in stmt[1:]):
                mark = "known" if lab in BINDERS else "UNKNOWN"
                print(mark, lab, " ".join(stmt))
        return
    # Map each syntax label to the position of its first definition.
    defPos = {}
    wanted = set()
    for lab in scan.syntaxOrder:
        idx, stmt, types = scan.syntax[lab]
        if any(scan.consts.get(c, (0, None))[1] is not None
               for c in stmt[1:] if c not in types):
            wanted.add(lab)
    for lab, spec in BINDERS.items():
        if lab in scan.syntax:
            idx, stmt, types = scan.syntax[lab]
            names = set(v for v in stmt[1:] if v in types)
            want = set(spec) | set(a for b in spec.values() if b for a in b)
            if not want <= names:
                print(f"warning: binder table entry {lab} does not match "
                      f"`{' '.join(stmt)}`, treated as unknown")
                BINDERS[lab] = None
    for lab in [k for k, v in BINDERS.items() if v is None]:
        del BINDERS[lab]
    for rec in scan.allDfs:
        stmt = rec["stmt"]
        trees = parser.parse("wff", stmt[1:], rec["types"], rec["idx"])
        if not trees or trees[0][0] not in ("wceq", "wb"):
            continue
        k = trees[0][1]
        lhs = k.get("A") or k.get("ph")
        if lhs[0] != "$v":
            defPos.setdefault(lhs[0], rec["idx"])
    textEnd = text[:end]
    counts = {"PASS": 0, "FAIL": 0}
    current = None
    for rec in scan.dfs:
        if rec["part"] != current:
            current = rec["part"]
            print(f"== {current}")
        fails, notes, new = check(scan, parser, rec, defPos)
        status = "FAIL" if fails else "PASS"
        counts[status] += 1
        line = lineOf(textEnd, rec["label"], parts[rec["part"]][0])
        print(f"{status:4} {rec['label']:22} {str(new):14} line {line}")
        for msg in fails:
            print("       fail:", msg)
        for msg in notes:
            print("       note:", msg)
    print("== Other checks")
    for lab in sorted(wanted):
        idx, stmt, types = scan.syntax[lab]
        if lab not in defPos and stmt[0] == "class":
            print(f"note: syntax {lab} `{' '.join(stmt[1:])}` "
                  "has no df- in the audited parts")
    for lab, part in scan.otherAxioms:
        print(f"note: non-df $a |- axiom {lab} in {part}")
    total = counts["PASS"] + counts["FAIL"]
    print(f"== Summary: {total} definitions, {counts['PASS']} PASS, "
          f"{counts['FAIL']} FAIL ({time.time() - t0:.1f} s)")


if __name__ == "__main__":
    main()
