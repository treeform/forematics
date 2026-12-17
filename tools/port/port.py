"""Builds full Metamath proofs from short worksheets by parsing and matching."""
import re
import sys

SYNTAX = ("wff", "class", "setvar")


def anchorEnd(lines, anchor):
    """Returns the index of the last line of the anchor's block or header.

    The anchor is the label of a `$p` or `$a` statement, or `sec:Title` for
    the header comment of a section with that exact title.
    """
    if anchor.startswith("sec:"):
        title = "  " + anchor[4:]
        k = next(i for i, l in enumerate(lines) if l == title)
        while lines[k] != "$)":
            k += 1
        return k
    k = next(
        i for i, l in enumerate(lines)
        if l.strip().startswith((anchor + " $p", anchor + " $a"))
    )
    while lines[k] != "  $}":
        k += 1
    return k


class Db:
    def __init__(self, text):
        text = re.sub(r"\$\(.*?\$\)", " ", text, flags=re.S)
        toks = text.split()
        self.consts = set()
        self.vars = set()
        self.asserts = {}
        self.byFirst = {}
        self.byVar = {}
        frames = [[]]
        i = 0
        label = None
        n = len(toks)
        while i < n:
            t = toks[i]
            if t == "${":
                frames.append([])
            elif t == "$}":
                frames.pop()
            elif t in ("$c", "$v", "$d"):
                j = toks.index("$.", i)
                if t == "$c":
                    self.consts.update(toks[i + 1:j])
                elif t == "$v":
                    self.vars.update(toks[i + 1:j])
                i = j
            elif t in ("$f", "$e"):
                j = toks.index("$.", i)
                frames[-1].append((t[1], label, toks[i + 1:j]))
                i = j
            elif t in ("$a", "$p"):
                j = i + 1
                while toks[j] not in ("$.", "$="):
                    j += 1
                stmt = toks[i + 1:j]
                if toks[j] == "$=":
                    j = toks.index("$.", j)
                active = [h for f in frames for h in f]
                used = set(s for s in stmt if s in self.vars)
                for kind, _, body in active:
                    if kind == "e":
                        used.update(s for s in body if s in self.vars)
                hyps = [
                    h for h in active
                    if h[0] == "e" or h[2][1] in used
                ]
                self.asserts[label] = (hyps, stmt)
                if t == "$a" and stmt[0] in SYNTAX and \
                        all(h[0] == "f" for h in hyps):
                    types = {h[2][1]: h[2][0] for h in hyps}
                    first = stmt[1]
                    if first in types:
                        key = (stmt[0], types[first])
                        self.byVar.setdefault(key, []).append(label)
                    else:
                        key = (stmt[0], first)
                        self.byFirst.setdefault(key, []).append(label)
                i = j
            else:
                label = t
            i += 1
        self.globals = {
            h[2][1]: (h[1], h[2][0]) for h in frames[0] if h[0] == "f"
        }
        self.varOf = {}
        for hyps, _ in self.asserts.values():
            for h in hyps:
                if h[0] == "f":
                    self.varOf[h[1]] = h[2][1]
        for var, (flabel, _) in self.globals.items():
            self.varOf[flabel] = var

    def parse(self, kind, toks, varmap):
        """Parses tokens as one expression of the given typecode."""
        memo = {}

        def at(kind, i):
            key = (kind, i)
            if key in memo:
                return memo[key]
            memo[key] = []
            out = []
            if i < len(toks):
                t = toks[i]
                if t in varmap and varmap[t][1] == kind:
                    out.append((i + 1, (varmap[t][0], {})))
                cands = list(self.byFirst.get((kind, t), []))
                for (k, vk), labels in self.byVar.items():
                    if k == kind:
                        cands.extend(labels)
                for label in cands:
                    hyps, stmt = self.asserts[label]
                    types = {h[2][1]: h[2][0] for h in hyps}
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

        for j, tree in at(kind, 0):
            if j == len(toks):
                return tree
        raise ValueError("Cannot parse " + kind + ": " + " ".join(toks))

    def render(self, tree):
        """Turns a syntax tree back into tokens."""
        label, kids = tree
        if label not in self.asserts:
            return [self.varOf[label]]
        hyps, stmt = self.asserts[label]
        out = []
        for s in stmt[1:]:
            if s in kids:
                out.extend(self.render(kids[s]))
            else:
                out.append(s)
        return out

    def rpn(self, tree):
        """Returns the syntax proof of a tree."""
        label, kids = tree
        if label not in self.asserts:
            return [label]
        out = []
        for h in self.asserts[label][0]:
            out.extend(self.rpn(kids[h[2][1]]))
        out.append(label)
        return out

    def match(self, pattern, tree, bind):
        """Matches a pattern tree against a concrete tree."""
        label, kids = pattern
        if label not in self.asserts:
            var = self.varOf[label]
            if var in bind:
                return bind[var] == tree
            bind[var] = tree
            return True
        if label != tree[0]:
            return False
        for var, kid in kids.items():
            if not self.match(kid, tree[1][var], bind):
                return False
        return True

    def instantiate(self, pattern, bind):
        """Substitutes bindings into a pattern tree."""
        label, kids = pattern
        if label not in self.asserts:
            return bind[self.varOf[label]]
        return (label, {
            v: self.instantiate(k, bind) for v, k in kids.items()
        })

    def show(self, label):
        """Prints an assertion with its essential hypotheses."""
        hyps, stmt = self.asserts[label]
        for h in hyps:
            if h[0] == "e":
                print("   ", h[1], " ".join(h[2]))
        print(label, ":", " ".join(stmt))

    def prove(self, theorem):
        """Expands a worksheet into a full proof label list."""
        gmap = self.globals
        done = {}
        for label, stmt in theorem["hyps"]:
            toks = stmt.split()
            done[label] = (self.parse("wff", toks[1:], gmap), [label])
        last = None
        for step in theorem["steps"]:
            name, ref, refs = step[0], step[1], step[2].split()
            formula = step[3] if len(step) > 3 else None
            hyps, stmt = self.asserts[ref]
            amap = {
                h[2][1]: (h[1], h[2][0]) for h in hyps if h[0] == "f"
            }
            ehyps = [h for h in hyps if h[0] == "e"]
            if len(ehyps) != len(refs):
                raise ValueError(f"{name}: {ref} needs {len(ehyps)} hyps")
            bind = {}
            for h, r in zip(ehyps, refs):
                pattern = self.parse("wff", h[2][1:], amap)
                if not self.match(pattern, done[r][0], bind):
                    raise ValueError(
                        f"{name}: {ref} hyp {h[1]} `{' '.join(h[2])}` "
                        f"does not match {r} "
                        f"`{' '.join(self.render(done[r][0]))}`"
                    )
            pattern = self.parse("wff", stmt[1:], amap)
            if formula:
                want = self.parse("wff", formula.split()[1:], gmap)
                if not self.match(pattern, want, bind):
                    raise ValueError(
                        f"{name}: {ref} `{' '.join(stmt)}` "
                        f"does not match `{formula}`"
                    )
            missing = [v for v in amap if v not in bind]
            if missing:
                raise ValueError(f"{name}: {ref} unbound {missing}")
            tree = self.instantiate(pattern, bind)
            if formula and tree != want:
                raise ValueError(
                    f"{name}: got `{' '.join(self.render(tree))}`"
                )
            proof = []
            it = iter(refs)
            for h in hyps:
                if h[0] == "f":
                    proof.extend(self.rpn(bind[h[2][1]]))
                else:
                    proof.extend(done[next(it)][1])
            proof.append(ref)
            done[name] = (tree, proof)
            last = name
            if "-v" in sys.argv:
                print("  ", name, ref, "|-", " ".join(self.render(tree)))
        tree, proof = done[last]
        got = "|- " + " ".join(self.render(tree))
        want = " ".join(theorem["concl"].split())
        if got != want:
            raise ValueError(f"qed mismatch: {got}")
        return proof
