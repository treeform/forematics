"""Rewrites the proofs of the listed theorems in Metamath's compressed format.

    python3 -I tools/port/compress.py set.mm label [label ...]

The metamath program does the same with `save proof /compressed`, but it
takes hours on proofs of several hundred thousand steps. The output here is
the standard compressed format, with repeated subproofs shared, and is
checked afterwards by every verifier like any other proof.
"""
import re
import sys
import textwrap

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from port import Db


def encode(k):
    """Encodes a positive integer in the compressed proof alphabet."""
    k -= 1
    out = chr(ord("A") + k % 20)
    k //= 20
    while k > 0:
        k -= 1
        out = chr(ord("U") + k % 5) + out
        k //= 5
    return out


def compress(db, label, steps):
    """Returns the label list and letter string for one proof."""
    mandatory = [h[1] for h in db.asserts[label][0]]
    # Build the proof tree with shared nodes.
    ids = {}
    nodes = []
    stack = []
    for s in steps:
        arity = len(db.asserts[s][0]) if s in db.asserts else 0
        kids = tuple(stack[len(stack) - arity:]) if arity else ()
        if arity:
            del stack[len(stack) - arity:]
        key = (s, kids)
        if key not in ids:
            ids[key] = len(nodes)
            nodes.append(key)
        stack.append(ids[key])
    assert len(stack) == 1, (label, len(stack))
    root = stack[0]
    # Count how often each node is used in the emitted proof.
    uses = [0] * len(nodes)
    uses[root] = 1
    seen = set()
    order = [root]
    while order:
        n = order.pop()
        if n in seen:
            continue
        seen.add(n)
        for k in nodes[n][1]:
            uses[k] += 1
            order.append(k)
    labels = []
    index = {m: i + 1 for i, m in enumerate(mandatory)}
    for n in sorted(seen):
        s = nodes[n][0]
        if s not in index:
            labels.append(s)
            index[s] = len(mandatory) + len(labels)
    base = len(mandatory) + len(labels)
    saved = {}
    out = []
    todo = [(root, False)]
    while todo:
        n, done = todo.pop()
        if n in saved:
            out.append(encode(saved[n]))
            continue
        s, kids = nodes[n]
        if not done and kids:
            todo.append((n, True))
            for k in reversed(kids):
                todo.append((k, False))
            continue
        out.append(encode(index[s]))
        if kids and uses[n] > 1:
            out.append("Z")
            saved[n] = base + len(saved) + 1
    return labels, "".join(out)


def main():
    path, wanted = sys.argv[1], sys.argv[2:]
    text = open(path, encoding="utf-8").read()
    last = max(text.index(" " + w + " $p ") for w in wanted)
    end = text.index("$.", text.index("$=", last)) + 2
    db = Db(text[:end])
    for w in wanted:
        a = text.index(" " + w + " $p ")
        b = text.index("$=", a) + 2
        c = text.index("$.", b)
        steps = text[b:c].split()
        if steps and steps[0] == "(":
            continue
        labels, letters = compress(db, w, steps)
        head = textwrap.wrap(
            "( " + " ".join(labels) + " )", 73, break_long_words=False,
            break_on_hyphens=False
        )
        room = 73 - len(head[-1]) - 1
        first, rest = letters[:max(room, 0)], letters[max(room, 0):]
        if first:
            head[-1] += " " + first
        body = head + [rest[i:i + 73] for i in range(0, len(rest), 73)]
        if len(body[-1]) + 3 <= 73:
            body[-1] += " $."
        else:
            body.append("$.")
        new = "\n" + "\n".join("      " + x for x in body)
        text = text[:b] + new + text[c + 2:]
        print(w, len(steps), "steps ->", len(letters), "letters",
              file=sys.stderr)
    open(path, "w", encoding="utf-8").write(text)


main()
