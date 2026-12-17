# Working on the arithmetic and incompleteness part

Read `tools/port/GUIDE.md` first. Everything there applies (worksheet format,
snapshot, build, verify, rules, report). This file lists what is different.

Goal: Goedel's incompleteness theorems in `mm/set.mm`, following the Lean
library Foundation (`FormalizedFormalLogic/Foundation`, pinned at commit
`d97a8b59b20ce7fb69594122974beaf6f960f7c3`). Read Lean files with

    curl -sL https://raw.githubusercontent.com/FormalizedFormalLogic/Foundation/d97a8b59b20ce7fb69594122974beaf6f960f7c3/Foundation/<path>.lean

The work lives in the part "FIRST-ORDER ARITHMETIC AND INCOMPLETENESS" of
set.mm, placed after graph theory. Everything in the main body before it is
available. Mathboxes are not.

## Differences from Mathlib porting

- Anchors. Besides a `$p` label, the anchor may be a `$a` label (for example
  `df-npair`) or `sec:<exact section title>` (for example
  `sec:Abstract provability`), which inserts right after that section header.
  `ANCHOR=... show.py` accepts the same forms.
- Put `LIBRARY = "the Foundation library for Lean"` in a module whose `lean`
  names come from Foundation. The `module` field is then the Foundation module,
  such as `Foundation.FirstOrder.Incompleteness.First`.
- Most theorems here have no Lean counterpart with the same statement, because
  the set.mm encoding differs. Use `lean=None` for those and say in `text`
  what the theorem is. Use a Lean name only when the statement really is that
  Lean theorem. Comments in set.mm are ASCII only, so a Lean name with a
  non-ASCII letter cannot be cited: use `lean=None` and describe it.
- The coordinator writes all definitions (`df-...`). If you need a definition
  that is missing, do not invent one: state the theorem with hypotheses, or
  report what you need.
- Proofs are longer than in Mathlib porting. Build helper functions in your
  module for repeated step patterns, and prove small lemmas first.
- Count matters less than getting the listed targets. Add any helper lemma
  you need, with a clear name and description.
