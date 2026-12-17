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

## Recursive definitions on codes

Read the sections "Codes with a tag", "Codes of terms of arithmetic" and
"Codes of formulas of arithmetic" in `mm/set.mm` (grep `df-ctag`, `df-bvar`,
`df-eqn`). Finished modules to copy from and whose theorems you use:
`agent_gpair.py` (`npair*`), `agent_grec.py` (`nn0frecs*`), `agent_gacc.py`
(`ctag*`, `carg*`, `cfst*`, `csnd*`, `ccode*`), `agent_gtc.py` (`tc*`, term
constructors), `agent_gfc.py` (`fc*`, formula constructors). Their docstrings
and `text` fields describe each theorem; get exact statements with `show.py`.

Every recursive operation is `F = frecs ( < , NN0 , ( x e. _V , g e. _V |-> C ) )`.
The recipe for an equation such as "value of F at `( A +n B )`":

1. `nn0frecsval` with hypothesis 1 the definition itself (for `TSubst`, first
   evaluate `( K TSubst U )` with `ovmpo`-style steps, the value is a set by
   `nn0frecs1` and `fnex`, or state the helper with a hypothesis
   `F = ( K TSubst U )`), and hypothesis 2
   `( ( x = N /\ g = ( F |` ( 0 ..^ N ) ) ) -> C = D )`, where D is C with N
   for x and the restriction for g. Proving hypothesis 2 is a mechanical
   walk over the expression (`fveq2d`, `oveq12d`, `eqeq1d`, `breq1d`,
   `ifbieq12d`, `ineq12d`, ...). Write one Python function that generates
   these steps from an expression tree, and reuse it for every definition.
   It is best to prove one "unfolding" lemma per definition,
   `( N e. NN0 -> ( F ` N ) = D )`, and derive each constructor equation
   from it.
2. Evaluate the nested `if` with the tag theorems (`tcplntag`, `fceqtag`,
   `fcantagnlt`, ...) and numeral facts (`4ne0`, `1lt4`, `ltneii`, ...).
3. Replace `( ( F |` ( 0 ..^ N ) ) ` M )` by `( F ` M )` with `nn0frecsres`,
   using the bounds `tcplngt1`, `fcanlt1`, `fcallt`, ...

Statements should be in terms of the constructors (`( A +n B )`,
`( A.n ` A )`), with antecedents `A e. NN0` and so on, never in terms of raw
pairs.
