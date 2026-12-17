# Working on the computability part

Read `tools/port/GUIDE.md` first. Everything there applies (worksheet format,
snapshot, build, verify, rules, report). This file lists what is different.

Goal: the equivalence of three models of computation in `mm/set.mm`: partial
recursive functions (`PartRec`), lambda definable functions (`LamDef`) and
Turing computable functions (`TMComp`). The work lives in the part
"COMPUTABILITY THEORY" of set.mm, placed after graph theory and after the
part "FIRST-ORDER ARITHMETIC AND INCOMPLETENESS". Everything in the main body
before it is available. Mathboxes are not.

Read the whole part first, it is short:

    awk '/^  COMPUTABILITY THEORY/,/Begin .. set-guidesetc/' base.mm | less

## The definitions

- `NCPair`, `NC1st`, `NC2nd`: Cantor pairing on `NN0` and its two inverses.
- `prPair`, `prRec`, `prMin`: pairing, primitive recursion and minimization of
  partial functions. `PrimRec`, `PartRec`: smallest classes closed under them.
  These follow `Nat.Primrec` and `Nat.Partrec` of Lean's Mathlib
  (`Mathlib/Computability/Primrec.lean`, `Partrec.lean`): functions of one
  argument, several arguments by pairing.
- Lambda terms are nonnegative integers: `( LVar `` n ) = ( 3 x. n )`,
  `( a LApp b ) = ( ( 3 x. ( a NCPair b ) ) + 1 )`,
  `( LAbs `` a ) = ( ( 3 x. a ) + 2 )`. `LLift`, `LSub`: lifting and
  substitution with de Bruijn indices, defined with `frecs` (use the theorems
  `nn0frecs1`, `nn0frecs2`, `nn0frecsval`, `nn0frecsres`, `nn0frecs3`,
  `nn0frecsinds`). `LBeta`: one step beta reduction, `( t* `` LBeta )` is
  reduction in several steps. `LNum`: Church numerals. `LamFn`, `LamDef`.
  The model is Nipkow's Isabelle theory `Lambda` (`lift`, `subst`, `beta`).
- `TM`, `TMStep`, `TMFn`, `TMComp`: Turing machines, see the section comment.

In the text above one backtick is written doubled; in set.mm it is single.

## Differences from Mathlib porting

- Anchors. Besides a `$p` label, the anchor may be a `$a` label such as
  `df-nc2nd`, when that definition is in a `${ ... $}` block. Your theorems
  are inserted right after the anchor block. `ANCHOR=... tools/port/show` accepts the
  same forms. The coordinator gives you the anchor.
- Most theorems here have no Lean counterpart with the same statement. Use
  `lean=None` and say in `text` what the theorem is. Use a Mathlib name only
  when the statement really is that Mathlib theorem.
- The coordinator writes all definitions (`df-...`). If you need a definition
  that is missing, do not invent one: state the theorem with hypotheses, or
  report what you need.
- You get a list of targets. Reaching them matters more than the count. Add
  every helper lemma you need, with a clear label and description. Prove the
  targets in the order given, because later workers build on them. If a
  target is false or badly stated, fix the statement and say so in the report.
- Labels follow set.mm style: lower case, built from the constant names
  (`ncpaircl`, `lliftvar`, `tmstepval`). Every label must be unused in the
  whole file.
- Statements should be closed theorems in the form
  `( antecedents -> conclusion )` unless a hypothesis form is clearly better.
- Proofs are longer than in Mathlib porting. Write a generator script (any language) that
  produces the JSON worksheet, with helper functions for repeated step
  patterns, and prove small lemmas first. Build
  often: put finished theorems first and add one at a time.
- Bound variables need `dvlines`. The verifiers report a missing `$d`.
- Check your work with the Nim tool, from the repository root:
  `WORK=<dir> SRC=<dir>/base.mm tools/port/finish label1 label2 ...`
  It compresses the proofs, runs `./forematics` on the whole work file and
  fails on new lines over 79 characters. It ends with
  "ALL CHECKS PASSED for N theorems". There are no `STOP` and `MARKUP`
  settings any more, and metamath.exe and mmverify.py are not used. If the
  binary is missing, build it once with `nimble porttools`.
- Do not add to `SKIPPED.md`. Keep your worksheet and generator in your work
  directory or in `tmp/port/`; they are not committed. Do not edit any
  tracked file.
- Earlier batches of this part are Python generator modules in
  `tmp/port/agent_c*.py` (with proof builders worth reusing: `agent_cterm`,
  `agent_ctmseq`, `agent_clampr`, `agent_cstk`). They import the old
  `port.py` from the same folder; put `tmp/port` on `sys.path`, and dump the
  result as JSON for `tools/port/build`.

## Report back

Give: the worksheet path, the work directory, the anchor, the exact `tools/port/finish`
output of your last run, a table of label and statement for every theorem in
order, which targets were not reached and why, and any definition that looks
wrong or awkward to you.
