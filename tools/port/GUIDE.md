# Porting Lean Mathlib theorems into set.mm

Paths are relative to the repository root. Run `sh tools/port/setup.sh` once to
fetch and build the outside verifiers into `/tmp/mmcheck` (set `MMCHECK` to use
another folder) and build `./forematics` with `nimble build -d:release`.

Goal: add theorems that Lean's Mathlib has and `mm/set.mm`
(a Metamath database, about 52 MB) lacks. You write short worksheets, the tools
expand them into full Metamath proofs and run three verifiers.

## Files (read these, they are short)

- `tools/port/SKIPPED.md`: Mathlib theorems that were left out and why (already
  in set.mm under another label, only a reversed form, blocked, or hard). Read it
  before choosing candidates, and add the ones you drop to it.

- `tools/port/port.py`: the expander. Read `Db.prove` to see what a step is.
- `tools/port/theorems20.py`, `theorems21.py`, `theorems23.py`: finished
  worksheets for groups. `agent_ring.py`, `agent_mnd.py`, `agent_ogrp.py`: earlier
  workers' modules for rings, monoids (with group multiples) and ordered groups. `theorems15.py`, `theorems17.py`: posets and total
  orders, with bound variables. Copy their style.
- `build.py`, `show.py`, `finish.sh`: the pipeline, described below.

## Worksheet format

A module defines `AUTHOR = "opus"` and `ALL = [theorem, ...]`. Each theorem is a dict:

- `label`: new set.mm label, lower case letters and digits, following set.mm naming.
- `lean`: the Mathlib theorem name with every `_` doubled (`"inv__mul__eq__one"`),
  because a single `_` is italic markup in set.mm comments.
- `module`: the Mathlib module, such as `"Mathlib.Algebra.Group.Basic"`.
- `text`: one or two plain sentences describing the theorem. Reference other
  set.mm theorems as `~ label` with spaces around. No backticks unless wrapping
  set.mm math tokens with spaces, like `` ` X ` ``.
- `hyps`: list of `(shortname, "|- ...")` essential hypotheses. They become
  `label.shortname` in set.mm.
- `concl`: the statement, `"|- ..."`, tokens separated by single spaces.
- `steps`: list of `(name, ref, "hyp names", formula)` tuples. `ref` is an existing
  set.mm label (or an earlier theorem of your own module). The third field names
  earlier steps or hypotheses that fill the essential hypotheses of `ref`, in
  order. `formula` is optional when every variable of `ref` is determined by its
  hypotheses, and required otherwise. The last step must produce `concl`.
- `dvlines` (optional): raw lines like `"$d z B $."` for bound variables. Every
  bound variable must be distinct from every other variable in the statement.

Only essential steps are written. Syntax steps are derived automatically. All
tokens in a formula must be separated by spaces, exactly as in set.mm.

## Workflow

1. Pick an anchor: the label of an existing `$p` theorem whose `${ ... $}` block
   ends with a line that is exactly two spaces and `$}`. Your theorems are
   inserted right after that block, so they may only use theorems that appear
   earlier in the file.
2. Look up lemmas available at the anchor, with their hypotheses in order:
   `ANCHOR=<anchor> python3 -I tools/port/show.py label1 label2 ...`
   Use `grep -n` on set.mm to discover labels. Statements wrap over lines.
3. Make your own work directory, for example `/tmp/mmcheck/w-<yourname>`, and
   write your module as `tools/port/agent_<yourname>.py`. The database
   in the repo changes while you work, because other workers' theorems are
   being merged. So take one snapshot at the start,
   `cp mm/set.mm /tmp/mmcheck/w-<yourname>/base.mm`,
   and put `SRC=/tmp/mmcheck/w-<yourname>/base.mm` in front of every `show.py`,
   `build.py` and `finish.sh` command below, and grep that snapshot, not the
   repo file.
4. Build: `WORK=/tmp/mmcheck/w-<yourname> python3 -I tools/port/build.py <anchor> agent_<yourname> > /dev/null`
   Errors name the failing step and show what did not match. Fix and repeat.
5. Verify: `WORK=/tmp/mmcheck/w-<yourname> STOP=<next label> MARKUP='<prefix>*' tools/port/finish.sh label1 label2 ...`
   `STOP` is the label of the first `$p` theorem after the anchor block in the
   original file. `MARKUP` is a label pattern covering your new labels. Pass
   every new label. Success looks like: "All proofs in the database were
   verified", "No errors were found", "mmverify correct proofs: N" with N equal
   to your theorem count, and both "forematics ok" lines. Any `LONG` line or
   markup warning must be fixed.

## Proofs by induction

`agent_mulg2.py` has the first inductions done with these tools; copy its
helpers `render`, `has`, `eqsteps`, `subst`, `induct` and `dvs`.

- Use `nn0indd`, whose conclusion is `( ( ph /\ A e. NN0 ) -> et )`. Take `ph`
  to be the antecedent without the exponent, and finish by rebuilding `ph` and
  applying `syl2anc`.
- The four substitution hypotheses are mechanical: `( x = v -> t(x) = t(v) )`
  built up with `oveq1d`, `oveq2d`, `oveq12d` and closed with `eqeq12d`, for
  `v` equal to `0`, `y`, `( y + 1 )` and the final exponent.
- In the step, the context is `( ( ph /\ y e. NN0 ) /\ th )`: `simpll` gives
  `ph`, `simplr` gives `y e. NN0`, `simpr` gives the induction hypothesis.
- Add `$d x y V $.` for every other variable `V` in the statement.
- Prove the most general form once and derive the rest from it.
- A step name must not equal a hypothesis short name.

## Rules

- Do not edit `mm/set.mm` or the source of the repo. Do not commit or push.
  Do not edit the existing files in `tools/port`; add only your module.
- Confirm every Mathlib name and statement against the current source, for example
  `curl -sL https://raw.githubusercontent.com/leanprover-community/mathlib4/master/Mathlib/Algebra/Group/Basic.lean`
  Names created by `@[to_additive]` or `@[to_dual]` without an explicit name are
  not acceptable unless the generated name is written in the source.
- Skip a theorem if set.mm already has it anywhere in the file, including the
  mathboxes at the end. Check by grepping for the label you want and for the
  shape of the statement. Skip one that is only an existing set.mm theorem with
  an equation reversed.
- Every new label must be unused in the whole file: `grep -c -E "(^| )label \$p" set.mm` must be 0.
- State theorems the way set.mm states similar ones in that section (same
  hypothesis style, same variable letters).
- Aim for 10 to 20 theorems. Correct and verified matters more than many.

## Report back

Give: the module path, the anchor, the `STOP` label, the `MARKUP` pattern, the
exact `finish.sh` output of your last run, a table of label, Mathlib name, Mathlib
module and one-line statement, and a list of candidates you dropped and why.
Put that last list into `tools/port/SKIPPED.md` as well, in the same table style.
