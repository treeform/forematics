# Porting Lean Mathlib theorems into set.mm

Paths are relative to the repository root. Build the verifier with
`nimble build -d:release` and the porting tools with `nimble porttools`.
Only the Nim verifier `./forematics` is used.

Goal: add theorems that Lean's Mathlib has and `mm/set.mm`
(a Metamath database, about 85 MB) lacks. You write short worksheets, the
tools expand them into full Metamath proofs and run the verifier.

## Tools and files

All lasting tools are Nim programs in `tools/port/` (`*.nim`, binaries next
to them after `nimble porttools`):

- `build`: the expander. Read `provers.nim`, proc `prove`, to see what a
  step is.
- `show`: looks up assertions available at an anchor.
- `finish`: compresses your proofs and verifies the work copy.
- `merge`, `defs`, `namecheck`, `defcheck`: coordinator's tools.
- `SKIPPED.md`: Mathlib theorems that were left out and why (already in
  set.mm under another label, only a reversed form, blocked, or hard). Read it
  before choosing candidates, and add the ones you drop to it.

Worksheets and the scripts that generate them are throwaway files. Keep
them in your work directory or in `tmp/port/` (the repository's `tmp/` is
ignored by git). Never commit them. `tmp/port/` on this machine holds the
worksheets of earlier batches as Python modules (`agent_*.py`,
`theorems*.py`); they are useful as examples of step patterns and helper
functions, and some import each other, so put `tmp/port` on `sys.path` if
you reuse one.

## Worksheet format

A worksheet is a JSON file:

    {"author": "opus", "library": "Lean's Mathlib", "theorems": [ ... ]}

`library` is optional. Each theorem is an object:

- `label`: new set.mm label, lower case letters and digits, following set.mm naming.
- `lean`: the Mathlib theorem name with every `_` doubled (`"inv__mul__eq__one"`),
  because a single `_` is italic markup in set.mm comments. Use `null` for a
  helper with no Lean counterpart.
- `module`: the Mathlib module, such as `"Mathlib.Algebra.Group.Basic"`.
- `text`: one or two plain sentences describing the theorem. Reference other
  set.mm theorems as `~ label` with spaces around. No backticks unless wrapping
  set.mm math tokens with spaces, like `` ` X ` ``.
- `hyps`: list of `[shortname, "|- ..."]` essential hypotheses. They become
  `label.shortname` in set.mm.
- `concl`: the statement, `"|- ..."`, tokens separated by single spaces.
- `steps`: list of `[name, ref, "hyp names", formula]`. `ref` is an existing
  set.mm label (or an earlier theorem of your own worksheet). The third field
  names earlier steps or hypotheses that fill the essential hypotheses of
  `ref`, in order. `formula` is optional when every variable of `ref` is
  determined by its hypotheses, and required otherwise. The last step must
  produce `concl`.
- `dvlines` (optional): raw lines like `"$d z B $."` for bound variables. Every
  bound variable must be distinct from every other variable in the statement.

Only essential steps are written. Syntax steps are derived automatically. All
tokens in a formula must be separated by spaces, exactly as in set.mm.

Write the JSON by hand for a few theorems, or generate it with a script of
your own in any language (the earlier workers wrote Python modules with a
list `ALL` of such objects and helper functions for repeated step patterns;
`json.dump({"author": ..., "theorems": ALL}, file)` turns one into a
worksheet).

## Workflow

1. Pick an anchor: the label of an existing `$p` or `$a` statement whose
   `${ ... $}` block ends with a line that is exactly two spaces and `$}`, or
   `sec:<exact section title>`. Your theorems are inserted right after it, so
   they may only use theorems that appear earlier in the file.
2. Look up lemmas available at the anchor, with their hypotheses in order:
   `ANCHOR=<anchor> tools/port/show label1 label2 ...`
   Use `grep -n -F 'label $p'` on set.mm to discover labels. Statements wrap
   over lines.
3. Make your own work directory, for example `/tmp/mmcheck/w-<yourname>`. The
   database in the repo changes while you work, because other workers'
   theorems are being merged. So take one snapshot at the start,
   `cp mm/set.mm /tmp/mmcheck/w-<yourname>/base.mm`,
   and put `SRC=/tmp/mmcheck/w-<yourname>/base.mm` in front of every `show`,
   `build` and `finish` command below, and grep that snapshot, not the
   repo file.
4. Build: `WORK=/tmp/mmcheck/w-<yourname> tools/port/build <anchor> <worksheet.json> > /dev/null`
   Errors name the failing step and show what did not match. Fix and repeat.
   Add `-v` to print every step's result. To check only your block:
   `./forematics <work>/set.mm <first new label> <first label after the block>`.
5. Verify: `WORK=/tmp/mmcheck/w-<yourname> tools/port/finish label1 label2 ...`
   Pass every new label. It compresses the proofs and runs the Nim verifier
   `./forematics` on the whole work file. Success ends with
   "ALL CHECKS PASSED for N theorems". New lines over 79 characters fail.

## Proofs by induction

`tmp/port/agent_mulg2.py` has the first inductions done with these tools;
copy its helpers `render`, `has`, `eqsteps`, `subst`, `induct` and `dvs`.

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
  Do not add files under `tools/port`: your worksheet and scripts stay in
  your work directory or `tmp/port/`.
- Confirm every Mathlib name and statement against the current source, for example
  `curl -sL https://raw.githubusercontent.com/leanprover-community/mathlib4/master/Mathlib/Algebra/Group/Basic.lean`
  Names created by `@[to_additive]` or `@[to_dual]` without an explicit name are
  not acceptable unless the generated name is written in the source.
- Skip a theorem if set.mm already has it anywhere in the file, including the
  mathboxes at the end. Check by grepping for the label you want and for the
  shape of the statement. Skip one that is only an existing set.mm theorem with
  an equation reversed.
- Every new label must be unused in the whole file: `grep -c -F ' label $p'` on set.mm must be 0.
- State theorems the way set.mm states similar ones in that section (same
  hypothesis style, same variable letters).
- Aim for 10 to 20 theorems. Correct and verified matters more than many.

## Report back

Give: the worksheet path and your work directory, the anchor, the final
`finish` output, a table of label, Mathlib name, Mathlib module and one-line
statement, and a list of candidates you dropped and why. Put that last list
into `tools/port/SKIPPED.md` as well, in the same table style (the
coordinator commits it).
