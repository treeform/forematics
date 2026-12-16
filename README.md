# Forematics is a Metamath verifier written in Nim

![Github Actions](https://github.com/treeform/forematics/workflows/Github%20Actions/badge.svg)

## Usage

```sh
nimble build -d:release
./forematics mm/set.mm
```

### Generate the proof explorer

```sh
./forematics explore mm/set.mm explorer
```

Open `explorer/index.html` in a browser. The generator reads a single Metamath database, verifies its proofs and writes an offline HTML edition. Reuse the output directory to refresh the edition. The contents, statement pages and proof links work directly from disk. Label and description search uses local JavaScript.

The contents group numbered sections by part and chapter. Each section has its own page, and its subsections appear as numbered headings on that page. For example, `explorer/section114.html` opens “1.2.4 Logical negation” in chapter 1.2, “Propositional calculus.” Each proof row links to its premises and the statement it applies. Hover over a row to compare it with the preceding row. Green marks added terms, and rose marks removed terms in the row above. Focusing a proof link with the keyboard also shows the comparison. For logical theorems in `set.mm`, the table shows the deduction steps. The verifier also checks the underlying syntax steps.

For a design preview of the first 1,000 proved theorems and their preceding axioms, use `./forematics explore mm/set.mm preview --theorems 1000`. Open `preview/index.html` to browse it.

Run the explorer regression tests after building with `python3 tests/test_explorer.py`.

## Metamath

[Metamath](http://us.metamath.org/) is project that attempts to describe mathematics from ground up starting from very simple axioms, following very simple rules, building more and more complex theorems on top, while having everything machine checked using a very simple verifier. It has one of the largest collection of over 30,000 theorems and their proofs. [Forematics](https://github.com/treeform/forematics) is a [Metamath](http://us.metamath.org/) verifier written in Nim.

Metamath is a pure math language that looks like this:

```
⊢ ((𝐴 ∈ ℝ ∧ 𝐴 ≠ 0) → ∃𝑥 ∈ ℝ (𝐴 · 𝑥) = 1)
```
*Example of an Axiom: [Existence of reciprocal of nonzero real number](http://us.metamath.org/mpeuni/ax-rrecex.html).*

## Forematics

Forematics is build like any simple interpreter with with a tokenizer, parser and an eval loop. It has ability to define constants, variables, axioms and theorems (kind of like functions). It then uses a simple interpreter to verify that all theorems based on starting axioms are valid.

All "evaluation" is done by the substitution rule. There is no other built in concepts. Using the substitution rule it derives all concepts like what numbers are. Including how parentheses `()`, if-then, `+`, `-`, and all other math operators. It only [proves](http://us.metamath.org/mpegif/1p1e2.html) `1 + 1 = 2` after defining 11086 other theorems and it [proves Pythagorean theorem](http://us.metamath.org/mpegif/pythag.html) `z² = x² + y²` after defining complex numbers after doing 24464 other theorems.

Forematics can't be used compute, derive, or solve equations, it's not a [computer algebra system](https://en.wikipedia.org/wiki/Computer_algebra_system). At most, it's a small part of one that only deals with proofs, and very simple and constrained proofs at that.

Forematics is fast, because Nim is fast, and can verify and prove 30,000 proofs in 21 seconds.

## mmverify.py

Big thanks to the https://github.com/david-a-wheeler/mmverify.py project which was used a base and insperation.

## Bundled Metamath database

The bundled `mm/set.mm` started from the [December 14, 2026 upstream revision](https://github.com/metamath/set.mm/blob/e731dd2f4a0ef7c8832721de78656c9a12c0b9d2/set.mm). Since then AI models have added new theorems to it, so it is no longer identical to upstream.

The first goal of this effort is to port proofs from Lean's [Mathlib](https://github.com/leanprover-community/mathlib4) to `set.mm`. The work starts with small lattice theorems that Mathlib has and `set.mm` lacks.

Every added theorem is marked as AI generated in its comment. The comment names the model that wrote it and the Mathlib theorem it was ported from. Each added proof is checked with Forematics, [metamath.exe](https://github.com/metamath/metamath-exe) and [mmverify.py](https://github.com/david-a-wheeler/mmverify.py).

| Theorem | Mathlib theorem | Written by |
| --- | --- | --- |
| `dlatcand` | `eq_of_inf_eq_sup_eq` | Gemini Carbon |
| `dlatcan` | `eq_of_inf_eq_sup_eq` | Gemini Carbon |
| `latjeqm` | `sup_eq_iff_inf_eq` | Claude Fable 5.2 |
| `latjlemeq` | `sup_le_inf` | Claude Fable 5.2 |
| `latmeqj` | `inf_eq_sup` | Claude Fable 5.2 |
| `dlatmjdir` | `inf_sup_right` | Claude Fable 5.2 |
| `dlatjmdir` | `sup_inf_right` | Claude Fable 5.2 |
| `dlatlecand` | `le_of_inf_le_sup_le` | Claude Fable 5.2 |
