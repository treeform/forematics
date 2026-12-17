# Forematics is a Metamath verifier written in Nim

![Github Actions](https://github.com/treeform/forematics/workflows/Github%20Actions/badge.svg)

[Explore the Tree of Mathematics](https://forematics.treeform.org/) or [browse the proof catalogue](https://forematics.treeform.org/#main).

## Usage

```sh
nimble build -d:release
./forematics mm/set.mm
```

### Proof foundations

The default [set.mm](mm/set.mm) contains completed proofs using the seven ZFC axioms, first-order logic, syntax and definitions. A historical label such as `ax-sep` can now name a proved theorem (`$p`). The [source notes](mm/SOURCES.md) explain the conversion and checks.

| File | Contents |
| --- | --- |
| [unfinished.mm](mm/unfinished.mm) | Open goals from the 100-theorem guide and unfinished sketches, all in comments. Completed special cases remain in the core. |
| [groth.mm](mm/groth.mm) | The Tarski–Grothendieck axiom and its consequences. |
| [extra.mm](mm/extra.mm) | Other assumptions and their dependent proofs, including the historical Hilbert space postulates. |
| [quarantine.mm.disabled](mm/quarantine.mm.disabled) | Archival material with a known conflict or a suspect definition. Excluded from all builds. |

The optional files depend on the core. To verify an extension, build a separate copy from the project root.

```sh
python3 tools/with_extensions.py groth
./forematics tmp/set-with-groth.mm
```

Use `extra` for the other assumptions or `extra groth` for both. The script prints the output path and keeps each contributor’s proofs in their original section. Normal verification and `nimble tree` use only the core.

### Generate the proof explorer and tree

```sh
nimble tree
```

This builds the generator and verifies the current `mm/set.mm`. It writes the tree, its data and all linked proof pages together in `tmp/explorer/`, which Git ignores. Run the same command after adding theorems to refresh the edition.

Open `tmp/explorer/index.html` for the tree. Scroll down or choose **Proof Explorer** for the contents and statement search. Everything works directly from disk. To choose another database or output directory, use `./forematics explore DATABASE.mm OUTPUT_DIR` after building with `nimble build -d:release`.

Jump to the [ZFC axioms](https://forematics.treeform.org/#zfc) or [100 mathematical theorems](https://forematics.treeform.org/#theorems) above Contents. The guide follows [Freek Wiedijk’s list](https://www.cs.ru.nl/~freek/100/) and links to proofs from the [Metamath 100](https://us.metamath.org/mm_100.html) and Forematics. Each edition counts proved, partially proved and missing entries by looking up theorem labels. Partial entries link to the specific results available. The guide appears once all seven ZFC axioms are present.

The contents group numbered sections by part and chapter. Each section has its own page, and its subsections appear as numbered headings on that page. For example, `tmp/explorer/section114.html` opens “1.2.4 Logical negation” in chapter 1.2, “Propositional calculus.” Each proof row links to its premises and the statement it applies. Hover over a row to compare it with the preceding row. Green marks added terms, and rose marks removed terms in the row above. Focusing a proof link with the keyboard also shows the comparison. For logical theorems in `set.mm`, the table shows the deduction steps. The verifier also checks the underlying syntax steps.

For a design preview of the first 1,000 proved theorems and their preceding axioms, use `./forematics explore mm/set.mm tmp/preview --theorems 1000`. Open `tmp/preview/index.html` to browse it.

Run the explorer regression tests after building with `python3 tests/test_explorer.py`.

### The Tree of Mathematics

Choose **Watch it grow** to see the tree emerge from its axioms. Hover over a red seed to read the axiom and click to open its page. Gold stars mark landmark proofs. Pinch or hold Ctrl while scrolling to zoom, drag to pan, or click a leaf cluster to unfold a section into individual statements. The standalone `tmp/explorer/tree.html` also zooms with the wheel alone. Press `/` to find a label such as `ax-mp` or `pythag`, and `Home` to return to the whole tree.

Check **AI submitted** under **Watch it grow** to highlight theorems whose comments carry the fork’s “AI generated” marker. Larger blossoms indicate sections with more submissions. Select a blossom to see the individual proofs in red. The filter also narrows tree search. The Proof Explorer below still covers the entire database.

The branches group subjects from the contents. Hovering over a section traces up to six other sections its proofs draw on most often. Each proof counts a reference once, even if it applies the same statement several times. Within a section, frequently cited statements sit near the center. Each proof shows one local connection when available. Hover over a proof to highlight its visible sources. These links come from the steps shown in the Proof Explorer.

The drawing uses Canvas and the explorer’s local fonts. The overview loads an index of labels, sections and axiom formulas. Individual formulas and references load by section as you explore, directly from disk.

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

The bundled `mm/set.mm` started from the [December 14, 2026 upstream revision](https://github.com/metamath/set.mm/blob/e731dd2f4a0ef7c8832721de78656c9a12c0b9d2/set.mm). It includes additional proofs from Metamath contributors. See [proof sources and credits](mm/SOURCES.md) for the original authors, revisions and adaptations.

Forematics also develops new proofs, including ports from Lean’s [Mathlib](https://github.com/leanprover-community/mathlib4). The `AI generated:` marker identifies submissions written for this fork. Imported proofs retain the credits and AI disclosures supplied by their authors.
