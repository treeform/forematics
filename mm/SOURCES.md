# Proof sources and credits

Forematics started with the [14 December 2026 edition of set.mm](https://github.com/metamath/set.mm/blob/e731dd2f4a0ef7c8832721de78656c9a12c0b9d2/set.mm).
The first table records contributions imported before the foundation split.
See the [first batch after the split](#additional-proofs-after-the-foundation-split), [second batch](#further-proofs-from-public-metamath-databases), [third batch](#public-proofs-of-order-arithmetic-algebra-and-logic), [fourth batch](#public-proofs-of-graph-theory-analysis-and-number-theory), [fifth batch](#public-proofs-of-bounds-irrationality-and-geometry), [sixth batch](#public-proofs-of-limits-algebra-and-well-ordering), [seventh batch](#public-proofs-of-derivatives-graph-walks-and-equinumerosity), [eighth batch](#public-proofs-of-sign-changes-finite-support-and-convergence), [ninth batch](#public-proofs-of-collection-countability-and-recursion), [tenth batch](#public-proofs-of-convergence-group-actions-and-geometry), [eleventh batch](#public-proofs-of-completeness-polynomial-matrices-and-derivatives), [twelfth batch](#public-proofs-of-partitions-relations-and-polynomial-decomposition), [thirteenth batch](#public-proofs-of-finite-sums-closure-and-incomparability), [fourteenth batch](#public-proofs-of-disjoint-unions-countability-and-closed-walks) and [fifteenth batch](#public-proofs-of-enumeration-splitting-fields-and-arithmetic) for subsequent imports.
Each revision links to the source used for the port. The counts cover 7,421
new `$p` entries, including supporting lemmas. They exclude existing proofs
moved to the main library so that other contributors can use them.

The database retains the contributors’ original notes on individual proofs.
The Metamath project releases [proposed contributions under CC0](https://github.com/metamath/set.mm/blob/develop/CONTRIBUTING.md#L56-L58).
Xander Mackay’s [proof collection also uses CC0](https://github.com/amackay/mm-llm-proofs/blob/ab2379ad6c402ed698e09aeb1dd7f16d93d790fd/LICENSE).

| Contribution | Credited contributors | Proofs | Source and revision |
| --- | --- | ---: | --- |
| Minkowski’s convex body theorem (`minkowski`) and Blichfeldt’s lemma | Xander Mackay and Claude | 107 | [mm-llm-proofs](https://github.com/amackay/mm-llm-proofs) · [ab2379a](https://github.com/amackay/mm-llm-proofs/blob/ab2379ad6c402ed698e09aeb1dd7f16d93d790fd/mm100-040-minkowski/minkowski.mm) |
| Descartes’ rule of signs (`descartesg`) | Umit Teoman Dogan | 117 | [PR 5358](https://github.com/metamath/set.mm/pull/5358) · [443f241](https://github.com/metamath/set.mm/blob/443f241d7150641f25c37e255406ae4438022be7/set.mm) |
| Trigonometric proof of Morley’s trisector theorem (`morleyTrig`) | Jorge Agra (JAG) | 19 | [PR 5649](https://github.com/metamath/set.mm/pull/5649) · [ccf58d2](https://github.com/metamath/set.mm/blob/ccf58d2d2a8de29249d03002adf78cb18edbefc5/set.mm) |
| Heron’s formula for geometric area (`heronaread`) | Jon Pennant, with AI assistance | 86 | [PR 5572](https://github.com/metamath/set.mm/pull/5572) · [714f08f](https://github.com/metamath/set.mm/blob/714f08f0909b7304b4d859255632f23de1b69b55/set.mm) |
| Pascal’s bracket identity for six points on a conic (`pascalbr`) | Jiamin Zhao and Mingli Yuan | 85 | [PR 5535](https://github.com/metamath/set.mm/pull/5535) · [3f05d24](https://github.com/metamath/set.mm/blob/3f05d244305e87f93e87341e52b96d51a757f5d7/set.mm) |
| Abel–Ruffini for the generic monic quintic (`abelruffini5`) | Beckett Kaplinski, with OpenAI Codex | 252 | [PR 5643](https://github.com/metamath/set.mm/pull/5643) · [13338d2](https://github.com/metamath/set.mm/blob/13338d2f637ae69b6b72011e2243def9d03d8626/set.mm) |
| Liouville–Goldbach theorems (`liougb`, `liougb4`, `liougbprm`) | Zhi Wang and Thierry Arnoux | 340 | [PR 5560](https://github.com/metamath/set.mm/pull/5560) · [895a3be](https://github.com/metamath/set.mm/blob/895a3bef42664ba330f90660fbc53e1897db884f/set.mm) |
| Bases and independence in logic (`pc3vind`) | Matthew House | 11 | [PR 5618](https://github.com/metamath/set.mm/pull/5618) · [19577d7](https://github.com/metamath/set.mm/blob/19577d7c9382da382874d50be063c7c1fe9dc061/set.mm) |
| Trees and spanning trees (`istree`, `issptr`) | Mingli Yuan, with OpenAI Codex | 15 | [PR 5651](https://github.com/metamath/set.mm/pull/5651) · [742b6f1](https://github.com/metamath/set.mm/blob/742b6f1ac8fb59922af5d5e9bcc81a127184e9a3/set.mm) |
| Longest simple paths in finite graphs (`wspthmaxw`) | Mingli Yuan, with OpenAI Codex | 18 | [PR 5658](https://github.com/metamath/set.mm/pull/5658) · [d4ff897](https://github.com/metamath/set.mm/blob/d4ff8978cca22e60282efdc8c95512c17d2f076f/set.mm) |
| Grounded and founded sets (`groundfoundeq`) | Adrian Ducourtial | 1 | [PR 5652](https://github.com/metamath/set.mm/pull/5652) · [11afd59](https://github.com/metamath/set.mm/blob/11afd5994782ba71e6e0d08051d34beac1055345/set.mm) |
| Fatou’s lemma and monotone and dominated convergence for arbitrary measures (`itg2mfatou`, `itg2mmct`, `itgrmdct`, `itgcmdct`) | Owen Orger, with OpenAI Codex | 223 | [PR 5605](https://github.com/metamath/set.mm/pull/5605) · [fca378a](https://github.com/metamath/set.mm/blob/fca378a14d8e4c9a6801464f589c1e7c4f850564/set.mm) |
| Eisenstein integer division (`ezdivalgo`) and lemmas for descent in the exponent-three case of Fermat’s last theorem | Alexander van der Vekens and Beckett Kaplinski, with OpenAI Codex | 16 | [PR 5657](https://github.com/metamath/set.mm/pull/5657) · [fd3e126](https://github.com/metamath/set.mm/blob/fd3e126607d1ac64695c7649c2edf81721bdb0c2/set.mm) |
| Surreal sign expansions and birthdays (`df1s2`, `neg1sgn`, `bday1b`) | Scott Fenton | 14 | [PR 5655](https://github.com/metamath/set.mm/pull/5655) · [9261a06](https://github.com/metamath/set.mm/blob/9261a06fbec82de6270c0f1ce5eaf5fba47a8943/set.mm) |
| Binary relations with proper class arguments (`brprcbi`) | Peter Mazsa | 11 | [PR 5644](https://github.com/metamath/set.mm/pull/5644) · [dcb0133](https://github.com/metamath/set.mm/blob/dcb013324d2f8f4342feca4f3e2d70f0d60404fd/set.mm) |
| Sethood of relations, images and cosets (`uqcos`, `cnvepimag`) | Peter Mazsa | 20 | [PR 5536](https://github.com/metamath/set.mm/pull/5536) · [f1090ca](https://github.com/metamath/set.mm/blob/f1090ca02a0b4ec3f38e01fc889e9957c551e925/set.mm) |
| Substitution without `ax-7` (`sbvlem`, `sbvno7`) | Wolf Lammen, revising Benoit Jubin’s proof | 2 | [PR 5579](https://github.com/metamath/set.mm/pull/5579) · [e739731](https://github.com/metamath/set.mm/blob/e7397317a99617b9166ea5afb09a53dfcd46dd69/set.mm) |
| A subclass inference and binomial expansion under `mod` (`ssdifuni`, `binommodi`, `binommod`) | POPeeeDev, with ChatGPT | 3 | [PR 5565](https://github.com/metamath/set.mm/pull/5565) · [b964d13](https://github.com/metamath/set.mm/blob/b964d138c316ca78fdf7fbf0214d6ade4097539e/set.mm) |
| Decimal numeral construction (`decbld1` through `decbld9`) | metakunt | 9 | [PR 3955](https://github.com/metamath/set.mm/pull/3955) · [23ee0db](https://github.com/metamath/set.mm/blob/23ee0db0e1ec1b68654e93b590575a79fcc1419d/set.mm) |
| Multiplication of 3 by 4 (`3t4e12`) | Isaac Song | 1 | [PR 5415](https://github.com/metamath/set.mm/pull/5415) · [991b0c2](https://github.com/metamath/set.mm/blob/991b0c2ccb1e37e519b53d26488f011fdfcb5f7d/set.mm) |
| Complex analysis, Cauchy–Goursat on rectangles (`rectgoursat`), Dirichlet L-functions (`dirlhol`) and conditional results on their zeros | Zhi Wang | 3,378 | [riemann-hypothesis at c996fc9](https://github.com/zwang123/set.mm/blob/c996fc99f35d9783e5d6c1c8a68bb6413854bb20/set.mm) · [CC0](https://github.com/zwang123/set.mm/blob/c996fc99f35d9783e5d6c1c8a68bb6413854bb20/LICENSE) |
| Nonempty sets and functions with nonempty values (`uinhab`, `dmfvub`, `funudmfub`) | Alexander van der Vekens, adapting earlier contributions credited in the proofs | 137 | [PR 2576](https://github.com/metamath/set.mm/pull/2576) · [13fd809](https://github.com/metamath/set.mm/blob/13fd809b99f11a854d339dcbfddf60d7a45208ba/set.mm) |
| Transitive predecessors and nested Cartesian products (`trpredpo`, `elxpxp`) | Scott Fenton, with revisions by Mario Carneiro | 25 | [PR 4286](https://github.com/metamath/set.mm/pull/4286) · [6675822](https://github.com/metamath/set.mm/blob/6675822dfd502d65e13e6e65c4beed067f6a8bd6/set.mm) |
| Generalized Russell paradox (`rru`) without `ax-13` | Steven Nguyen, based on Stefan O’Rear’s `pwnss` | 1 | [PR 2931](https://github.com/metamath/set.mm/pull/2931) · [af9d600](https://github.com/metamath/set.mm/blob/af9d600fc768bf6210d8a6f8144c129c7b65b5c8/set.mm) |
| Cube of a sum of three complex numbers (`abc3i`, `abc3`) | Igor Ieskov | 2 | [PR 3694](https://github.com/metamath/set.mm/pull/3694) · [1463e80](https://github.com/metamath/set.mm/blob/1463e8050b46376ce03fbb21217d5dd7e8a63526/set.mm) |
| Cancellation using equal unions and intersections (`unineqg`) | Peter Mazsa | 1 | [PR 3620](https://github.com/metamath/set.mm/pull/3620) · [5158802](https://github.com/metamath/set.mm/blob/5158802c2dc4eee54b2af1aa87b6eacc91bf095b/set.mm) |
| Strong induction on upper sets of integers (`uzindstr`, `uzindstr2`) | BTernaryTau | 2 | [set.mm at e2a07a2](https://github.com/BTernaryTau/set.mm/blob/e2a07a269050ad33c30bcee6b8f932dcabcac07e/set.mm) · [CC0](https://github.com/BTernaryTau/set.mm/blob/e2a07a269050ad33c30bcee6b8f932dcabcac07e/LICENSE) |
| Cube roots of unity and equilateral triangles (`morjexp`, `moreqgd`, `moreqgi`) | Jorge Agra, with Claude and Codex | 6 | [morley.mm at 7bb5a1d](https://github.com/jorge-agra/morley-metamath/blob/7bb5a1d2c8679e95099df7bf72b84f88e96f929c/morley.mm) · [CC0](https://github.com/jorge-agra/morley-metamath/blob/7bb5a1d2c8679e95099df7bf72b84f88e96f929c/README.md#license-and-sources) |
| Propositional inferences for tactics (`hsplit`, `impnegd`) | GinoGiotto | 8 | [file1.mm](https://github.com/GinoGiotto/mm-tactics/blob/631843b2be93d3ed2beee603d775c14cf198a045/file1.mm) · [file2.mm at 631843b](https://github.com/GinoGiotto/mm-tactics/blob/631843b2be93d3ed2beee603d775c14cf198a045/file2.mm) · [CC0](https://github.com/GinoGiotto/mm-tactics/blob/631843b2be93d3ed2beee603d775c14cf198a045/LICENSE) |
| Logic, set theory, transfinite recursion (`tfrfun`), arithmetic, algebra, topology and graph theory | Jim Kingdon, Norman Megill, Mario Carneiro, Benoit Jubin, Alexander van der Vekens and other iset.mm contributors credited individually | 1,013 | [iset.mm at 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) · [CC0](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/LICENSE) |
| First-order logic and set theory, including a witness for unequal functions (`bnj1524`) | Jonathan Ben-Naim | 211 | [metamath/set.mm · 7d51d40](https://github.com/metamath/set.mm/blob/7d51d402fc0c77443559df6bd4e66ce17a4d06de/set.mm) · [CC0](https://github.com/metamath/set.mm/blob/7d51d402fc0c77443559df6bd4e66ce17a4d06de/set.mm#L1-L45) |
| Cantor set (`cntrset`), initial topology (`intopcoaconb`), filters and relations | Frédéric Liné, with revisions credited in the proofs | 253 | [metamath/set.mm · 0436004](https://github.com/metamath/set.mm/blob/0436004a1baa2a35a443e50fb71bc5120c6d9c22/set.mm) · [CC0](https://github.com/metamath/set.mm/blob/0436004a1baa2a35a443e50fb71bc5120c6d9c22/set.mm#L1-L45) |
| Relations, cosets, partitions and negative transitivity (`cnvxrn2`, `ecdisj`, `negtr4`) | Peter Mazsa, Norman Megill, Jeff Madsen and Mario Carneiro | 315 | [mazsa/set.mm · ef2cb59](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/set.mm) · [CC0](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/LICENSE) |
| New Foundations proofs using existing set.mm statements (`nf-ensn`, `nf-fvopab4`) | Scott Fenton, Norman Megill and other contributors credited in nf.mm | 96 | [metamath/set.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) · [CC0](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/LICENSE) |
| Classical propositional inferences from Mendelson (`bspr6` through `bspr32`, selected) | Boris Shminke | 6 | [inpefess/free-for-metamath · 510e4e9](https://github.com/inpefess/free-for-metamath/blob/510e4e995680a88630e37b542773f730e07e87ab/classical/propositional-theorems.mm) · [CC0](https://github.com/inpefess/free-for-metamath/blob/510e4e995680a88630e37b542773f730e07e87ab/LICENCE) |
| Eckmann–Hilton argument (`eckmannhilton`) and a characterization of Boolean groups (`mendpadmbi`) | Gino Giotto | 27 | [GinoGiotto/set.mm · 1526be2](https://github.com/GinoGiotto/set.mm/blob/1526be29479d59dc153d8cc60c32ebf74691b162/set.mm) · [CC0](https://github.com/GinoGiotto/set.mm/blob/1526be29479d59dc153d8cc60c32ebf74691b162/LICENSE) |
| Conditional properties of inaccessible ordinals and the cumulative hierarchy (`inabethcld`, `r1inarepd`) | Rohan Ridenour | 26 | [CatsAreFluffy/set.mm · c0decb1](https://github.com/CatsAreFluffy/set.mm/blob/c0decb19aba6e324270f6a6892fa4468edac2337/set.mm) · [CC0](https://github.com/CatsAreFluffy/set.mm/blob/c0decb19aba6e324270f6a6892fa4468edac2337/LICENSE) |
| Extending a graph walk by one edge (`wlkp1e`) | BTernaryTau | 5 | [BTernaryTau/set.mm · bf7eb9b](https://github.com/BTernaryTau/set.mm/blob/bf7eb9b2543e1617bd0298ada420a9a46dc68a9b/set.mm) · [CC0](https://github.com/BTernaryTau/set.mm/blob/bf7eb9b2543e1617bd0298ada420a9a46dc68a9b/LICENSE) |
| Lemmas on the integers in the rational number construction (`zqalglem1`–`zqalglem3`) | Scott Fenton | 3 | [SiddharthSivasubramaniyam/set.mm · 16f2d21](https://github.com/SiddharthSivasubramaniyam/set.mm/blob/16f2d21db211659d2829bfe5dd2780840a256924/set.mm) · [CC0](https://github.com/SiddharthSivasubramaniyam/set.mm/blob/16f2d21db211659d2829bfe5dd2780840a256924/LICENSE) |
| Surreal birthdays (`suibdayon`, `nobdbndexlem1`) | Scott Fenton | 2 | [jorge-agra/set.mm · 6f062e1](https://github.com/jorge-agra/set.mm/blob/6f062e144ef020163e3f1f5bfcb89e706ba832c7/set.mm) · [CC0](https://github.com/jorge-agra/set.mm/blob/6f062e144ef020163e3f1f5bfcb89e706ba832c7/LICENSE) |
| Sethood of real intervals (`icc0pnfex`, `icc01ex`) | Umit Teoman Dogan | 2 | [teoumit/set.mm · 4ad5cd4](https://github.com/teoumit/set.mm/blob/4ad5cd4939aaa1a9cfe7ec8004354c18c38b0b9f/set.mm) · [CC0](https://github.com/teoumit/set.mm/blob/4ad5cd4939aaa1a9cfe7ec8004354c18c38b0b9f/LICENSE) |
| Auxiliary results from the geometry branch, including well-ordering of nonnegative integers (`nn0wo`) | Jerry James and Norman Megill | 377 | [jamesjer/set.mm · cd33684](https://github.com/jamesjer/set.mm/blob/cd336844dc416ed16a3ea91cba272bfeaa9df7fb/set.mm) · [CC0](https://github.com/jamesjer/set.mm/blob/cd336844dc416ed16a3ea91cba272bfeaa9df7fb/set.mm#L21-L23) |
| Logic, sets and finite words from the Tarski branch (`s5fv0`, `wrd5rel1`) | Jerry James | 175 | [jamesjer/set.mm · d73dddd](https://github.com/jamesjer/set.mm/blob/d73dddd3af70a8e382329e6953cef22803440d36/set.mm) · [CC0](https://github.com/jamesjer/set.mm/blob/d73dddd3af70a8e382329e6953cef22803440d36/set.mm#L22-L24) |

## Adaptations

* Mackay’s development follows Glauco Siliprandi’s measure theory in the same mathbox, with its own chapter. The bundled database supplies the original file’s `set.mm` include.
* The Descartes proof uses the current `relopab` in place of the former `relopabv`. The Liouville development calls its numerator lemma `qnumnz` because this fork already has a different `qnumne0`.
* The measure theory proofs come from the original submission in PR 5605, before its branch changed. They use the existing `minleord` for the source’s `minlebi`. The new nonnegative, real and complex integrals (`itg2m`, `itgRm`, `itgCm`) leave the existing Bochner integral unchanged.
* Some source labels already name different statements here. The ports use `volshftd` for `volshft`, `gcdmulabs` for `gcdmultiplez`, `ssdifuni` for `ssdifun`, `uqcos` for `uniqs`, `cnvepimag` for `cnvepima` and `rnresuniqs` for `rnresequniqs`.
* The surreal number proofs use Zhi Wang’s `coxp`, `cosn` and `cosni`, moved to the main library. The port of PR 5657 expands Stefan O’Rear’s `2sbcrex` and Steven Nguyen’s `rsubrotld` and `lsubrotld` in place.
* `sbvno7` keeps Wolf Lammen’s proof of `sbv` alongside the original. Its dependencies omit `ax-7`.
* Wang’s `grhdint` depends on an integral estimate (`grhdint.int`). It does not establish the generalized Riemann hypothesis unconditionally. The four definitions introduce `PDChr`, `HurZ`, `DirL` and `ZetaL`.
* Wang’s proofs reuse `itgico`, `mbfabs` and `qnumnz`. Fifteen conflicting labels take a final `w`. The port expands Scott Fenton and Mario Carneiro’s `rpmulgcdOLD` in `crtconglift` and moves Glauco Siliprandi’s `eluzd`, `climrec`, `climsuselem1` and `climsuse` to the main library.
* Two of Wang’s proofs, `fprodabsf` and `domnpweq0`, give alternative derivations of `fprodabs2` and `domnexpeq0b` with different variable orderings. Later proofs use these variants.
* The two set theory developments introduce `_U`, `FunU` and `TrPred`. The port of PR 2576 expands Norman Megill’s `syl6rbbr`, Benoit Jubin’s `bj-19.23bit` and Peter Mazsa’s `eqeltr`. The induction proofs use Glauco Siliprandi’s `uzwo4`, moved to the main library.
* The older submissions use current dependency labels. In particular, `abc3` uses the existing `cu3addd` in place of `abc3d`. Agra’s `morlemj`, `morlemeqd` and `morlemeqi` become `morjexp`, `moreqgd` and `moreqgi`. The main Morley result was already present.
* The [Intuitionistic Logic Explorer](https://us.metamath.org/ileuni/mmil.html) proofs form a separate mathbox. Each replays against matching statements in this classical database. No intuitionistic axioms or definitions were imported. The original assertions, hypotheses and required distinct-variable conditions are preserved. The prefix `iset-` disambiguates 65 labels. Quoted references to iset.mm point back to the source.
* Nineteen new symbols each have a syntax declaration and a definition. The ports add no new logical axioms.
* The historical selection keeps Liné’s `domrngref` and `domfldref` once. These statements also appeared in Mazsa’s branch. Six of Mazsa’s other labels take the prefix `pm-`. His section credits the contributors whose proofs were expanded in place.
* The `nf-` proofs use the existing set.mm interpretations. The `bspr` proofs express conjunction and disjunction using implication and negation. Neither selection imports the source language or its axioms.
* The inaccessible-ordinal results assume the relevant ordinal is inaccessible. They do not assert that one exists. Three additional historical results (`pwtsm`, `subtsm`, `subtareqbe`) were omitted because they depend on the [Tarski–Grothendieck axiom](https://us.metamath.org/mpeuni/ax-groth.html).
* James’s two branches share one mathbox. The port updates proof references, reorders arguments for renamed results and expands repeated helper proofs, including Wolf Lammen’s `bisym`. Only statements expressible in the existing language were imported.

## Foundation check for the 1,498 proofs added after 6af3bbf

This batch added only proved statements (`$p`). All existing statements, proofs and definitions were preserved. No constants or `$a` declarations were added.

A separate verification run replayed the 1,498 proofs and their prerequisites in a reduced database. It replaced 28 redundant axiom references with proofs of the same statements, such as `axsep` for `ax-sep` and `ax1cn` for `ax-1cn`. All 9,451 proofs in that extract verified using the existing syntax, definitions and first-order logic, with only the [seven ZFC axioms](https://us.metamath.org/mpeuni/mmset.html#zfcaxioms) for set theory (`ax-ext`, `ax-rep`, `ax-pow`, `ax-un`, `ax-reg`, `ax-inf`, `ax-ac`). This earlier check covered the new batch. The split described below applied to the full library at the time.

## Assumptions in the combined database

[set.mm](set.mm) now includes all 22 proofs from `groth.mm` and all 1,230 from `extra.mm`. The merge reduced the 31 proposed additional assumptions to 12. None of the 64,616 proofs in [the previous main database](https://github.com/treeform/forematics/blob/76b61f453ca5096275c419405d9275365c26337f/mm/set.mm) acquired a dependency on the following assumptions.

| Additional assumptions | What uses them |
| --- | --- |
| `ax-groth` | Tarski–Grothendieck universes, inaccessible cardinals and Rohan Ridenour’s equivalent formulations |
| `ax-hilspace`, `ax-hilprod` | The historical complex Hilbert space theory with fixed operations and inner product |
| `ax-prv1`, `ax-prv2`, `ax-prv3` | Benoît Jubin’s provability logic for the primitive predicate `Prv` |
| `ax-exfinfld` | Existence of finite fields in metakunt’s proof of `aks5` |
| `ax-hgt749`, `ax-ros335`, `ax-ros336` | The analytic estimates in Thierry Arnoux’s large-number case of the ternary Goldbach theorem |
| `ax-bgbltosilva`, `ax-hgprmladder` | The computational bounds in Alexander van der Vekens’s treatment of the remaining Goldbach cases |

OpenAI Codex adapted the following proofs and definitions for the merge. The original statements retain their contributor credits.

* **Hilbert space.** The two structure assumptions instantiate Norman Megill’s conditional theorems `axhfvadd-zf` through `axhcompl-zf`. All 17 historical postulates are now `$p` statements. In the other direction, see `hilhl` and `hhip`. The smaller list expresses the same structure requirements. The carrier proof `ax-hilex` remains independent of them.
* **Extended reals.** The six components of Mario Carneiro’s original `RR*s` are preserved in `RR*s0`. The new `df-xrs` supplies `RRfld` and `*e` in the previously absent scalar slots. Eight supporting lemmas recover the original components and properties. Thierry Arnoux’s `ax-xrssca` and `ax-xrsvsca` now follow by proof, as do `xrge0slmod`, `sitmcl` and `sitmf`.
* **Goldbach.** The duplicate `ax-tgoldbachgt` follows from Arnoux’s `tgoldbachgt`. Moving shared prerequisites out of van der Vekens’s mathbox lets both developments use them without a cross-mathbox dependency. The full `tgoldbach` proof uses all five assumptions listed for Goldbach above.
* **Roots of 2.** `nrt2irr` follows directly from Steven Nguyen’s `rtprmirr`. Prof. Loof Lirpa’s original argument is preserved as `nrt2irrALT`. Its only use of Fermat’s Last Theorem is now a local hypothesis (`ax-flt $e`) for the equal-summand case. The database neither assumes nor proves the full theorem.

The merge added 1,281 proofs in total. Alongside the 1,252 restored proofs are 20 derivations of former assumptions, eight extended-real lemmas and the alternate root proof. Forematics, Metamath and mmverify.py verified all 65,897 proofs. Metamath also checked markup and mathbox independence.

The [foundation tests](../tests/test_foundations.py) check the assumption list and trace selected dependencies. Verification checks deductions from these premises. It does not establish consistency or minimality.

## Separation by proof foundations

The original split started from [Forematics 3add726](https://github.com/treeform/forematics/blob/3add726a254dc9f1f3883745568c24032de877fe/mm/set.mm). All 62,458 original proofs are accounted for across the files produced by that split. Individual contribution comments, hypotheses and distinct-variable conditions are preserved. Where a scope was shared across files, the separate copy uses `alt.` prefixes for local hypothesis labels.

* [set.mm](set.mm) retained 60,053 original proofs plus 72 derived statements at the split. Its set-theory axioms are `ax-ext`, `ax-rep`, `ax-pow`, `ax-un`, `ax-reg`, `ax-inf` and `ax-ac`. It retains the first-order logic rules and axioms `ax-mp`, `ax-gen` and `ax-1` through `ax-13`, as well as syntax and definitions.
* [groth.mm](https://github.com/treeform/forematics/blob/76b61f453ca5096275c419405d9275365c26337f/mm/groth.mm) contained `ax-groth` and the 22 proofs that use it directly or indirectly. These included five results from Rohan Ridenour’s mathbox. Conditional results about inaccessible cardinals and universes stayed in the core when they could be proved there.
* [extra.mm](https://github.com/treeform/forematics/blob/76b61f453ca5096275c419405d9275365c26337f/mm/extra.mm) contained 30 other assumptions and 1,230 proofs that use them. They included 17 postulates for the old Hilbert space symbols, two extended-real structure assumptions, three provability rules, a finite-field existence assumption and seven number-theory assumptions. These are results relative to the stated assumptions. The split makes no claim that a different proof in ZFC is impossible.
* [quarantine.mm.disabled](quarantine.mm.disabled) preserves the old `ax-riotaBAD` and 1,153 dependent proofs for repair. The original authors warn that this axiom conflicts with `df-riota`. The archive also holds the unused syntax and definition of `mGMdl`. In `df-gmdl` the variable `c` in the second conjunct is outside its quantifier. No theorem uses this definition.
* [unfinished.mm](unfinished.mm) is a comments-only collection of drafts and open goals. Its 100-theorem notes distinguish five goals with verified special cases from 17 without linked proofs. A draft can share a label with a later completed proof.

### Replacing redundant axioms

The 72 historical labels now have explicit Metamath proofs. For 68 labels, existing statements supply the conclusion with compatible hypotheses and distinct-variable requirements. The choice and regularity sections were reordered to put the derivations first. For example, `ax-ac` now leads to `axac2`, `ax-ac2`, `axdc`, `ax-dc`, `axcc` and `ax-cc`. The proof of `ax-hilex` uses Norman Megill’s argument in `axhilex-zf` with only `df-hba` and `hlex`. OpenAI Codex supplied the proof steps for Benoît Jubin’s singleton, binary union and adjunction statements (`ax-bj-sn`, `ax-bj-bun`, `ax-bj-adj`) using his existing equivalences and the corresponding set-existence theorems.

Historical comments about which axioms a construction needs describe the upstream presentation. The machine-readable usage restrictions were narrowed or removed where the expanded dependencies would violate them. Forematics and Metamath verified the core and the two optional extensions individually and together. The independent mmverify.py verifier also checked the core. Proof verification checks deductions from the declared premises. It does not establish consistency of the premises.

## Additional proofs after the foundation split

The first batch after [d7cb775](https://github.com/treeform/forematics/commit/d7cb775) adds 648 proved statements to the core. Of these, 647 are ports of public proofs and one is a new proof of an axiom used in the source. That batch brought the core to 60,773 proofs. It uses the same axioms, definitions, syntax and variables as before this batch.

The links point to the exact CC0 snapshots used. Counts include supporting lemmas. The individual proofs retain the contributors’ names and revision credits. The two Metamath databases sometimes share results. For example, the graph edge identity appears here once as `edgaval`.

| Source | Proofs | Selected results and contributors |
| --- | ---: | --- |
| [iset.mm 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) | 355 | Transfinite recursion (`tfri1d`, `tfri2d`), finite products (`fprodcom2fi`), groups, rings, modules, graph walks and the Königsberg graph. Jim Kingdon, Mario Carneiro, Alexander van der Vekens, Stefan O’Rear, Benoît Jubin, Norman Megill, Scott Fenton, Thierry Arnoux, Steven Nguyen and Frédéric Liné. |
| [iset.mm dfdb8ad](https://github.com/metamath/set.mm/blob/dfdb8ad1a5f47f0325ea0c08c5d8f20ca2c927ff/iset.mm) | 7 | Supports, equinumerosity and algebraic structures. Stefan O’Rear, Norman Megill, Jim Kingdon and Mario Carneiro. |
| [iset.mm 184808b](https://github.com/metamath/set.mm/blob/184808b68276601ef830d2ab4ceed426185c5845/iset.mm) | 7 | Restricted generalization, integer induction and divisibility. Jim Kingdon, Mario Carneiro, Norman Megill, Alexander van der Vekens and Stanislas Polu. |
| [iset.mm cd587dc](https://github.com/metamath/set.mm/blob/cd587dcaf9211a787d4c3d4f78b5c7b2ee3488e6/iset.mm) | 16 | Substitution, subsets and Cartesian products. Jim Kingdon, Norman Megill, Mario Carneiro and Alexander van der Vekens. |
| [iset.mm d3fcfe1](https://github.com/metamath/set.mm/blob/d3fcfe1a02d32e0de123bb442eb374460cfca36c/iset.mm) | 27 | Quantifier rules and transfinite recursion (`tfrlemi14`). Jim Kingdon and Norman Megill. |
| [set.mm dfdb8ad](https://github.com/metamath/set.mm/blob/dfdb8ad1a5f47f0325ea0c08c5d8f20ca2c927ff/set.mm) | 62 | Permutations of finite intervals (`metakunt34`), factorials and finite birthdays of inverse powers of two (`pw2bday`). metakunt, Wolf Lammen, Alexander van der Vekens, Steven Nguyen, Ender Ting, Scott Fenton, Norman Megill and Mario Carneiro. |
| [set.mm 184808b](https://github.com/metamath/set.mm/blob/184808b68276601ef830d2ab4ceed426185c5845/set.mm) | 36 | Founded induction, module dimension (`rgmoddim`) and graph isomorphisms. Scott Fenton, Alexander van der Vekens, Thierry Arnoux, Mario Carneiro, Wolf Lammen, Steven Nguyen, Rohan Ridenour, Norman Megill and Stefan O’Rear. |
| [set.mm cd587dc](https://github.com/metamath/set.mm/blob/cd587dcaf9211a787d4c3d4f78b5c7b2ee3488e6/set.mm) | 56 | Subwords, closed walks and surreal numbers. Alexander van der Vekens, Benoît Jubin, Stefan O’Rear, Scott Fenton, Norman Megill, Mario Carneiro and Glauco Siliprandi. |
| [set.mm d3fcfe1](https://github.com/metamath/set.mm/blob/d3fcfe1a02d32e0de123bb442eb374460cfca36c/set.mm) | 14 | Functions, order and units of the integers (`zrngunit`). Alexander van der Vekens, Scott Fenton, Benoît Jubin, Stefan O’Rear, Mario Carneiro and Jon Pennant. |
| [set.mm 0436004](https://github.com/metamath/set.mm/blob/0436004a1baa2a35a443e50fb71bc5120c6d9c22/set.mm) | 6 | Suprema, dyadic squares and substitution. Norman Megill, Drahflow, Thierry Arnoux and Mario Carneiro. |
| [set.mm 7d51d40](https://github.com/metamath/set.mm/blob/7d51d402fc0c77443559df6bd4e66ce17a4d06de/set.mm) | 55 | Quantification, arithmetic and normed spaces. Norman Megill, Mario Carneiro, Scott Fenton, Paul Chapman, Steve Rodriguez and Chen-Pang He. |
| [mm-tactics file1.mm](https://github.com/GinoGiotto/mm-tactics/blob/631843b2be93d3ed2beee603d775c14cf198a045/file1.mm) and [solver output](https://github.com/GinoGiotto/mm-tactics/blob/631843b2be93d3ed2beee603d775c14cf198a045/output2.txt) · [CC0](https://github.com/GinoGiotto/mm-tactics/blob/631843b2be93d3ed2beee603d775c14cf198a045/LICENSE) | 4 | GinoGiotto’s `hypneg1` and three solver proofs (`gglong`, `walsh2`, `ggancom`). The port uses `biimtrid` for `syl5bi` and `notnotrdd` for `notnotrddd`. |
| [w4.mm 676d195](https://github.com/GinoGiotto/w4.mm/blob/676d195759a15faa5cc028fa2cd82e0898d04f2b/w4.mm) · [CC0](https://github.com/GinoGiotto/w4.mm/blob/676d195759a15faa5cc028fa2cd82e0898d04f2b/LICENSE) | 3 | GinoGiotto’s `th0` and `th0i` are now `wal4s` and `wal4i`. OpenAI Codex derived the source axiom `w4` as the theorem `walsh4` using existing classical logic. |

The 412 proofs from [the Intuitionistic Logic Explorer](https://us.metamath.org/ileuni/mmil.html) replay with the definitions of this classical database. The port preserves their conclusions, hypotheses and required distinct-variable conditions. It adjusts argument order, expands some helper proofs and renames local variables where necessary. The `iset-` prefix distinguishes 37 labels from existing ones.

Forematics, Metamath and mmverify.py checked all 60,773 proofs. Metamath also checked markup and independence of contributor mathboxes. A separate comparison checked for repeated statements and hypotheses up to variable renaming in the core, both extensions and quarantine.

## Selected proofs from The Art of Computer Programming

The [proof index](TAOCP.md) maps 63 topics in Donald Knuth’s [The Art of Computer Programming](https://www-cs-faculty.stanford.edu/~knuth/taocp.html) to the chapter in [set.mm](set.mm), from `knbcnormalize` through `knsatruref`. It gives the book references, related formalizations and the hypotheses and scope of each result. OpenAI Codex wrote 1,280 Metamath proofs, including supporting lemmas. The latest 208 cover three-block transposition, congruential periods, the joint law of reservoir sampling, corrected trial quotients, merge sort, prefix codes, separate chaining, submask periods, commafree codes and SAT preprocessing.

The shared prerequisites include Thierry Arnoux’s strong recursion and Fibonacci section, Zhi Wang’s finite product argument through `hashixp` and his exponential estimate `eftle`. For the full-period proof, 17 of Zhi Wang’s lemmas on prime valuations and their prerequisites moved from his mathbox to the shared algorithm tools section, including `pcpwm1lift` and `pcpowpm1`. These reused lemmas retain their original credits, statements and proofs and are excluded from the chapter count. Forematics, Metamath and mmverify.py checked the core with the chapter included. The new proofs use six of the seven permitted set-theory axioms and add no definitions or axioms.

## Further proofs from public Metamath databases

This batch adds 615 verified statements, including supporting lemmas, to the [core](set.mm). Each source link identifies the exact revision used. The proofs retain the original contribution dates and revision credits. No axioms, definitions, syntax or variables were added.

### Intuitionistic Logic Explorer

The 429 [iset.mm](https://us.metamath.org/ileuni/mmil.html) results retain their original conclusions, hypotheses and mandatory distinct-variable conditions. They are proved here in the classical database. For example, Thierry Arnoux’s proof of Bertrand’s ballot problem, revised by Jim Kingdon, gives another proof of #30 alongside `ballotth`. It does not change the number of problems covered.

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Finite sets, rational arithmetic, permutations of finite sums (`seq3f1o`), the ballot problem (`ballotfi`), dependent induction (`depind`) and the cardinality of the open unit interval (`iooreen`) | Jim Kingdon, Mario Carneiro, Thierry Arnoux, Norman Megill, Alexander van der Vekens, Matthew House, Scott Fenton, Stefan O’Rear and Paul Chapman | 405 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Scalar multiplication of multivariate polynomials (`mplvscafi`) | Jim Kingdon | 1 | [iset.mm · 023c668](https://github.com/metamath/set.mm/blob/023c6680fb2aa3243d465883912119bc434e372e/iset.mm) |
| Finite support, finite bags and the unique highest power of two dividing a positive integer (`pw2dvdseu`) | Jim Kingdon, Alexander van der Vekens and Mario Carneiro | 10 | [iset.mm · a05108f](https://github.com/metamath/set.mm/blob/a05108f50fa1689a0792f9553bc9f6f66c186212/iset.mm) |
| Constant sums and sums over singletons | Mario Carneiro and Thierry Arnoux | 3 | [iset.mm · dfdb8ad](https://github.com/metamath/set.mm/blob/dfdb8ad1a5f47f0325ea0c08c5d8f20ca2c927ff/iset.mm) |
| A lemma on sums over integer intervals (`isummolemnm`) | Jim Kingdon | 1 | [iset.mm · 184808b](https://github.com/metamath/set.mm/blob/184808b68276601ef830d2ab4ceed426185c5845/iset.mm) |
| Restricted specialization (`rspcda`) and square root construction | Thierry Arnoux and Jim Kingdon | 3 | [iset.mm · 3183320](https://github.com/metamath/set.mm/blob/318332026dda341eaa2b2be90b311b77fafae391/iset.mm) |
| Finite recursion and ordered pairs of sets of fractions | Jim Kingdon | 4 | [iset.mm · def637c](https://github.com/metamath/set.mm/blob/def637c13acc876b7344636b40dcb2b224ff62eb/iset.mm) |
| Existence of singletons and ordered pairs | Jim Kingdon | 2 | [iset.mm · 9f23d3c](https://github.com/metamath/set.mm/blob/9f23d3c6785de5e28c6fdf42e67d18a2044d6eb0/iset.mm) |

The port expands the source abbreviations for decidability and stability inside proofs. Where a step uses apartness, the port uses a checked inequality argument in the core. It also uses existing proofs such as `lttri4`, `fzfi`, `infssuzcl`, `seq1` and `seqp1`. No general rule equating apartness with inequality is assumed. Nine labels use the `iset-` prefix to avoid name collisions.

### Historical set.mm revisions

The 154 historical proofs include results that appeared in several editions. For example, `sbeqalbi` appears here once, and `rspcda` is counted above under iset.mm.

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Ordinal arithmetic, group operations, filters and first-order inferences (`smoge`, `isgrpod`, `extbas2`, `bnj1504`) | Jonathan Ben-Naim, Jeff Madsen, Andrew Salmon, Jeff Hankins, Paul Chapman, Scott Fenton, Stefan O'Rear and Steve Rodriguez | 39 | [set.mm 7-May-2015 · 6d85533](https://github.com/metamath/set.mm/blob/6d85533fa9a7c129b44fc10b2e5c2f94bec9ef9f/set.mm) |
| Existence and uniqueness in the orbit–stabilizer correspondence (`orbstaeu`) | Mario Carneiro | 1 | [set.mm 30-Jun-2016 · 2a77a92](https://github.com/metamath/set.mm/blob/2a77a92d476c647dd8e39c8bb2194f1fed46a84d/set.mm) |
| Existential quantification over an absent variable (`19.8vK`) | Norman Megill | 1 | [set.mm 2-Jul-2017 · a8e9204](https://github.com/metamath/set.mm/blob/a8e9204723e548a8e1dbcc9ff8fdea117f32049a/set.mm) |
| Equality of words and a congruence modulo a prime (`wrdeq0`, `modprm0g`) | Alexander van der Vekens | 2 | [set.mm 6-Aug-2018 · 185799b](https://github.com/metamath/set.mm/blob/185799bb944397b5d376ce3031c01bb62767e350/set.mm) |
| The ring of integers and logical inferences (`zzsplusg`, `bj-andnotimi`) | Thierry Arnoux and Benoit Jubin | 9 | [set.mm 25-Nov-2018 · 9f23d3c](https://github.com/metamath/set.mm/blob/9f23d3c6785de5e28c6fdf42e67d18a2044d6eb0/set.mm) |
| Membership in the identity relation (`bj-elid`) | Benoit Jubin | 1 | [set.mm 15-Oct-2019 · 3f3fc0f](https://github.com/metamath/set.mm/blob/3f3fc0fbb2a72dd6e5722681ce41728c6c1d9568/set.mm) |
| Closure for magmas (`mgmimp`) | Alexander van der Vekens | 1 | [set.mm 23-Jan-2020 · 05aeedd](https://github.com/metamath/set.mm/blob/05aeeddc385e4fbe4700a9cd9c71d9fd727efa76/set.mm) |
| Collinearity, equality and deduction (`coltr2`, `sbeqalbi`, `bj-dedthm`) | Thierry Arnoux, Andrew Salmon and Benoit Jubin | 3 | [set.mm 12-Apr-2020 · f37c4fd](https://github.com/metamath/set.mm/blob/f37c4fd16661d6f5a7e88a2cca8131f2c911ab14/set.mm) |
| Edgeless graphs and endpoints of simple graph edges (`umgr0op`, `usgrrnedg`) | Mario Carneiro and Alexander van der Vekens | 2 | [set.mm 19-Oct-2020 · c60c6c8](https://github.com/metamath/set.mm/blob/c60c6c8ac8e42f9057fe8e275ac4c66e7f08ef59/set.mm) |
| Upper and lower bounds for sets of surreal numbers (`nobndup`, `nobnddown`), graphs and order | Scott Fenton, Stefan O’Rear, Alexander van der Vekens, Wolf Lammen, Benoit Jubin and Glauco Siliprandi | 27 | [set.mm · 364198d](https://github.com/metamath/set.mm/blob/364198de946069de6ea044503129709d83f5e4ee/set.mm) |
| Walks, word representations (`wlkwwlkbij`, `wlknwwlksnbij2`) and permutations | Alexander van der Vekens, Wolf Lammen, Norman Megill, Benoit Jubin and Peter Mazsa | 34 | [set.mm · 3183320](https://github.com/metamath/set.mm/blob/318332026dda341eaa2b2be90b311b77fafae391/set.mm) |
| A closed walk lemma (`dlwwlknonclwlknonf1olem1`) | Alexander van der Vekens | 1 | [set.mm · eeb6fa0](https://github.com/metamath/set.mm/blob/eeb6fa026af8058175dd14bbd5589ab0b54abe7e/set.mm) |
| Substitution, recursion, ordered pairs and vectors | Benoit Jubin, Wolf Lammen, Paul Chapman, Alexander van der Vekens, M L, Mario Carneiro and Peter Mazsa | 18 | [set.mm · 6e16c91](https://github.com/metamath/set.mm/blob/6e16c91b03d8f5f27ddeacd8ddce4eea313857dd/set.mm) |
| Substitution for a variable that is not free (`ichnfimlem1`) | Wolf Lammen | 1 | [set.mm · 8871271](https://github.com/metamath/set.mm/blob/8871271beb125c0922640718dc40375eb92306f9/set.mm) |
| Symmetric groups, permutations (`permsetex`) and substitution | Alexander van der Vekens and Wolf Lammen | 3 | [set.mm · 175494e](https://github.com/metamath/set.mm/blob/175494e181cc62553258046efde1b9c59d074304/set.mm) |
| Graph isomorphisms, ring homomorphisms and left ideals | Alexander van der Vekens and Steven Nguyen | 3 | [set.mm · fbacef8](https://github.com/metamath/set.mm/blob/fbacef820f2b32c787040d278087dadcbf4e02dd/set.mm) |
| Hereditarily finite sets (`r1omhf`) and number systems | BTernaryTau and Ender Ting | 8 | [set.mm · a05108f](https://github.com/metamath/set.mm/blob/a05108f50fa1689a0792f9553bc9f6f66c186212/set.mm) |

### Contributor branches

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Real bounds and suprema, including conditional results under a hypothetical least positive real (`sn-nminposlem`) | Steven Nguyen | 15 | [icecream17/set.mm · 266f558](https://github.com/icecream17/set.mm/blob/266f5584af852e081beab87c2bce07af1d21aed2/set.mm) |
| Restricted quantifiers (`rexexn0`) | Peter Mazsa | 5 | [mazsa/set.mm · 5c00594](https://github.com/mazsa/set.mm/blob/5c00594d2d8465251d24701d6bc41ad7cb610eea/set.mm) |
| Cosets and relation composition (`brcoredund`) | Peter Mazsa | 9 | [mazsa/set.mm · cfb2b66](https://github.com/mazsa/set.mm/blob/cfb2b6678018d88aae11f62dbbd456d9546e11fa/set.mm) |
| Cardinality of finite functions and their domains (`fnfidmeng`, `hashfnfi`) | BTernaryTau | 2 | [BTernaryTau/set.mm · e341bc0](https://github.com/BTernaryTau/set.mm/blob/e341bc04eb65aa59f3d8dcc15536b6365f485188/set.mm) |
| Equality of restricted functions (`fveqresssdm`) | BTernaryTau | 1 | [BTernaryTau/set.mm · db240fa](https://github.com/BTernaryTau/set.mm/blob/db240fa0bc765a1b6fb30dd88be86ec714ff0964/set.mm) |

To keep contributor mathboxes independent, some proofs expand steps by Alan Sare (`ad5ant12`), Norman Megill (`nf-syl6reqr`, `nf-syl5reqr`, `nf-syl6rbbr`), Richard Penner (`onnoxp`, `onnoxpg`) and Rohan Ridenour (`rr-elrnmpt3d`). Steven Nguyen’s least-positive-real hypothesis stays local to the results that use it.

Forematics, Metamath and mmverify.py verified the resulting 61,560 proofs. Metamath also checked markup and mathbox independence. A separate comparison against the core, optional extensions and quarantine checked for repeated statements up to variable renaming.

## Public proofs of order, arithmetic, algebra and logic

This batch adds 327 proofs, including supporting lemmas, to [the core at 5474b49](https://github.com/treeform/forematics/commit/5474b49faf4b5a0bfabee3f2e3d139335b940e15). The linked revisions identify the source of each group. Individual statements retain their contributor and revision credits.

### Results from iset.mm

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Order and limits (`rebtwn2z`, `recvguniq`), finite sums (`seqf1og`), ring modules, polynomials, roots (`rpcxproot`), the zero product principle (`dichmul0or`) and “all some” quantifiers (`ralsmd`) | Mario Carneiro, Jim Kingdon, Stefan O’Rear, Matthew House, Peter Mazsa, Alexander van der Vekens, Thierry Arnoux and David A. Wheeler | 96 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Existence of conditional classes (`iset-ifelpwund`, `iset-ifexd`) | Benoit Jubin | 2 | [iset.mm · fea6a5e](https://github.com/metamath/set.mm/blob/fea6a5e1e41b212f959e2c1c7586a09d705fb59c/iset.mm) |
| Bounding a rational number by consecutive integers and taking suprema of integer sets (`qbtwnzlemex`, `zsssupcl`) | Jim Kingdon | 4 | [iset.mm · 3122344](https://github.com/metamath/set.mm/blob/31223447224f1faa385b97a04aa8b00ee8c76c8e/iset.mm) |
| Operations on equivalence classes of ordered pairs (`ovec`) | Norman Megill, with revisions by David Abernethy and Mario Carneiro | 1 | [iset.mm · e299e79](https://github.com/metamath/set.mm/blob/e299e79ae43678279574f843ebedf5827afdf2ec/iset.mm) |
| Restricted quantification, indexed intersections and ordered pairs (`iset-iinconstm`, `opexv`) | Jim Kingdon, Norman Megill and Mario Carneiro | 8 | [iset.mm · 9f23d3c](https://github.com/metamath/set.mm/blob/9f23d3c6785de5e28c6fdf42e67d18a2044d6eb0/iset.mm) |
| Predicate calculus, existential uniqueness (`eu3`) and conditional derivations in the study of `ax-12` | Norman Megill, Raph Levien, Gérard Lang and Andrew Salmon | 36 | [iset.mm · e15d99c](https://github.com/metamath/set.mm/blob/e15d99c7e7da9d98a43de0005a21fb37fd0ff71f/iset.mm) |
| Quantifier inferences (`iset-19.9d`, `iset-exdistrf`) | Norman Megill and Mario Carneiro | 2 | [iset.mm · 968e44b](https://github.com/metamath/set.mm/blob/968e44b1b11c4c2c87d25507fc971ea06745ac0d/iset.mm) |

All 149 ports from the [Intuitionistic Logic Explorer](https://us.metamath.org/ileuni/mmil.html) preserve the conclusions, hypotheses and mandatory distinct-variable conditions in the source. In early revisions the typecode for set variables was `set`. Here it is `setvar`. Thirty labels received the `iset-` prefix to avoid collisions. For instance, Jim Kingdon’s `iset-ressbasid` concerns the base of a restriction. Alexander van der Vekens’ `ressbasid` concerns the structure itself.

The proofs run in the classical core. The port uses existing results such as `lttri2` and `lelttr` for real order, `ressbas` for structure restrictions and `cxpefd` for complex powers. It expands source abbreviations for stability and decidability, and uses verified inequality arguments for intermediate steps involving apartness. The three `a12study` results are conditional statements about formulas from the 2018 edition. Their hypotheses are local to the proofs.

### Archived set.mm results

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Structure restriction, matrix entries and matrix–vector products (`mamuvecfv`) | Alexander van der Vekens | 4 | [set.mm 24-Dec-2018 · 5d25fb8](https://github.com/metamath/set.mm/blob/5d25fb808227a4f43e424dbbd564b04433a1680d/set.mm) |
| Explicit finite support in internal direct products (`dprdffi`), implication and universal quantification (`bj-alrimh`) | Mario Carneiro and Benoit Jubin | 9 | [set.mm 5-May-2019 · 7662640](https://github.com/metamath/set.mm/blob/7662640e11b0a0b344e986aed7ff852094b6f85a/set.mm) |
| Word lengths (`ccatws1lenrev`) and one-based simplex coordinates (`hist-k0004ss2`) | Richard Penner, Alexander van der Vekens and Stefan O'Rear | 6 | [set.mm 14-Oct-2021 · c14e61c](https://github.com/metamath/set.mm/blob/c14e61c9b7dffa24619f7a6471fa09af7e237afb/set.mm) |
| Ordered pairs, paths and cycles in simple graphs (`fvmptopab1`, `constr3cycllem1`) | Alexander van der Vekens | 44 | [set.mm · c8211c9](https://github.com/metamath/set.mm/blob/c8211c92c8f7bb98225a43e53883e0e835221887/set.mm) |
| Order, restrictions and bounds of surreal numbers (`sltgtso`, `nosino`) | Scott Fenton | 11 | [set.mm · 2bbfecc](https://github.com/metamath/set.mm/blob/2bbfecc047a10df1618f3c3dc2cfef6afd0f0732/set.mm) |
| Equality of subwords and closed walks grouped by starting vertex (`swrdeq`, `clwwlksnun`) | Alexander van der Vekens | 16 | [set.mm · 51b7db1](https://github.com/metamath/set.mm/blob/51b7db1f8009a24609adab5e772352c4016bc331/set.mm) |
| Bijections between representations of closed walks (`clwwlknonclwlknonf1olem`, `dlwwlknonclwlknonf1olem2`) | Alexander van der Vekens | 2 | [set.mm · 08f50ed](https://github.com/metamath/set.mm/blob/08f50edabeecf89248d5919002721837afd1daee/set.mm) |
| Interchanging variables in a formula (`wl-ich`) | Wolf Lammen | 6 | [set.mm · 94d3908](https://github.com/metamath/set.mm/blob/94d3908299847bf9cee0c84a9af7fc5274e21cc4/set.mm) |
| Subalgebras and substitution in multivariate polynomial rings (`selvval2lem3`) | Steven Nguyen | 3 | [set.mm · 2abb346](https://github.com/metamath/set.mm/blob/2abb346dd3329350893d71c1ad94702e9c24a0f3/set.mm) |
| A sufficient condition for a left ideal (`dflidl2lem`) and complex multiplication (`ovmul`) | Alexander van der Vekens and Gino Giotto | 2 | [set.mm · 7dabe6a](https://github.com/metamath/set.mm/blob/7dabe6af25be264575dab13d3e80cb21dbe8f495/set.mm) |
| Lemmas on well-ordering indexed unions (`weiunlem1`, `weiunfrlem2`) | Matthew House | 4 | [set.mm · 8d5e180](https://github.com/metamath/set.mm/blob/8d5e1809ef1ec938e92a9f8f8157e4ae66febe9a/set.mm) |
| Justifying definitions and substitution (`just2-df`, `just3-df`, `stdpc4lem`) | Wolf Lammen, drawing on Benoit Jubin’s proof for `stdpc4lem` | 3 | [set.mm · 2ac6b82](https://github.com/metamath/set.mm/blob/2ac6b82e58da865e01bc16fa397db9896508d75d/set.mm) |

### Contributor forks and other databases

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Natural ordinal sums and products, order bounds and ordinal transitivity (`nadd12d`, `nmuladdel3rd`, `ontr1d`) | Scott Fenton | 19 | [SiddharthSivasubramaniyam/set.mm · 2c15812](https://github.com/SiddharthSivasubramaniyam/set.mm/blob/2c1581250a61f36592e565bcee3296116334e351/set.mm) · [CC0](https://github.com/SiddharthSivasubramaniyam/set.mm/blob/2c1581250a61f36592e565bcee3296116334e351/LICENSE) |
| Dyadic fractions and real numbers in the surreals (`ltpw2s`, `z12reno`, `elreno3`, `recut2`) | Scott Fenton | 9 | [lukemurphy147/set.mm · 9e019fc](https://github.com/lukemurphy147/set.mm/blob/9e019fc7ba4e4c59fb3fe443de91e40e0a340e95/set.mm) · [CC0](https://github.com/lukemurphy147/set.mm/blob/9e019fc7ba4e4c59fb3fe443de91e40e0a340e95/LICENSE) |
| Bounds and converse formulas for transitive closure (`ttrclub`, `brttrcl3`, `brcnvttrclcnv`) | Scott Fenton | 4 | [lukemurphy147/set.mm · 37cd8c8](https://github.com/lukemurphy147/set.mm/blob/37cd8c81737aa2e794282399837b77096f2b8486/set.mm) · [CC0](https://github.com/lukemurphy147/set.mm/blob/37cd8c81737aa2e794282399837b77096f2b8486/LICENSE) |
| Weak deduction, symmetric difference, ordered pairs and relations (`nf-dedt`, `nf-symdifeq12`, `nf-brssetsn`) | Scott Fenton, Norman Megill and set.mm contributors, with proof shortenings by Eric Schmidt and Andrew Salmon | 28 | [nf.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) |
| Representing functions and operations by their values (`nf-dffn5`, `nf-fov`) and restricting relations (`nf-coires1`) | Frédéric Liné, Scott Fenton and set.mm contributors | 7 | [nf.mm · e94e36e](https://github.com/metamath/set.mm/blob/e94e36ea62e1f731378f7dfecd9c11f6a167c4f4/nf.mm) |
| Disjunction elimination with implication and negation (`bspr30`) | Boris Shminke, using Giovanni Mascellani’s `contrd` | 1 | [free-for-metamath · 510e4e9](https://github.com/inpefess/free-for-metamath/blob/510e4e995680a88630e37b542773f730e07e87ab/classical/propositional-theorems.mm) |

The 35 New Foundations proofs use the core’s definitions of symmetric difference, ordered pairs, Cartesian products and composition. The ports expand helper proofs by Norman Megill (`nf-syl5rbbr`, `nf-syl6reqr` and `nf-syl6rbbr`) and Giovanni Mascellani (`contrd`) to keep contributor mathboxes independent.

Forematics, Metamath and mmverify.py verified all 61,951 proofs in this revision. Metamath checked the markup and mathbox independence. The comparison against the prior core, optional editions and quarantine found no duplicate statements up to variable renaming. The batch adds no axioms, definitions or symbols.

## Public proofs of graph theory, analysis and number theory

This batch adds 222 proofs, including supporting lemmas and alternate formulations, to [the core at 394f533](https://github.com/treeform/forematics/commit/394f533b8fefc50299a3233a81afd1b99909f39e). Each table links to the exact public revision used. Individual statements retain their contributor credits.

### Graphs, real order and transfinite recursion

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Endpoint sets, vertex degrees and Eulerian paths in multigraphs (`isupgren`, `isumgren`, `eulerpathum`) | Mario Carneiro, Alexander van der Vekens and Jim Kingdon | 42 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Zero is less than one in the strict real order (`iset-0lt1rr`, originally `ax-0lt1`) | Jim Kingdon | 1 | [iset.mm · 8c3cb4e](https://github.com/metamath/set.mm/blob/8c3cb4eec7bcceeaf8586c6471551703d74240d4/iset.mm) |
| Agreement of functions arising from transfinite recursion (`iset-tfrlem1`, `tfrlem2`, `iset-tfrlem5`) | Norman Megill, with revisions by David Abernethy | 5 | [iset.mm · 9137582](https://github.com/metamath/set.mm/blob/9137582ec8a65e13683b66e7838b8885fbdcd6d6/iset.mm) |

The 48 ports from the [Intuitionistic Logic Explorer](https://us.metamath.org/ileuni/mmil.html) preserve the source conclusions, hypotheses and mandatory distinct-variable conditions. They run in the classical core. OpenAI Codex supplied new proofs of `isupgren` and `isumgren` using `isupgr`, `isumgrs` and `hash2en` to express endpoint counts as bijections. Later steps reuse stronger lemmas from the core. In particular, `eulerpathum` shows that a multigraph with finitely many vertices and an Eulerian path has zero or two odd-degree vertices. The result `iset-0lt1rr` is a theorem proved from `0lt1sr` and `ltresr`.

### Earlier editions of set.mm

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| First-order inferences, transitive closures and minimal elements (`bnj1453`, `bnj1528`) | Jonathan Ben-Naim, with proof shortenings by Andrew Salmon and a proof after Don Monk | 25 | [set.mm 14-Jun-2015 · b1e9e47](https://github.com/metamath/set.mm/blob/b1e9e47b8040b97727b72e4fec43777c19ea28cf/set.mm) |
| Comparability under isomorphism and derivative lemmas (`isowelem`, `dvlmlem1`) | Mario Carneiro | 3 | [set.mm 14-Jun-2016 · 7fb2de9](https://github.com/metamath/set.mm/blob/7fb2de9f836dedd14f7a8b1ebceec6b5f6fc3620/set.mm) |
| Limits of factorial products (`faclimlem5`) | Scott Fenton | 4 | [set.mm 9-Dec-2017 · 39b2d52](https://github.com/metamath/set.mm/blob/39b2d52f55884e3421df472b2972bf2d3fbf27c8/set.mm) |
| Rising factorials and the gamma product (`gammacvglem1`, `gammacvglem3`) | Scott Fenton | 5 | [set.mm 21-Jan-2018 · 2871803](https://github.com/metamath/set.mm/blob/2871803bceb09ad16e5ff6791e2315d1c7315226/set.mm) |
| Symmetry of non-freeness for variables (`bj-nfcsymlem`) | Benoit Jubin | 1 | [set.mm 7-Oct-2018 · 6c81a88](https://github.com/metamath/set.mm/blob/6c81a88f4dd4fa1e8651967b417834435d69d95e/set.mm) |
| Index bounds for subwords of a concatenation (`swrdccatin2lem1`) | Alexander van der Vekens | 1 | [set.mm 17-Oct-2018 · 01afaa2](https://github.com/metamath/set.mm/blob/01afaa2a82a2b995aebbf6613480724554e5bc74/set.mm) |
| Cyclic shifts of prime-length words (`cshwshashlem1a`) | Alexander van der Vekens | 1 | [set.mm 4-Nov-2018 · 67a1605](https://github.com/metamath/set.mm/blob/67a16050d205962811c6cedd15c81fb89815fef2/set.mm) |
| Explicit support of functions and linear combinations (`cantnfreslem`, `lcomfsup`) | Mario Carneiro and Stefan O'Rear | 5 | [set.mm 13-Jun-2019 · 9d09649](https://github.com/metamath/set.mm/blob/9d09649c17d7e2596319b296d63716c441af824c/set.mm) |
| Scalar and diagonal matrices, monomials, and polynomial matrix transformations (`scmatscmidbi`, `m2pminv2`) | Alexander van der Vekens | 21 | [set.mm 1-Dec-2019 · 7fab032](https://github.com/metamath/set.mm/blob/7fab032c021c386a5f7b7bdcadfde556b6d20a60/set.mm) |
| Supremum criterion using a greatest element (`supmaxlem`) | Jeff Hoffman | 1 | [set.mm 9-Mar-2020 · 777b116](https://github.com/metamath/set.mm/blob/777b11632826ca83613cc246d5e3a18c0a8db6d3/set.mm) |
| Primorial products, divisibility and bounds (`prmdvdsprmorp`, `prmorlelcmf`) | Alexander van der Vekens | 7 | [set.mm 27-Aug-2020 · 1561344](https://github.com/metamath/set.mm/blob/156134434a4162befd5d7372b7ddbd0c20660a24/set.mm) |
| Word rotations, walk extensions, conditional relation powers and founded induction (`hist-relexpaddd`, `hist-frins3`) | Alexander van der Vekens, Drahflow and Scott Fenton, with revisions by Richard Penner and Mario Carneiro | 13 | [set.mm · ae61401](https://github.com/metamath/set.mm/blob/ae614014815625a988ff277f18c71c13002b7060/set.mm) |
| Fundamental theorem of calculus for continuously differentiable functions on the real line and a bound on surreal birthdays (`hist-ftc2re`, `hist-nosupbday`) | Thierry Arnoux and Scott Fenton | 2 | [set.mm · 5fc8b5b](https://github.com/metamath/set.mm/blob/5fc8b5b553006f84d6882e89f61050ba711f663e/set.mm) |
| Value at zero of a closed walk operator defined for positive lengths (`numclwwlkovf0`) | Alexander van der Vekens | 1 | [set.mm · 431cf5b](https://github.com/metamath/set.mm/blob/431cf5bfcb431a4ad597ca929457e0d7749d5e9d/set.mm) |
| Possible y-coordinates of line–circle intersections (`itsclc0lem4`) | Alexander van der Vekens | 1 | [set.mm · f06e87a](https://github.com/metamath/set.mm/blob/f06e87a008fe4d228919b1dcdf80921793988ae6/set.mm) |
| Substitution expressed with universal quantifiers (`sb6lem`) | Steven Nguyen | 1 | [set.mm · 2c02680](https://github.com/metamath/set.mm/blob/2c02680327cccba7f2fd6409f0fad07d73736e94/set.mm) |
| Interchangeable variables and their freeness conditions (`wl-ich-lem1d`, `dfich2ai`, `dfich2bi`) | Wolf Lammen and Alexander van der Vekens | 3 | [set.mm · de4db4d](https://github.com/metamath/set.mm/blob/de4db4d1773eacb77af274ecdbb013a4d11d7be5/set.mm) |
| Lexicographic order and line equations in the plane with coordinates indexed by 1 and 2 (`hist-rrx2plordso`, `hist-line2`) | Alexander van der Vekens | 23 | [set.mm · 3b3019d](https://github.com/metamath/set.mm/blob/3b3019d492b105b63e989fbf13981c10eac3dfbb/set.mm) |
| Lemmas for Fermat’s theorem at exponent four with the coprimality hypothesis on A and C (`hist-flt4lem1` through `hist-flt4lem5f`) | Steven Nguyen | 9 | [set.mm · 011d4ec](https://github.com/metamath/set.mm/blob/011d4eca0c5ed5ea302583427bb38ddbb6b48e5a/set.mm) |

The 127 archived proofs include intermediate steps such as `bnj1410` for `bnj1411`. The `hist-` prefix distinguishes historical formulations. For instance, the nine exponent-four lemmas use coprimality of `A` and `C` where the current development uses `A` and `B`. The general case of Fermat’s last theorem remains open in this edition.

### Proofs from a contributor fork and free-for-metamath

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Order types of subsets, ordinal injections and positive-slope affine isomorphisms (`ordtypess`, `f1onint`, `reliniso`) | Stefan O'Rear | 6 | [Dante-Broggi/set.mm · 8546abb](https://github.com/Dante-Broggi/set.mm/blob/8546abb23bb1facffa2e7c0689e2023e2c203d78/set.mm) · [CC0](https://github.com/Dante-Broggi/set.mm/blob/8546abb23bb1facffa2e7c0689e2023e2c203d78/LICENSE) |
| Signs of products, integer intervals, iterated derivatives and sign changes in coefficient words (`mulppd`, `hashnnmin`, `dvnm1r`, `signsvval`) | Thierry Arnoux | 28 | [Dante-Broggi/set.mm · b51b214](https://github.com/Dante-Broggi/set.mm/blob/b51b2148ba9ead8951d8ad55db1cf0e938cd72f7/set.mm) · [CC0](https://github.com/Dante-Broggi/set.mm/blob/b51b2148ba9ead8951d8ad55db1cf0e938cd72f7/LICENSE) |
| Quantifiers, specialization and asymmetry (`bspr37`, `bspr40`–`bspr49`) | Boris Shminke, adapted with OpenAI Codex | 11 | [free-for-metamath · 510e4e9](https://github.com/inpefess/free-for-metamath/blob/510e4e995680a88630e37b542773f730e07e87ab/classical/predicate-calculus-theorems.mm) |
| Existence and uniqueness of a set equal to a given set (`bspr57`, `bspr58`) | Boris Shminke, adapted with OpenAI Codex | 2 | [free-for-metamath · 510e4e9](https://github.com/inpefess/free-for-metamath/blob/510e4e995680a88630e37b542773f730e07e87ab/classical/equality-theorems.mm) |

The 34 proofs from Dante-Broggi’s fork use current notation and dependency names. The 13 Mendelson exercises from Boris Shminke’s collection use local generalization and substitution rules. A class relation represents the binary predicate in `bspr46` and `bspr49`.

Forematics, Metamath and mmverify.py verified all 62,275 proofs. Metamath also checked markup and mathbox independence. The new entries introduce no axioms, definitions or symbols. The comparison against the core, optional editions and quarantine found no duplicate statements up to variable renaming.

## Public proofs of bounds, irrationality and geometry

This batch adds 371 proofs, including supporting lemmas and historical formulations, to [the core at b3b15d7](https://github.com/treeform/forematics/commit/b3b15d70a1aac9545b38a2338c05dfc4d17e2e3e). The tables link to the exact source revisions. The individual statements retain the original credits.

### Real and complex analysis, order and graphs

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Order, products and complex inequality (`sowlin`, `iset-apreim`) | Jim Kingdon and Matthew House | 22 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Suprema of integer sets and the floor function (`suprzclex`, `iset-apbtwnz`) | Jim Kingdon and Norman Megill | 14 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Powers, complex conjugates and absolute values (`iset-cjap`, `ltabs`) | Jim Kingdon | 15 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Maximum and minimum of a real pair using absolute value (`maxabs`, `minabs`) | Jim Kingdon, Benoît Jubin and Norman Megill | 30 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Bounds in the extended reals and intersections of open intervals (`xrminadd`, `iooinsup`) | Jim Kingdon, Norman Megill and Mario Carneiro | 27 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Products, continuity of reciprocals and irrationality (`iset-reccn2ap`, `iset-eirrap`, `iset-sqrt2irrap`) | Mario Carneiro, Jim Kingdon, Scott Fenton and Paul Chapman | 13 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Finite sets of bags and finite support (`psrbagmax`, `psrbagfsuppd`) | Mario Carneiro and Jim Kingdon | 9 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Product metrics and continuous operations (`xmetxp`, `cnrehmeocntop`) | Norman Megill, Mario Carneiro, Jim Kingdon and Glauco Siliprandi | 28 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Exponentials, change of base and irrational logarithms (`iset-rplogbchbase`, `iset-logbgcd1irrap`, `iset-2irrexpqap`) | Jim Kingdon, Mario Carneiro, David A. Wheeler, Stefan O’Rear, Alexander van der Vekens and Taylor Barrella | 26 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Hypergraph incidence and edges of simple graphs (`isuhgrm`, `isusgren`, `subumgredg2en`) | Alexander van der Vekens and Mario Carneiro | 19 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Piecewise functions and distances to rational numbers (`repiecef`, `iset-apdiff`) | Jim Kingdon | 9 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |

The [Intuitionistic Logic Explorer](https://us.metamath.org/ileuni/mmil.html) supplied 212 results. Of these, 116 keep their original statements. In the remaining 96, the prefix `iset-` identifies a classical interpretation of numerical apartness (`=//=`) as inequality (`=/=`). The comparison with the source checked the conclusions and hypotheses under this substitution and confirmed that the mandatory distinct-variable conditions were unchanged.

OpenAI Codex supplied new proofs of `sowlin`, `iset-remulext1`, `iset-apreim`, `isuhgrm` and `isusgren` using the core’s order, equality and graph results. In Jim Kingdon’s `iset-2irrexpqap`, the square root of two raised to the logarithm of nine to base two equals three. Both the base and exponent are irrational.

### Archived geometry, algebra, set theory and graph proofs

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Image filters and convergence via a filter base (`filfm`, `flimfbas`) | Jeff Hankins | 7 | [set.mm 14-Aug-2015 · e11ee1e](https://github.com/metamath/set.mm/blob/e11ee1e8205608aff34f8d0eb59dba6eef90ac87/set.mm) |
| Nonvanishing of rising factorials on the domain of the gamma function (`risefacn0`) | Scott Fenton | 2 | [set.mm 15-Jan-2018 · c88ee69](https://github.com/metamath/set.mm/blob/c88ee69c6907354c7a5c5d0b3cf6d48385d51ca5/set.mm) |
| Index bounds for subwords that cross a concatenation boundary (`swrdccatin12lem3b`) | Alexander van der Vekens | 3 | [set.mm 13-May-2018 · cd9b2ad](https://github.com/metamath/set.mm/blob/cd9b2ad0512431b006ebc7d14a5c86d8dee9bb45/set.mm) |
| Successive substitutions of variables (`wl-sbcom3`) | Giovanni Mascellani, with proof shortening by Wolf Lammen | 1 | [set.mm 18-Sep-2018 · c5b226a](https://github.com/metamath/set.mm/blob/c5b226ae77c79d46781aac18c2d8bf04f76961be/set.mm) |
| Index bounds for cyclic shifts of closed walks (`clwwisshclwwlem1`) | Alexander van der Vekens | 6 | [set.mm 11-Oct-2018 · 3841b39](https://github.com/metamath/set.mm/blob/3841b3961e177b82a8651cfc663349cf21ea035b/set.mm) |
| A nonempty word fixed by a one-place cyclic shift is constant (`cshw1v`) | Alexander van der Vekens | 1 | [set.mm 30-Oct-2018 · d34602d](https://github.com/metamath/set.mm/blob/d34602d58e785722aa98dcf6045224fe67c05bb4/set.mm) |
| Entries of two-by-two matrices and column vectors (`ma2muvecfvlem2`) | Alexander van der Vekens | 2 | [set.mm 19-Jan-2019 · 36f1f90](https://github.com/metamath/set.mm/blob/36f1f900d7ede73204210c3f2c570679c7a67bc0/set.mm) |
| Extending finitely supported coefficients in linear independence arguments (`lindslinindimp1lem2`) | Alexander van der Vekens | 2 | [set.mm 11-May-2019 · 427824c](https://github.com/metamath/set.mm/blob/427824cab37d2b9ea47314b2638395a2d73ec84a/set.mm) |
| Point reflections preserve distance in Tarski geometry (`mirdis`) | Thierry Arnoux | 7 | [set.mm 29-May-2019 · 1fe4215](https://github.com/metamath/set.mm/blob/1fe4215e1a24f7c45aad394b83b554506abec59f/set.mm) |
| Finite support expressed using an inverse image (`rabfsupp`) | Thierry Arnoux | 1 | [set.mm 8-Jul-2019 · 1681406](https://github.com/metamath/set.mm/blob/16814063865a17395d1b25cd417fc7900431a3f7/set.mm) |
| Substitution and quantifier reduction for uniqueness arguments (`wl-lem-moreduce`) | Wolf Lammen | 2 | [set.mm 5-Oct-2019 · e69c111](https://github.com/metamath/set.mm/blob/e69c1111234b9327d2148aeffe8f0c1e6efd388f/set.mm) |
| Induction step for a telescoping group sum (`telescfzgsumlem`) | Alexander van der Vekens | 1 | [set.mm 23-Nov-2019 · 5f2887c](https://github.com/metamath/set.mm/blob/5f2887c379e4dc0a792ecd607d8ae1e19e60c0d8/set.mm) |
| Polynomial matrices expanded using coefficient matrices (`pmatcollpw1id`, `hist-pmatcollpw3`) | Alexander van der Vekens | 14 | [set.mm 1-Dec-2019 · b914949](https://github.com/metamath/set.mm/blob/b914949c436f390e3f8a9c952b0b9257e5fd4895/set.mm) |
| Additive group isomorphism between a ring and its one-by-one matrices (`mat1gic`) | Alexander van der Vekens | 2 | [set.mm 29-Dec-2019 · ed48d55](https://github.com/metamath/set.mm/blob/ed48d556e36c8171556ac71e7a0001935bf0fe6a/set.mm) |
| Suprema in the converse order, least common multiples and primorial divisibility (`lcms`, `prmordvdslcms`) | Alexander van der Vekens and Norman Megill | 12 | [set.mm 19-Aug-2020 · d323658](https://github.com/metamath/set.mm/blob/d32365801053c72dd8dce460035f1cb7c159a6f3/set.mm) |
| Restrictions, loops, empty graphs and neighborhoods (`usgr0v0e`, `nbgrnv0`) | Alexander van der Vekens | 6 | [set.mm 12-Nov-2020 · bdc0de7](https://github.com/metamath/set.mm/blob/bdc0de7fc457117a9f47b48f326837df9629f5da/set.mm) |
| Vertex functions for zero-length walks and walks traversing one edge twice (`1wlk2v2elem2`) | Alexander van der Vekens | 2 | [set.mm 24-Mar-2021 · 6d6b407](https://github.com/metamath/set.mm/blob/6d6b40745e465c8a8e260cb29afd7f3fab318193/set.mm) |
| Transfer of unique existence, subwords of concatenations and graph structures (`hist-reuxfr`, `swrdccatin12`) | Norman Megill, Benoît Jubin, Mario Carneiro and Alexander van der Vekens | 13 | [set.mm · 4ac08a2](https://github.com/metamath/set.mm/blob/4ac08a28742ffbc49c913989932c5a55b31be633/set.mm) |
| Closed walks of positive length counted by starting vertex and the degree formula for length two (`hist-numclwwlk4`, `numclwwlkovf2num`) | Alexander van der Vekens | 10 | [set.mm · ce43189](https://github.com/metamath/set.mm/blob/ce43189d5d1b7933e1701ed239deeef833bb9e1f/set.mm) |
| Closed subwalks expressed as substrings (`extwwlkfablem`, `2clwwlk2clwwlklem1`) | Alexander van der Vekens | 3 | [set.mm · 24b016c](https://github.com/metamath/set.mm/blob/24b016cdc5164db90c1a584de3f319d1d9dec3ab/set.mm) |
| Agreement and unions of partial functions in founded recursion and a surreal birthday bound (`frrlem5c`, `noetalem4`) | Paul Chapman and Scott Fenton, with revisions by Mario Carneiro and Scott Fenton | 5 | [set.mm · dbfdb3f](https://github.com/metamath/set.mm/blob/dbfdb3fffad32007fad4eea091a3ca4bed8f4dba/set.mm) |
| Uniqueness over a Cartesian product and substitution in a negated formula (`opreu2reurex1`, `hist-nsb`) | Alexander van der Vekens and Steven Nguyen | 2 | [set.mm · e104897](https://github.com/metamath/set.mm/blob/e1048972f5a2eac49d7a12de416ae2e6cc06c78c/set.mm) |
| Counting hereditarily finite sets via the Ackermann bijection, recursion over nested pairs, projective space, injectivity and lines in the plane (`r1om`, `hist-frpoins3xp3g`, `hist-rrx2linest2`) | Stefan O’Rear, Scott Fenton, Steven Nguyen, BTernaryTau and Alexander van der Vekens | 14 | [set.mm · 9779cec](https://github.com/metamath/set.mm/blob/9779cec1ffc588ccf2014577bb9b1e263991ef54/set.mm) |
| Inference forms for cross products, antisymmetry, the scalar triple product and the vector triple product identity (`crosspalti`, `crosspdoti`, `crossp3i`) | Jiamin Zhao | 16 | [set.mm · 851e268](https://github.com/metamath/set.mm/blob/851e268976236865fd28f16cc92deabd62707dea/set.mm) |

The 134 archived proofs include 48 historical formulations with the `hist-` prefix. Two proofs use the current concatenation theorem `ccatval1` with the same alphabet for both words. The Ackermann bijection in `hist-ackbij2` uses `r1fun`, `r1dmlim` and `pm3.2i`. In the Cartesian product results, `hist-ralxp3f` uses explicit non-freeness hypotheses, and `hist-ralxp3` derives them from distinct-variable conditions.

### Contributor forks and New Foundations

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Commutativity when every group element squares to the identity, with a substitution lemma (`monsterord2com`, `sbceq1ddi2`) | Giovanni Mascellani, using Prover9, GAPT and mmpp | 2 | [giomasce/set.mm · 6b64e80](https://github.com/giomasce/set.mm/blob/6b64e8068b1c1c82d2fb714c42ae2615bee80094/set.mm) · [CC0](https://github.com/giomasce/set.mm/blob/6b64e8068b1c1c82d2fb714c42ae2615bee80094/LICENSE) |
| Evaluation of functions and binary operations in maps-to notation (`fvmpti2`, `ovmpti2`) | Drahflow | 2 | [Drahflow/set.mm · f0c76e6](https://github.com/Drahflow/set.mm/blob/f0c76e60eab8a533075e357e92f21a835653fbb5/set.mm) · [CC0](https://github.com/Drahflow/set.mm/blob/f0c76e60eab8a533075e357e92f21a835653fbb5/LICENSE) |
| Real intervals, subgroups and ring identities (`0icopnfimpicc`, `subgimpssbas`, `rngimpidbas`) | David A. Wheeler | 9 | [Dante-Broggi/set.mm · bb5aeb4](https://github.com/Dante-Broggi/set.mm/blob/bb5aeb46de3fd0cde92edf64eb9acfc9aa6c04cb/set.mm) · [CC0](https://github.com/Dante-Broggi/set.mm/blob/bb5aeb46de3fd0cde92edf64eb9acfc9aa6c04cb/LICENSE) |
| Class complements, restricted inclusion and equality, and the sets containing a given object (`nf-elcomplg`, `nf-ssofss`, `nf-eqrelk`, `nf-setswith`) | Scott Fenton, with a syllogism by Norman Megill, adapted with OpenAI Codex | 12 | [nf.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) |

The 13 proofs from contributor forks include Giovanni Mascellani’s machine-generated group proof with explicit substitutions. The 12 ports from nf.mm use the core’s class operations and ordered pairs. Class complements are differences from the universal class. The proof of `nf-setswith` uses Peter Mazsa’s existing notation for sets containing a given object.

Forematics, Metamath and mmverify.py verified all 62,752 proofs. Metamath also checked markup and mathbox independence. The comparison against the core, optional editions and quarantine found no duplicates up to variable renaming. The additions introduce no axioms, definitions or symbols.

## Public proofs of limits, algebra and well-ordering

These 190 additions build on [the core at 5da0f3a](https://github.com/treeform/forematics/commit/5da0f3a96d921e6e82af2a431edc571242a07d9a). Counts include supporting lemmas and historical formulations. The tables link to the source revisions, and each proof retains its contributor credits.

### Sums, structures and real analysis

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Finite sums and products, partial sums and ratio estimates (`fsum3`, `fsum3ser`, `fprodseq`) | Jim Kingdon, Mario Carneiro, Norman Megill and Scott Fenton | 7 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Restriction of structures and intersections of subgroups and subrings (`ressplusgd`, `subgintm`, `subrgintm`) | Alexander van der Vekens, Jim Kingdon, Mario Carneiro, Stefan O’Rear and Thierry Arnoux | 18 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Linear subspaces, ideals and polynomial operations (`islssm`, `lssintclm`, `2idlvalg`, `mplmulrg`) | Jim Kingdon, Mario Carneiro, Norman Megill and Stefan O’Rear | 11 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Dedekind cuts, continuity and uniqueness of limits (`dedekindeu`, `dedekindicc`, `iset-limcimo`, `limccnpcntop`) | Jim Kingdon, Mario Carneiro and Norman Megill | 19 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Recovering a polynomial from its coefficients, a zero of cosine and the principal cosine bijection (`plycoeid3`, `cosz12`, `ioocosf1o`) | Mario Carneiro and Jim Kingdon | 5 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Edges and loops in simple pseudographs (`isuspgren`, `usgruspgrben`) | Alexander van der Vekens | 5 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Series estimates and vanishing terms (`cvgcmp2nlemabs`, `nconstwlpolem0`) | Jim Kingdon | 2 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |

Of the 67 results from the [Intuitionistic Logic Explorer](https://us.metamath.org/ileuni/mmil.html), 64 retain the original formulas. The three limit results `iset-limcdifap`, `iset-limcimolemlt` and `iset-limcimo` interpret numerical apartness as classical inequality. All 67 match the source hypotheses and conclusions under this interpretation, with unchanged mandatory distinct-variable conditions.

OpenAI Codex adapted the finite sum and product proofs using `seqfveq` to compare the terms up to the final index. The subspace proofs use `n0` to express nonemptiness by exhibiting an element. The pseudograph proof uses `hash2en` to relate endpoint counts to bijections. The Dedekind cut arguments derive the source’s least upper bound step from `axsup`, which is already a theorem in the core.

### Earlier matrix, order and graph results

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Matrix actions and solving linear systems by inversion (`mamuvecass`, `lsesolinvbi`) | Alexander van der Vekens | 5 | [set.mm 26-Feb-2019 · cfbde80](https://github.com/metamath/set.mm/blob/cfbde801e535cab0caa4594a79232ec2bee811dc/set.mm) |
| Existence and substitution under uniqueness conditions (`wl-lem-exmosb`, `wl-lem-spmol`) | Wolf Lammen | 3 | [set.mm 1-Oct-2019 · 05d6ca9](https://github.com/metamath/set.mm/blob/05d6ca93e097200e0e5654b51924adefc359931b/set.mm) |
| Recovering matrix entries from constant polynomials (`m2cpminvval`) | Alexander van der Vekens | 1 | [set.mm 12-Dec-2019 · d34dd9e](https://github.com/metamath/set.mm/blob/d34dd9e0b818257ffa99cfa6605deaf70af4ffee/set.mm) |
| Suprema in the converse order, continuity of distance to a set, interval endpoints and measurable infima (`infmxrre`, `hist-metdscn2`, `hist-mbfinf`) | Mario Carneiro, Thierry Arnoux, Norman Megill, Jeff Hankins, Paul Chapman and Glauco Siliprandi | 36 | [set.mm 17-Aug-2020 · 721f5b3](https://github.com/metamath/set.mm/blob/721f5b3fb5e08e8b7842f9f03e392ab2ee588d48/set.mm) |
| Real numbers as suprema of rational sequences and three closure properties on a three-element set (`hist-rpnnen1lem5`, `hist-clsk1indlem4`) | Mario Carneiro and Richard Penner | 7 | [set.mm 6-Jul-2021 · 1a701a1](https://github.com/metamath/set.mm/blob/1a701a1398bd342841e97e0af6ce9ca7b5ec68ed/set.mm) |
| A two-step walk that uses one edge twice (`2trllemA`, `wlkntrllem2`) | Alexander van der Vekens | 3 | [set.mm 15-Sep-2021 · d631e9a](https://github.com/metamath/set.mm/blob/d631e9a3f147ef273f40506406fd31c4c4f93563/set.mm) |
| Explicit slot indices for constructed structures and injectivity of walk extensions expressed using substrings (`hist-2strstr`, `hist-wwlksnextinj`) | Mario Carneiro and Alexander van der Vekens | 8 | [set.mm · dbab2c6](https://github.com/metamath/set.mm/blob/dbab2c62e513e0d860a8d0056859b78a946749ed/set.mm) |
| Walk restrictions, bijections between representations of closed walks and counts of walks in regular graphs (`clwwlksbij`, `clwwlksvbij`, `hist-numclwwlkqhash`) | Alexander van der Vekens | 21 | [set.mm · b6d9198](https://github.com/metamath/set.mm/blob/b6d91985163285cb27ecfcc46c31e4e4791dc2ab/set.mm) |
| Characterization of Moore collections with explicit sethood (`bj-ismoorec`) | Benoît Jubin | 1 | [set.mm · fc778c9](https://github.com/metamath/set.mm/blob/fc778c9fe51796d0e42385b79599449a411e05e4/set.mm) |
| Distances and intersections of lines with circles, expressing the origin as the constant zero function (`hist-2sphere0`, `hist-inlinecirc02preu`) | Alexander van der Vekens | 13 | [set.mm · 4146baa](https://github.com/metamath/set.mm/blob/4146baa4f9a7409cd45d74cab5c6f1a5c5b5f6d4/set.mm) |

The 98 archived results include 71 labels prefixed with `hist-`. The August 2020 revision expresses an infimum as a supremum in the converse order. The rational sequence lemmas from July 2021 omit two sethood hypotheses. The port of `2trllemA` instantiates both class bounds in `hashprg` with the universal class.

### Logic and relations from forks and nf.mm

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Equality and membership under distinct-variable conditions, without relying on ax-8 (`ax8bvv` and eight lemmas) | Gino Giotto (GG) | 9 | [GinoGiotto/set.mm · f03b065](https://github.com/GinoGiotto/set.mm/blob/f03b065bb99d6f4582f24daeb00e6ecfe55dc9fe/set.mm) · [CC0](https://github.com/GinoGiotto/set.mm/blob/f03b065bb99d6f4582f24daeb00e6ecfe55dc9fe/LICENSE) |
| Characterization of well-ordering without the union axiom (`dfwe3`) | BTernaryTau | 1 | [BTernaryTau/set.mm · f81d1fd](https://github.com/BTernaryTau/set.mm/blob/f81d1fd75c2c535993d6b14512a8b7b1d13f1a57/set.mm) · [CC0](https://github.com/BTernaryTau/set.mm/blob/f81d1fd75c2c535993d6b14512a8b7b1d13f1a57/LICENSE) |
| Uniqueness of relation values restricted to the domain and range (`raldmrmorn`) | Peter Mazsa | 1 | [mazsa/set.mm · 0120042](https://github.com/mazsa/set.mm/blob/0120042446608ad1b922f59873f745099f000791/set.mm) · [CC0](https://github.com/mazsa/set.mm/blob/0120042446608ad1b922f59873f745099f000791/LICENSE) |
| Tail cross products of functions, their domains and restrictions (`nf-fntxp`, `nf-dmtxp`, `nf-restxp`), ordered pairs, images and the subset relation (`nf-opkelopkabg`, `nf-elimakg`, `nf-dfid4`) | Scott Fenton, adapted with OpenAI Codex | 14 | [nf.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) |

The dependency check confirmed that Gino Giotto’s `ax8bvv` avoids `ax-8`. Its distinct-variable conditions require the two set variables to be distinct from the class parameter. The port expands Giotto’s first lemma inside `ax8bvv-lem2`. BTernaryTau’s `dfwe3` proves an equivalence for well-ordering without using `ax-un`. Both statements are proved theorems. The 14 results from nf.mm use the core’s existing class and relation operations.

Forematics, Metamath and mmverify.py verified all 63,070 proofs. Metamath checked the markup and mathbox independence. Comparing the new statements with the core, optional editions and quarantine found no duplicates up to variable renaming. The additions introduce no axioms, symbols or definitions.

## Public proofs of derivatives, graph walks and equinumerosity

These 149 additions build on [the core at e03255c](https://github.com/treeform/forematics/commit/e03255cfe8c60864ebe27d54c6b59d6dfb808de6). Counts include supporting lemmas and historical formulations. Each table links to the exact source revisions. Individual proofs retain their contributor credits.

### Limits and derivatives from iset.mm

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Limits of mappings, continuity at a point, derivatives of constants and the real identity function (`iset-limcmpted`, `dvcnp2cntop`, `dvconstre`, `dvidre`) | Jim Kingdon and Mario Carneiro | 11 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Sum and product rules at a point, reciprocals, constant multiples, negation and subtraction (`dvaddxx`, `dvmulxx`, `iset-dvrecap`, `dvmptsubcn`) | Mario Carneiro, with revisions by Jim Kingdon | 8 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |

The [product rule](https://us.metamath.org/ileuni/dvmulxx.html) and 13 other results retain their original formulas. Five ports (`iset-limcmpted`, `iset-eldvap`, `iset-dvidrelem`, `iset-dvidsslem` and `iset-dvrecap`) interpret numerical apartness as classical inequality. Under that interpretation all 19 match the original hypotheses and conclusions and preserve the mandatory distinct-variable conditions.

OpenAI Codex adapted the limit proof by renaming a bound variable with `cbvral` in the core’s limit criterion `ellimc3`. For the differentiability criterion `iset-eldvap`, removing the evaluation point from the domain gives the same difference quotient as in `eldv`.

### Earlier results from set.mm

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Chinese remainder theorem on a closed interval, incidence geometry, complex addition and recursion (`crt`, `efp`, `ccpgrp`, `bnj1545`) | Jonathan Ben-Naim, Mario Carneiro, Frédéric Liné and David A. Wheeler | 10 | [set.mm 4-Jun-2015 · 1d1ed55](https://github.com/metamath/set.mm/blob/1d1ed55ebb337d784ce47a9804e5c56bb9a3db15/set.mm) |
| Syllogisms with negated existentials, free groups, fundamental groups, volume and filters (`hist-celarent`, `hist-frgpup2`, `hist-pi1xfr`, `fgsb2`) | David A. Wheeler, Mario Carneiro and Frédéric Liné, with a revision by Stefan O'Rear | 19 | [set.mm 18-Aug-2016 · 93df1f4](https://github.com/metamath/set.mm/blob/93df1f43476e78db923e957ba6fc02f6b06e78e1/set.mm) |
| Explicit nonfreeness conditions for substitution and indexed products (`ceqsalgENF`, `hbixp1ENF`, `subtr2ENF`) | Norman Megill, Jeff Madsen and Jeff Hankins, with a proof shortened by Andrew Salmon | 6 | [set.mm 27-Dec-2016 · 64f6861](https://github.com/metamath/set.mm/blob/64f6861ac2f5e4b0113ea60713a75f3b7a928ea5/set.mm) |
| Integer rings, complex squares, factorial limits, class abstractions and incidence geometry (`zcyg`, `hist-zncrng2`, `hist-cnre2csqima`, `hist-faclimlem3`, `isibg2aalem3`) | Frédéric Liné, Mario Carneiro, Scott Fenton, Thierry Arnoux and Stefan O'Rear | 23 | [set.mm 9-Dec-2017 · 6740822](https://github.com/metamath/set.mm/blob/674082223b246ff7f6e3084757a4d16510e6119c/set.mm) |
| Bounds on the overlap of two segments of a word (`2shwrd2lem1a`, `2shwrd2lemlem`) | Alexander van der Vekens | 2 | [set.mm 27-May-2018 · cd53e83](https://github.com/metamath/set.mm/blob/cd53e835c25e5dc6685c4a03d022a22c35c26193/set.mm) |
| Two-edge sequences and a lemma on vertices of friendship graphs (`2trllemH`, `2trllemE`) | Alexander van der Vekens | 3 | [set.mm · fea4956](https://github.com/metamath/set.mm/blob/fea49566eeed8c49dede8a84c5487a77f28991d0/set.mm) |
| Tail Cartesian products, quotient sets and equivalence relations on coelements (`txpeq12d`, `txpres2`, `dmqseqqsim`, `mdisjimd`) | Peter Mazsa | 15 | [set.mm · 4c449cb](https://github.com/metamath/set.mm/blob/4c449cb0e6ed2818b817b827631de04bb4b5ed66/set.mm) |
| Counting closed walks according to whether they revisit their start two steps before the end (`numclwwlk3lem`) | Alexander van der Vekens | 2 | [set.mm · c43a184](https://github.com/metamath/set.mm/blob/c43a184ad18d2b5116bdb491d4cf26cad346b516/set.mm) |
| Membership in sets of closed walks and the length-one case at a vertex without a loop (`numclwwlkovfel`, `clwwlk1nloop`) | Alexander van der Vekens | 4 | [set.mm · 4694838](https://github.com/metamath/set.mm/blob/469483834d00f6ff6b7ce59a0157faae76c81c89/set.mm) |
| Walk extensions, a bijection between nonempty closed walks and their word representations and subwalks in friendship graphs (`wwlksnextsur`, `hist-clwlkclwwlkf1o`) | Alexander van der Vekens | 13 | [set.mm · fb848e9](https://github.com/metamath/set.mm/blob/fb848e9594a4b31bfe4ec68a2ccb5490123c4b76/set.mm) |
| Carry bit of a full adder when its first input is fixed (`wl-3mintru2tru`, `wl-3mintru2fal`) | Wolf Lammen | 2 | [set.mm · c6ca384](https://github.com/metamath/set.mm/blob/c6ca3848c4b0f6d91b0340bd779b42787c90f18a/set.mm) |
| Composition with the identity as an intersection (`coi1in`) | Benoît Jubin | 1 | [set.mm · ecc276b](https://github.com/metamath/set.mm/blob/ecc276bdc4e59538ac9142efe0a141bcc7152e9c/set.mm) |

Of the 100 proofs from earlier revisions, 47 have labels prefixed with `hist-` to distinguish them from existing formulations. For coprime positive integers M and N, the Chinese remainder theorem `crt` shows that every pair of remainders corresponds to exactly one integer from 0 through MN − 1. Eight of Peter Mazsa’s proofs appear in Scott Fenton’s mathbox alongside the tail Cartesian product results they use.

### Word operations, power sets and bijections

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Iterated derivatives of the zero function, word operations and coefficients after multiplication by a linear factor (`dvnconst0`, `splwrds1`, `signhv1`, `signhvn`) | Thierry Arnoux, with expanded proofs by Stefan O'Rear, Alexander van der Vekens and Steve Rodriguez | 13 | [Dante-Broggi/set.mm · b51b214](https://github.com/Dante-Broggi/set.mm/blob/b51b2148ba9ead8951d8ad55db1cf0e938cd72f7/set.mm) · [CC0](https://github.com/Dante-Broggi/set.mm/blob/b51b2148ba9ead8951d8ad55db1cf0e938cd72f7/LICENSE) |
| Symmetric differences and adjoining elements (`nf-pwadjoin`, `nf-enadj`), two-valued functions and power sets (`nf-enprmap`), set exponentiation and the subset form of Schröder–Bernstein (`nf-sbthlem3`) | Scott Fenton, adapted with OpenAI Codex | 17 | [nf.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) |

The ports from Scott Fenton’s nf.mm use the core’s set operations and functions. In particular, `nf-enprmap` pairs two-valued functions with subsets of their domain, and `nf-sbthlem3` follows from the core’s Schröder–Bernstein theorem `sbth`.

Forematics, Metamath and mmverify.py verified all 63,245 proofs. Metamath checked markup and mathbox independence. Comparison with the core, optional editions and quarantine found no duplicate statements up to variable renaming. The additions introduce no axioms, symbols or definitions.

## Public proofs of sign changes, finite support and convergence

These 128 additions build on [the core at 7d24cc7](https://github.com/treeform/forematics/commit/7d24cc7431f964ba8a732cf0fb8ae09cec6dcfa1). The counts include supporting lemmas and historical formulations. Each table links to the source revisions. The proofs retain individual contributor credits.

### Coefficient sign changes and bijections

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Rule of signs for coefficient words under multiplication by `x − C` with positive `C` and nonzero constant term (`signw`, `signwlem`, `signsvtn0idx`) | Thierry Arnoux, with expanded steps by Stefan O'Rear, Alexander van der Vekens and Norman Megill | 23 | [Dante-Broggi/set.mm · b51b214](https://github.com/Dante-Broggi/set.mm/blob/b51b2148ba9ead8951d8ad55db1cf0e938cd72f7/set.mm) · [CC0](https://github.com/Dante-Broggi/set.mm/blob/b51b2148ba9ead8951d8ad55db1cf0e938cd72f7/LICENSE) |
| Bijections between function spaces and equinumerosity with the range of an injection (`nf-enmap1lem5`, `nf-enmap2lem5`, `nf-sbthlem2`) | Scott Fenton, adapted with OpenAI Codex | 9 | [nf.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) |
| Precomposition with a function distributes over the tail cross product (`nf-txpcofun`) | Scott Fenton, adapted with OpenAI Codex using Benoit Jubin’s proofs of `coindir`, `coindirss` and `comodular` | 1 | [nf.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) |

Thierry Arnoux’s `signw` counts sign changes in a list of real coefficients in ascending degree, skipping zeros. For a nonzero constant term and positive C, multiplication by the linear factor x − C increases the count by a positive odd integer. The proof uses the coefficient formulas from the previous batch. The port renames the index lemma to `signsvtn0idx` to keep the existing label intact.

### Finite sums, polynomials and convergence from iset.mm

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Finite support as vanishing outside a finite subset of the domain (`isfsuppfi`, `isfsuppfid`, `fsuppfiss`, `fsuppssal`) | Alexander van der Vekens, Steven Nguyen and Jim Kingdon, using a result by Thierry Arnoux | 4 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| A bound in the four-square theorem and the integral domain of residues modulo a prime (`4sqlem13m`, `znidom`) | Mario Carneiro, with revisions by Alexander van der Vekens and Jim Kingdon | 2 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Reindexing finite sums, applying homomorphisms, summing by rows and multiplying by constants (`gsumf1ofi`, `gsummhmfi`, `gsum2dfi`, `gsummulc1fi`) | Mario Carneiro, with revisions by Alexander van der Vekens, Jim Kingdon and Steven Nguyen | 10 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Finite bags, multivariate power series multiplication, and the zero and unit polynomials (`psrbagfsuppub`, `psrmulvalfifi`, `psr1fi`, `mpl0fi`, `mpl1fi`) | Jim Kingdon, Mario Carneiro and Stefan O’Rear, with revisions by Alexander van der Vekens and Steven Nguyen | 9 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Real and complex Cauchy sequences with an explicit convergence rate (`climrecvg1n`, `climcvg1n`) and comparison with a geometric series (`cvgcmp2n`) | Jim Kingdon | 3 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Ratio tests for series starting at one or at any integer (`cvgratnn`, `cvgratz`) | Norman Megill, with revisions by Jim Kingdon | 2 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |

The 30 ports preserve the source hypotheses, conclusions and mandatory distinct-variable conditions. OpenAI Codex adapted the [finite-support criterion](https://us.metamath.org/ileuni/isfsuppfi.html) to the core’s `isfsupp`. The support itself serves as the finite set in one direction. In the other direction, any finite set outside which the function equals its designated zero contains the support. The proof expands Thierry Arnoux’s `suppiniseg` to avoid a dependency across mathboxes.

For the two Cauchy criteria, `arch` gives an index beyond which the bound C/n falls below a given positive tolerance. The core’s `caucvg` then gives convergence. The [ratio test](https://us.metamath.org/ileuni/cvgratz.html) allows a complex series to start at any integer.

### Earlier results from set.mm

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Subspace bases and subbases, compact generation, meets and joins of covers, limits (`restsubbas`, `hist-kgen2ss`, `hist-fnejoin2`, `hist-cxplim`) | Mario Carneiro, Jeff Hankins and Frédéric Liné | 18 | [set.mm 7-May-2015 · 28e899c](https://github.com/metamath/set.mm/blob/28e899c4fc45f4d60abcd6bb7b2bd52d70324b9f/set.mm) |
| Transfinite recursion via well-founded recursion (`tfrALTlem`) | Scott Fenton | 1 | [set.mm 30-Jun-2017 · f04e35d](https://github.com/metamath/set.mm/blob/f04e35d8529e1e5b3ca6414029cf6250ecc59018/set.mm) |
| The real field as a restriction of the complex field, exponential and logarithmic group isomorphisms, and support under left multiplication (`hist-rearchi`, `hist-reefgim`, `hist-reloggim`, `hist-rrgsupp`) | Thierry Arnoux, Mario Carneiro and Stefan O'Rear | 23 | [set.mm 13-Jun-2019 · 683488c](https://github.com/metamath/set.mm/blob/683488c3b778492e30ab3a83f361be1786835faf/set.mm) |
| Additive-group isomorphism from a ring to its scalar matrices (`scmatgim`) | Alexander van der Vekens | 1 | [set.mm 30-Dec-2019 · 4792d5a](https://github.com/metamath/set.mm/blob/4792d5a993b4b68e85fae7a035debcd710c95e57/set.mm) |
| Rays expressed directly by betweenness, collinearity and reflection in Tarski geometry (`hist-ishlg`, `hist-hltr`, `hist-mirbtwnhl`) | Thierry Arnoux | 15 | [set.mm 9-Mar-2020 · 2ff0920](https://github.com/metamath/set.mm/blob/2ff0920897f9d93e2abb0140c94f73a6efabcba7/set.mm) |
| Length-two closed walks without a simple-graph assumption and conditional evaluation of restricted relations (`hist-numclwwlkovf2`, `hist-fvmptopab`) | Alexander van der Vekens | 2 | [set.mm · 12bb7eb](https://github.com/metamath/set.mm/blob/12bb7eb6c55846d2205b71fcac3ef3ef422b56d8/set.mm) |
| Removing the preimage of the last element of a finite successor ordinal without a separate sethood hypothesis on the source (`hist-dif1enlem`) | BTernaryTau | 1 | [set.mm · 5f2ff96](https://github.com/metamath/set.mm/blob/5f2ff96be94fd04a83bead004fe848671a0c088e/set.mm) |
| Surreal sums as an image of a Cartesian product intersected with the surreals (`addscllem1`) | Scott Fenton | 1 | [set.mm · 8921053](https://github.com/metamath/set.mm/blob/89210536dbbf40700d027e44f0b1841a7288c47f/set.mm) |
| Equivalence of separation by neighborhoods and by open neighborhoods (`isnrm4lem2`, `isnrm4lem3`) | Zhi Wang | 2 | [set.mm · 89b88d1](https://github.com/metamath/set.mm/blob/89b88d14e9aa4c68e848bbaaa5f784de04ce4215/set.mm) |
| An injective composition gives a bijection from the restricted domain of the first map onto the intermediate image (`hist-fcoresf1`) | Gérard Lang and Alexander van der Vekens | 1 | [set.mm · 0b6b89c](https://github.com/metamath/set.mm/blob/0b6b89c9f79efae5d2103bbe16c185a0e2107960/set.mm) |

The 65 results from earlier revisions include 55 labels prefixed with `hist-` to distinguish them from existing formulations. For example, `hist-fcoresf1` gives a bijection onto the intermediate image when a composition is injective.

Forematics, Metamath and mmverify.py verified all 63,440 proofs. Metamath checked markup and mathbox independence. Comparison with the core, optional editions and quarantine found no duplicate statements up to variable renaming. The additions introduce no axioms, symbols or definitions.

## Public proofs of collection, countability and recursion

These 111 additions build on [the core at 1cf8146](https://github.com/treeform/forematics/commit/1cf814606b2d437774d143032c31122bdd59afa1). Counts include supporting lemmas, adaptations and historical formulations. The tables link to the source revisions. The proofs retain individual contributor credits.

### Collection and countability from iset.mm

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Collection, strong collection, subset collection and replacement (`iset-coll`, `iset-strcoll`, `iset-sscoll`, `strcollnf`, `sscoll2`, `repizf2`) | Benoît Jubin and Jim Kingdon, using a proof by Jeff Madsen | 9 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Set induction with explicit and implicit substitution, and existence of an inductive set (`iset-setind`, `setindel`, `setindis`, `iset-inf`) | Jim Kingdon, Mario Carneiro and Benoît Jubin | 6 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| The power set of the ordinal one and its successor (`pw1on`, `pw1ne1`, `sucpw1nel3`) | Jim Kingdon and James E. Hanson | 3 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Enumeration of inhabited sets, finitely enumerable sets, finite sets and the natural numbers (`iset-ctm`, `enumct`, `finct`, `omct`) | Jim Kingdon | 4 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Enumerating a union from a family of enumerations and the union of two countable sets (`ctiunct`, `ctiunctal`, `unct`) | Jim Kingdon | 3 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |

All 25 statements preserve the source conclusions, hypotheses and mandatory distinct-variable conditions. OpenAI Codex proved five schemes that iset.mm takes as axioms. They appear here as theorems.

| Source scheme | Forematics theorem | Derivation |
| --- | --- | --- |
| [Subset collection](https://us.metamath.org/ileuni/ax-sscoll.html) | `iset-sscoll` | The target’s power set contains a suitable subset for every parameter. The proof expands Jeff Madsen’s `indexa`. |
| [Strong collection](https://us.metamath.org/ileuni/ax-strcoll.html) | `iset-strcoll` | The boundedness theorem `bnd` provides a set of witnesses. Subset collection removes elements that witness no input. |
| [Collection](https://us.metamath.org/ileuni/ax-coll.html) | `iset-coll` | The first conjunct of the conclusion under the existential quantifier in `strcollnf` suffices. |
| [Set induction](https://us.metamath.org/ileuni/ax-setind.html) | `iset-setind` | Apply `setind` to the class of sets satisfying the formula. |
| [Infinity](https://us.metamath.org/ileuni/ax-iinf.html) | `iset-inf` | Expand the restricted universal quantifier in `zfinf2`. |

The countability proofs use an extra point in the target of an enumeration to accommodate empty sets. In `ctiunct`, the hypotheses supply the enumerations used to enumerate the union. The port of `iset-ctm` uses `djudoml`, `fodomnum` and `fodomr`. The `iset-` prefix avoids a collision with the Turing machine symbol.

### Fixed points, recursion and number theory

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Abian’s fixed-point criterion, quantifier-free transfinite recursion, two-factor product bijection and interval intersections (`abianfp`, `tfrqfree`, `cbcpcp`, `iint`) | Frédéric Liné, Norman Megill and Scott Fenton, with revisions by David Abernethy and Mario Carneiro | 19 | [set.mm 24-Apr-2017 · 6e31799](https://github.com/metamath/set.mm/blob/6e31799f35ee6d8cf289294a99cfb8a5061819cd/set.mm) |
| Well-founded recursion by taking the union of compatible partial solutions, including existence and uniqueness (`hist-wfr1`, `wfr2c`, `hist-wfr3`) | Scott Fenton, with a revision by Mario Carneiro | 15 | [set.mm 29-Nov-2017 · 18ce9ac](https://github.com/metamath/set.mm/blob/18ce9ac2bc6c16b4fd0df8ae2e1fe56e13b02f2a/set.mm) |
| Hereditary classes and the intersection of transitive relations containing a given relation (`lem1frege76a`, `lem2frege76a`) | Richard Penner | 2 | [set.mm 13-Jun-2020 · d8e0e4c](https://github.com/metamath/set.mm/blob/d8e0e4cf46e6874b9b072c3981893b046575aff6/set.mm) |
| Infinite descent in positive integers, cancellation modulo a prime, division with remainder and values of the odd completion of the Liouville function (`nndesc0d`, `prmmodmulcand`, `nndivremd`, `liouoddprmd`) | Zhi Wang | 17 | [PR 5560](https://github.com/metamath/set.mm/pull/5560) · [2b857b3](https://github.com/metamath/set.mm/blob/2b857b375741305241151385c0fcc6d9c9933a8e/set.mm) |

The 53 proofs from earlier set.mm revisions include five labels prefixed with `hist-` for distinct formulations of well-founded recursion. The proof of `abianfp` uses transfinite iteration to characterize the existence of a fixed point. The 17 results from PR 5560 come from an earlier revision of Zhi Wang’s work on the Liouville function.

### Singletons, quotients and descending chains

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Classes of singleton subsets, recovery by union, preservation of disjointness and the singleton test for unique existence (`nf-unipw1`, `nf-pw1disj`, `nf-pw111`, `nf-dfeu2`) | Scott Fenton, with a syllogism by Norman Megill, adapted with OpenAI Codex using the existing `Singletons` class | 26 | [nf.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) |
| Quotients of singleton restrictions and universal relations, Cartesian product classes and the converse of the range Cartesian product (`dmressnqs`, `n0xpdmqs`, `ecxpg`, `cnvxrn`) | Peter Mazsa, with expanded steps by Benoit Jubin and Scott Fenton | 6 | [mazsa/set.mm · ef2cb59](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/set.mm) · [CC0](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/LICENSE) |
| A family of nonempty sets admitting a point-deleting subset operator has no finite member (`infchn`) | Jerry James’s statement, generalized and reproved by OpenAI Codex using Jeff Hankins’s minimality lemma | 1 | [jamesjer/set.mm · cd33684](https://github.com/jamesjer/set.mm/blob/cd336844dc416ed16a3ea91cba272bfeaa9df7fb/set.mm#L577057-L577069) · [CC0](https://github.com/jamesjer/set.mm/blob/cd336844dc416ed16a3ea91cba272bfeaa9df7fb/set.mm#L21-L23) |

The nf.mm ports express the class of singleton subsets of A as the intersection of its power class with Scott Fenton’s existing class of singletons. For `infchn`, OpenAI Codex removed the requirement that the family itself be a set. If the family had a finite member, it would have a minimal member among that member’s subsets, contradicting the deletion property.

Forematics, Metamath and mmverify.py verified all 63,721 proofs. Metamath checked markup and mathbox independence. All 111 new proofs avoid the axiom of choice. The subset collection proof uses only extensionality, replacement and power set beyond logic and definitions. The additions introduce no axioms, symbols or definitions.

## Public proofs of convergence, group actions and geometry

These 130 additions build on [the core at a211f1d](https://github.com/treeform/forematics/commit/a211f1db8010a828039d02285f88dfcbeacac4f9). The count includes supporting lemmas, adaptations and historical formulations. Each proof credits its contributors. The tables link to the source revisions.

### Real sequences, continuity and derivatives

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Convergence with a C/n bound and the Newton iteration for square roots (`cvg1n`, `resqrexlemcvg`, `resqrexlemex`) | Jim Kingdon and Mario Carneiro | 3 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Continuity of the maximum, minimum and a piecewise linear function that vanishes on the unit interval (`iset-maxcncf`, `iset-mincncf`, `hovercncf`) | Jim Kingdon | 3 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Integer powers as a group homomorphism and limits of compositions on punctured domains (`iset-expghmap`, `iset-limccoap`) | Mario Carneiro, with revisions by Alexander van der Vekens and Jim Kingdon | 2 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| The derivative as a union over the interior of the domain and a bound on its differentiability set (`iset-dvfvalap`, `dvbssntrcntop`) | Mario Carneiro, with revisions by Jim Kingdon | 2 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |

The proof of `cvg1n` converts a pair of strict inequalities into an absolute error bound, applies `climrecvg1n` and converts back to the original formulation. The next two proofs use this result to construct a nonnegative square root by Newton’s method. OpenAI Codex adapted the iset.mm proofs to the classical core, translating numerical apartness to inequality and identifying the metric topology and the punctured domains in the derivative formulas.

### Group actions and representatives

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Nonsolvability of symmetric groups of degree at least five, automorphisms of radical extensions and the symmetric action on generic roots (`symgnabseries`, `rimradicalabl`, `mplfracautgim`) | Beckett Kaplinski, with OpenAI Codex | 37 | [PR 5643](https://github.com/metamath/set.mm/pull/5643) · [a65b6ca](https://github.com/metamath/set.mm/blob/a65b6caf455a9f02bda6aa9d7609de26c3260848/set.mm) |
| Equivalence class representatives and induced operations, including order, commutativity, associativity and distributivity (`ngereq`, `ngord`, `ngoprcom`, `ngoprass`, `ngoprdi`) | Mario Carneiro, with expanded steps by Norman Megill and Mario Carneiro, adapted by OpenAI Codex | 13 | [Dante-Broggi/set.mm · 0664d89](https://github.com/Dante-Broggi/set.mm/blob/0664d89fab4403ff3f6e1c48a4c372454a4736e1/set.mm#L83596-L83779) · [CC0](https://github.com/Dante-Broggi/set.mm/blob/0664d89fab4403ff3f6e1c48a4c372454a4736e1/set.mm#L15-L17) |

The results from PR 5643 are from the first public revision. The obstruction to an abelian series in `symgnabseries` applies to finite symmetric groups of degree at least five. This is an intermediate result for problem 16. The step from nonsolvability to the general polynomial of every higher degree remains open in this edition.

[Mario Carneiro’s real-number construction](https://github.com/Dante-Broggi/set.mm/commit/0664d89fab4403ff3f6e1c48a4c372454a4736e1) contains 13 general results on representatives. The draft omits distinct-variable declarations needed by several proofs. The port keeps all 13 conclusions, explicitly quantifies the auxiliary variables in the hypotheses, supplies freshness conditions for those variables and omits unused hypotheses. It writes out the historical equivalence predicate to avoid adding a relationhood requirement. All 13 proofs now verify.

### Singletons and equinumerosity

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Equinumerosity and finiteness of classes of singleton subsets, Cantor’s inequality and equality of relations on singletons (`nf-enpw1`, `nf-nenpw1pw`, `nf-pw1fin`, `nf-sikexlem`) | Scott Fenton, adapted with OpenAI Codex using the singleton bijection and a syllogism by Norman Megill | 5 | [nf.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) |
| Equinumerosity classes of the empty set, singletons and power sets (`nf-df0c2`, `nf-df1c3g`, `nf-ncpwpw1`, `nf-ncpw1pwneg`) | Scott Fenton, adapted with OpenAI Codex | 9 | [nf.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) |

The nf.mm results use the existing class of singletons and equivalence classes under equinumerosity. The map sending each element to its singleton supplies the bijection needed for the cardinality arguments. No axioms of New Foundations are assumed.

### Earlier set.mm editions

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Function equality on covers, finite support in group sums and free modules, and integer primes (`eqfnung2`, `hist-haustsmsid`, `hist-frlmsslsp`, `dfprime2`) | Mario Carneiro, Stefan O'Rear and Frédéric Liné, with expanded steps by Norman Megill and Jeff Hankins, including a shortening by Wolf Lammen | 39 | [set.mm 1-Feb-2017 · 7a76260](https://github.com/metamath/set.mm/blob/7a7626033a8d86eb185d1830b5b1d6b2d92772f8/set.mm) |
| Dyadic intervals inside a prescribed half-open neighborhood (`dya2iocseg`) | Thierry Arnoux | 1 | [set.mm 29-Nov-2017 · 8e13d44](https://github.com/metamath/set.mm/blob/8e13d44591910d2bfc32f143b14030316da84459/set.mm) |
| The entries of a two-by-two matrix times a column vector (`ma2muvecfv`) | Alexander van der Vekens | 1 | [set.mm 08-Feb-2019 · f884220](https://github.com/metamath/set.mm/blob/f88422073849d28e93cc18143e2618e1d95ac080/set.mm) |
| Equality and sethood for unions with tagged products (`bj-uxtageq`, `bj-uxtagex`) | Benoît Jubin | 2 | [set.mm 4-Apr-2019 · 3b3dda1](https://github.com/metamath/set.mm/blob/3b3dda170e1447fc325b353b8c1bfcd0975e4d0f/set.mm) |
| Rays defined by betweenness, opposite sides of a line and unique triangle construction in a specified half-plane (`hist-opphl`, `hist-trgcopyeu`) | Thierry Arnoux | 12 | [set.mm 8-Aug-2020 · f40c4c7](https://github.com/metamath/set.mm/blob/f40c4c73ad32efd09ac1a9113689631d4150fd15/set.mm) |
| The primorial is at most the least common multiple of the first n positive integers (`prmorlelcms`) | Alexander van der Vekens | 1 | [set.mm 27-Aug-2020 · 0b9ce73](https://github.com/metamath/set.mm/blob/0b9ce7324f061a4218153f91e39c01be31043966/set.mm) |

The group sums and free module results use explicit expressions for the support of a function. In the geometry proofs, `hist-opphllem3` and `hist-opphllem4` treat special cases used to prove the more general `hist-opphllem6` and `hist-opphllem5` respectively.

Forematics, Metamath and mmverify.py verified all 63,867 proofs. Metamath also checked markup and mathbox independence. The 130 additions introduce no axioms, symbols or definitions. All existing statements and proofs are unchanged.

## Public proofs of completeness, polynomial matrices and derivatives

These 172 additions build on [the core at c07afdb](https://github.com/treeform/forematics/commit/c07afdb8599b62f270a6535675649dbe0d68d6c4). Counts include supporting lemmas, adaptations and historical formulations. Individual proofs credit their contributors. The tables link to the source revisions.

### Completeness and induction from iset.mm

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Intersections of inhabited classes of ordinals and the cardinality of well-orderable and finite sets (`onintonm`, `cardcl`, `ficardon`) | Mario Carneiro and Jim Kingdon | 3 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Real-number completeness for sequences with a reciprocal error bound (`iset-caucvg`, `caucvgre`) | Jim Kingdon, with a new proof of the first statement by OpenAI Codex | 2 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Negative trichotomy, extrema of pairs of real numbers and the power set of the ordinal one (`ltntri`, `maxclpr`, `minclpr`, `pw1ninf`) | Jim Kingdon | 4 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Existential elimination, successor characterization, transitivity and induction on finite ordinals (`bj-exlimmp`, `bj-nn0suc`, `bj-nntrans2`, `bj-findis`, `bj-findisg`, `bj-findes`) | Benoît Jubin, adapted by OpenAI Codex | 9 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |
| Chain rule by composition of limits on a punctured domain (`iset-dvcoapbr`) | Mario Carneiro, with revisions by Jim Kingdon | 1 | [iset.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/iset.mm) |

Jim Kingdon’s [real-number completeness statement](https://us.metamath.org/ileuni/axcaucvg.html) also appears as the axiom `ax-caucvg` in iset.mm. Here `iset-caucvg` proves that exact statement from `cvg1n`. The proof uses a bound of 1/n, handles equal indices separately and translates the source’s order and reciprocal notation. The proof of `caucvgre` then uses this theorem in place of the axiom. Neither proof uses Choice.

The chain rule `iset-dvcoapbr` uses `iset-limccoap`. It requires that no other point in the domain of the inner function have the same image as the point of differentiation. The port interprets numerical apartness as inequality. The existing `dvcobr` treats the more general case.

### Polynomial matrices, lattices and earlier set.mm editions

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| The union of all tails of a directed set (`tailuni`) | Jeff Hankins | 1 | [set.mm 7-May-2015 · 051a304](https://github.com/metamath/set.mm/blob/051a3042311f076ec9403066ac59ee2a242293d4/set.mm) |
| Integer tail suprema, Cauchy sequences and uniqueness of sums from subspaces meeting only at zero (`hist-limsupgle`, `caucvglem2`, `lssdisjb`) | Norman Megill, Mario Carneiro and Stefan O'Rear | 12 | [set.mm 10-Nov-2015 · 80e5dc9](https://github.com/metamath/set.mm/blob/80e5dc999a7fc9ffee6f519fb1816ee32be0d772/set.mm) |
| Orbit-stabilizer bijection on cosets, complete lattice of closed subspaces and continuous extension of a difference quotient (`hist-orbsta`, `mreclatdemo`, `hist-ftc1lem6`) | Mario Carneiro and Stefan O'Rear, using Zhi Wang’s proof of `mreclat` | 7 | [set.mm 14-Jun-2016 · fc5a647](https://github.com/metamath/set.mm/blob/fc5a6473134afc11aefd3e13ed34427929b00ad4/set.mm) |
| Explicit support in direct products, group sums, power series and linear spans (`hist-dprdfadd`, `hist-gsummulgz`, `hist-mpllsslem`, `hist-ellspd`) | Mario Carneiro and Stefan O'Rear, with expanded steps by Norman Megill | 22 | [set.mm 21-Apr-2017 · 1dd6d44](https://github.com/metamath/set.mm/blob/1dd6d4495f3599a3dac94821286432765463b78e/set.mm) |
| Uniqueness of a supremum and the domain of a sequence of dyadic square covers (`spweu`, `hist-dya2iocrfn`) | Norman Megill and Thierry Arnoux | 2 | [set.mm 27-Nov-2017 · 4c362a8](https://github.com/metamath/set.mm/blob/4c362a8ae58c7aa054ed4b841fdba970cff57441/set.mm) |
| Solvability of a square linear system on column vectors when the determinant is a unit (`lsesolex`) | Alexander van der Vekens | 1 | [set.mm 21-Feb-2019 · b978425](https://github.com/metamath/set.mm/blob/b97842546c461b79cce6d398a074c43420062439/set.mm) |
| Explicit ring isomorphism from matrices over polynomials to polynomials over matrices via coefficient matrices (`pmatcollpw1dst`, `pmattomply1coe1`, `pmattomply1rngiso`) | Alexander van der Vekens, with expanded steps by Norman Megill | 24 | [set.mm 25-Oct-2019 · 9e48eb4](https://github.com/metamath/set.mm/blob/9e48eb44b81526d21fa8643ff0af65cb7a7b85fd/set.mm) |

The proof of `pmattomply1rngiso` builds the isomorphism explicitly by collecting the coefficient matrices of a polynomial matrix. In `mreclatdemo`, Stefan O’Rear’s proof that closed subspaces form a complete lattice uses Zhi Wang’s `mreclat`. This discharges the extra hypothesis of `mreclatdemoBAD`. Both the original conditional proof and its historical comment remain in place.

### Polynomial roots, arithmetic and geometry

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| How removing a positive root changes the degree and sign variations of a real polynomial, with factorization steps for Descartes’ rule (`dscdegt`, `descartlem1par`, `dscmultstep`, `dscxfact`) | Umit Teoman Dogan | 32 | [PR 5358](https://github.com/metamath/set.mm/pull/5358) · [b172e31](https://github.com/metamath/set.mm/blob/b172e31f2f9a655b25f9021eaba14f39b41735bb/set.mm) |
| Cancellation modulo real numbers and primes, multiplicative identities and domain tests for Liouville’s function and prime Omega (`modaddcand`, `prmmulfzocand`, `fmulmuliffd`, `liourcl`, `bomrcl`) | Zhi Wang | 11 | [PR 5560](https://github.com/metamath/set.mm/pull/5560) · [f6eff48](https://github.com/metamath/set.mm/blob/f6eff48e87cecba2183a06d26bd7b4974b5f92be/set.mm) |
| Collinear points on a common ray or on opposite sides of a given point (`hlorbtwn`) | Jorge Agra | 1 | [PR 5432](https://github.com/metamath/set.mm/pull/5432) · [28f5567](https://github.com/metamath/set.mm/blob/28f5567c57af9341949c5b5a1ab7b52b4c83e972/set.mm) |
| Extending the upper endpoint of a half-open integer interval (`elfzonn0elfzo`) | Alexander van der Vekens | 1 | [PR 5005](https://github.com/metamath/set.mm/pull/5005) · [b2008c6](https://github.com/metamath/set.mm/blob/b2008c69f1cfa9a144d157a60eea248201becb24/set.mm) |

Nine proofs from the Descartes revision expand the steps for sign-change abbreviations directly. The port omits the redundant abbreviation lemmas.

### Contributor branches

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Order of vanishing, its characterization by vanishing derivatives and its behavior under differentiation (`rmulbg`, `rmul2i`, `rmulpnf`, `rmuldv`) | Thierry Arnoux, adapted by OpenAI Codex | 11 | [Dante-Broggi/set.mm · b51b214](https://github.com/Dante-Broggi/set.mm/blob/b51b2148ba9ead8951d8ad55db1cf0e938cd72f7/set.mm#L391730-L392009) · [CC0](https://github.com/Dante-Broggi/set.mm/blob/b51b2148ba9ead8951d8ad55db1cf0e938cd72f7/LICENSE) |
| Strictly increasing words, repeated letters and finiteness at fixed length over a finite alphabet (`upwordsing`, `tworepnotupword`, `upwrdfi`) | Ender Ting, adapted by OpenAI Codex | 7 | [ProgramCrafter/set.mm · 57c3fab](https://github.com/ProgramCrafter/set.mm/blob/57c3fab8d06ef8b724b6b37d6bd6d21e9cb4dee2/set.mm#L758889-L759010) · [CC0](https://github.com/ProgramCrafter/set.mm/blob/57c3fab8d06ef8b724b6b37d6bd6d21e9cb4dee2/LICENSE) |

Thierry Arnoux’s draft uses a new symbol, `rMul`. The port writes its value directly as the number of positive integers n for which all derivatives of orders below n vanish at the given point, counting the function itself as derivative zero. At a root where the derivative exists, `rmuldv` shows that the function’s order is one plus its derivative’s order, including the infinite case. The port uses no new definition or hypothesis.

Ender Ting’s `UpWord` is expanded to its defining condition on adjacent letters. The port proves `upwordisword` by class inclusion and uses the original argument for irreflexivity of `<` directly inside `tworepnotupword`.

### Products of relations and operations on classes

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Parallel products of relations, their domains and ranges, and preservation of functions and bijections (`nf-brpprod`, `nf-dmpprod`, `nf-fnpprod`, `nf-f1opprod`) | Scott Fenton, adapted with OpenAI Codex using `brpprod` as revised by Mario Carneiro | 9 | [nf.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) |
| Union, intersection and power classes described by singleton subsets (`nf-dfuni3`, `nf-dfint3`, `nf-dfpw2`) | Scott Fenton, adapted with OpenAI Codex using `SSet` and `Singletons` | 5 | [nf.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) |
| Fixed points and values of the domain, range, union and Cartesian product functions (`nf-fixexg`, `nf-fvdomfn`, `nf-fvranfn`, `nf-cupvalg`, `nf-ovcross`) | Scott Fenton, adapted with OpenAI Codex | 7 | [nf.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) |

The nf.mm ports express the operations using the existing ZFC classes and relations. They require no axioms of New Foundations.

Forematics, Metamath and mmverify.py verified all 64,309 proofs. Metamath also checked markup and mathbox independence. The additions introduce no axioms, symbols or definitions. All existing statements and proofs are unchanged.

## Public proofs of partitions, relations and polynomial decomposition

These 128 proofs build on [Forematics fa391d9](https://github.com/treeform/forematics/commit/fa391d925e655f769acbb464c4b9407e78554b4c). Counts include supporting lemmas and historical formulations of known results. The imports add no axioms, definitions or syntax. OpenAI Codex adapted the proofs to the current library. Individual statements retain the contributors’ credits.

### Polynomial decomposition and ordinals

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Decomposition into monomials over a finite set of variables (`mplcoe1filem`, `mplcoe1fi`) | Jim Kingdon and Mario Carneiro | 2 | [PR 5654](https://github.com/metamath/set.mm/pull/5654) · [iset.mm 023c668](https://github.com/metamath/set.mm/blob/023c6680fb2aa3243d465883912119bc434e372e/iset.mm#L186433-L186571) |
| Restricting a sum to a finite set containing its support (`gsumresfsupp`) | Mario Carneiro, Alexander van der Vekens and Jim Kingdon, with a new proof by OpenAI Codex | 1 | [iset.mm cfc51d0](https://github.com/metamath/set.mm/blob/cfc51d0352f4c61dfd2ce8cbbe2d0820c900b2b6/iset.mm#L169226-L169242) |
| Intersection of a nonempty class of ordinals (`onintrab2im`) | Jim Kingdon | 1 | [iset.mm cfc51d0](https://github.com/metamath/set.mm/blob/cfc51d0352f4c61dfd2ce8cbbe2d0820c900b2b6/iset.mm) |

In `mplcoe1fi` the sum ranges over every exponent vector, including those with zero coefficient. The port uses classical logic for decidable equality and `gsumresfsupp` to restrict the sum to finitely many terms. The latter proof uses `suppss` and `gsumres`, so it can omit the source hypotheses about decidability and containment of the finite set in the domain.

### Relations and disjoint unions

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Parallel products of relations via projections, their cosets, and intersections via diagonal pairs (`brpprodfv`, `ecpprodid`, `ecpprod4`, `brinpprod`) | Peter Mazsa, adapted by OpenAI Codex with expanded steps by Norman Megill, Benoit Jubin and Mario Carneiro | 17 | [mazsa/set.mm · ef2cb59](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/set.mm#L554891-L555132) · [CC0](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/LICENSE) |
| Singleton images of relations, including converse, domain, range, preservation of functions and sethood (`nf-brsi`, `nf-cnvsi`, `nf-dmsi`, `nf-rnsi`, `nf-funsi`, `nf-siexg`) | Scott Fenton, adapted with OpenAI Codex using the singleton function and its converse | 11 | [nf.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) |
| Rosser’s operation on families of disjoint unions, including associativity, commutativity, identity and sethood (`nf-eladdc`, `nf-addcass`, `nf-addccom`, `nf-addcid1`, `nf-addcexg`) | Scott Fenton, adapted with OpenAI Codex by expanding `df-addc` as a class abstraction | 8 | [nf.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) |

Peter Mazsa’s proofs use the same parallel and tail Cartesian products as Scott Fenton’s `pprod` and `(x)`. The port uses Fenton’s notation and places the proofs in his mathbox. For example, `brinpprod` shows that testing whether both relations connect A to B is equivalent to testing their parallel product on the pairs (A, A) and (B, B).

The singleton-image and disjoint-union results use the existing set-theoretic definitions in Forematics. They require no axioms of New Foundations.

### Historical formulations and pull requests

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Compositions of operator abstractions, subspace topologies, product bases and cluster points (`subtop`, `txbas2`, `hist-supnfcls`) | Frédéric Liné, Jeff Madsen, Mario Carneiro and Jeff Hankins, with revisions by David Abernethy and expanded steps by Norman Megill and the set.mm contributors | 10 | [set.mm 4-Jun-2015 · bac2fc8](https://github.com/metamath/set.mm/blob/bac2fc882813a8492909bfd49c5ee8641ade117b/set.mm) |
| Bijection between finitely supported indicator functions and finite subsets (`hist-pwfi2f1o`, `hist-pwfi2en`) | Stefan O'Rear, with expanded steps by Norman Megill | 3 | [set.mm 31-Oct-2017 · 51a4aca](https://github.com/metamath/set.mm/blob/51a4aca27df659a349609ccb87d02fe721a623fa/set.mm) |
| A word of prime length fixed by a nontrivial cyclic shift is constant (`hist-cshwshashlem2`) | Alexander van der Vekens | 1 | [set.mm 27-Oct-2018 · 55cf4fb](https://github.com/metamath/set.mm/blob/55cf4fb9d9ccc7d881064c98702cb648eb38b475/set.mm) |
| Euler’s bijection between partitions into odd and distinct parts, finite relations and homomorphisms into the real field (`hist-eulerpartlemn`, `hist-fpwrelmapffs`, `hist-rrhre`) | Thierry Arnoux and Mario Carneiro, with expanded steps by Stefan O’Rear, Frédéric Liné and Norman Megill | 24 | [set.mm 13-Jun-2019 · e67c4d8](https://github.com/metamath/set.mm/blob/e67c4d828163f9f324075bb1f33ebf293c623cf2/set.mm) |
| Successor step for the series in Cantor normal form using explicit support (`hist-cantnfsuc`) | Mario Carneiro | 1 | [set.mm 19-Jun-2019 · e722ae0](https://github.com/metamath/set.mm/blob/e722ae0c4e67577b86a13b7f2108759e7b907afe/set.mm) |
| Suprema in the reverse order applied to the four-square induction, ideals, separation of closed sets and distance estimates (`hist-4sqlem18`, `hist-ig1peu`, `hist-metnrmlem3`, `hist-minveclem2`) | Mario Carneiro, Norman Megill, Stefan O'Rear, Scott Fenton, Thierry Arnoux and Jeff Hankins, with revisions by Alexander van der Vekens | 26 | [set.mm 1-Oct-2019 · 91640f4](https://github.com/metamath/set.mm/blob/91640f4b968475d83bd883d52d962a492710f4da/set.mm) |
| Explicit coefficient matrices for the characteristic polynomial and the Cayley–Hamilton argument (`pmat2matp`, `hist-chcoeffeq`, `hist-cayhamlem4`) | Alexander van der Vekens | 12 | [set.mm 26-Nov-2019 · e910c1e](https://github.com/metamath/set.mm/blob/e910c1e777e86b6beed2505eb3695ab3e46920aa/set.mm) |
| Inverse transformation on constant polynomial matrices via their constant coefficients (`hist-m2cpminv`) | Alexander van der Vekens, with expanded steps by Frédéric Liné | 1 | [set.mm 30-Nov-2019 · 92e5c44](https://github.com/metamath/set.mm/blob/92e5c4433ce39935762a3b3bc1dce6987532e159/set.mm) |
| Instantiating the induction hypothesis for surreal negation, birthdays and order reversal (`hist-negsproplem1`) | Scott Fenton | 1 | [PR 4630](https://github.com/metamath/set.mm/pull/4630) · [75ee978](https://github.com/metamath/set.mm/blob/75ee9788ffadc6d083ca5fe24042e67956a2c496/set.mm) |
| Inequality of class abstractions and inference under eight restricted universal quantifiers (`nabbi`, `8ralbii`, `ralimd8v`) | Alexander van der Vekens, Wolf Lammen and Scott Fenton | 3 | [PR 4694](https://github.com/metamath/set.mm/pull/4694) · [c5f30cc](https://github.com/metamath/set.mm/blob/c5f30cc36f5453492be3e35f73728c6ad1f24878/set.mm) |
| Addition from given remainders, multiplicative identities and bounds on differences between nearby multiples (`modaddvald`, `fmulralspecd`, `adjacentstripd`) | Zhi Wang | 6 | [PR 5560](https://github.com/metamath/set.mm/pull/5560) · [f6eff48](https://github.com/metamath/set.mm/blob/f6eff48e87cecba2183a06d26bd7b4974b5f92be/set.mm) |

The historical partition lemmas use explicit finite support in Euler’s bijection. The Cayley–Hamilton lemmas use the coefficient matrices of the characteristic polynomial. The `hist-` prefix distinguishes earlier formulations where a label was already in use.

Nim Forematics verified all 66,261 proofs with `./forematics mm/set.mm`.
A second Nim Forematics run verified all 128 additions together with their prerequisites in a 10,757-proof extract. The extract contained the seven ZFC axioms, first-order logic, syntax and definitions. It omitted all 12 additional assumptions.

## Public proofs of finite sums, closure and incomparability

These 109 proofs build on [Forematics 8eb4ec1](https://github.com/treeform/forematics/commit/8eb4ec10fe40868be8f3043b5cdfbe17621bacdb). OpenAI Codex adapted 108 public proofs and supplied one new proof connecting two descriptions of a sum. Counts include supporting lemmas and historical formulations of known results. The additions use existing axioms, definitions and syntax. Individual statements retain the contributors’ credits.

### Group sums and finite support

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Sums over integer intervals, including empty intervals, submonoid closure, homomorphisms, removing the last term and shifting indices (`gsumfzval`, `gsumfzcl`, `gsumfzsubmcl`, `gsumfzmhm`, `gsumfzmhm2`, `gsumsplit0`, `gsumfzshift`) | Jim Kingdon, Mario Carneiro and Alexander van der Vekens | 7 | [iset.mm cfc51d0](https://github.com/metamath/set.mm/blob/cfc51d0352f4c61dfd2ce8cbbe2d0820c900b2b6/iset.mm#L160909-L168404) |
| Enumerating a finite set, splitting off a summand for induction and closure in a submonoid (`gsumvalfi`, `gsump1`, `gsumsubmclfi`) | Jim Kingdon, Mario Carneiro and Alexander van der Vekens | 3 | [iset.mm cfc51d0](https://github.com/metamath/set.mm/blob/cfc51d0352f4c61dfd2ce8cbbe2d0820c900b2b6/iset.mm#L168432-L169380) |
| Existence and uniqueness of the sum over a finite subset containing the support (`gsumfsuppmolem`, `gsumfsuppmo`, `gsumfsuppeu`) | Jim Kingdon | 3 | [PR 5648](https://github.com/metamath/set.mm/pull/5648) · [iset.mm cfc51d0](https://github.com/metamath/set.mm/blob/cfc51d0352f4c61dfd2ce8cbbe2d0820c900b2b6/iset.mm#L168877-L168960) |
| Agreement with the finite-support characterization in `df-gsumfsupp` (`gsumfsuppval`) | Jim Kingdon’s definition, with a new proof by OpenAI Codex | 1 | [iset.mm cfc51d0](https://github.com/metamath/set.mm/blob/cfc51d0352f4c61dfd2ce8cbbe2d0820c900b2b6/iset.mm#L168854-L168857) |

The ports use Forematics’ `gsum` on the respective domains of the interval sum `gzsum` and the finite sum `gfsum` in `iset.mm`. For example, `gsumsplit0` allows the remaining interval to be empty. In the uniqueness proof, `unfid` gives finiteness of a union without a separate decidability hypothesis.

For a finitely supported function into a commutative monoid, `gsumfsuppval` proves that the existing sum equals the unique value obtained by restricting the function to a finite subset of its domain containing the support. It combines `gsumfsuppeu` with the previous batch’s `gsumresfsupp`.

### Relations and closure

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Irreflexivity, negative transitivity and the conditions under which incomparability is an equivalence relation (`refrelincomparel`, `dfnegtrrel4`, `eqvincomparel`, `eqvincomparelb2`, `dfcomplrel5`) | Peter Mazsa, adapted by OpenAI Codex with expanded steps by Rodolfo Medina, Andrew Salmon and Scott Fenton | 22 | [mazsa/set.mm · ef2cb59](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/set.mm#L557333-L559179) · [Completeness](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/set.mm#L560750-L560770) · [CC0](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/LICENSE) |
| Closure of a set under a relation, including induction and the fixed-point equation (`nf-clos1induct`, `nf-clos1is`, `nf-clos1baseima`) | Scott Fenton, adapted with OpenAI Codex using an explicit intersection of closed supersets and set variables for successors | 11 | [nf.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) |
| Complements of intersections and the NAND test for membership (`nf-elning`, `nf-nincom`, `nf-nincompl`) | Scott Fenton, adapted with OpenAI Codex using difference from the universal class | 6 | [nf.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) |

Peter Mazsa’s draft introduces separate notation for several properties of relations. These proofs express each property using existing operations such as intersection, complement and converse. In `eqvincomparel`, two elements are incomparable if neither precedes the other. When the original relation is a set, is irreflexive and has a transitive complement, incomparability is an equivalence relation. No asymmetry assumption is needed.

Scott Fenton’s closure construction here takes the intersection of all closed supersets of the starting set. The proofs of `nf-clos1conn` and `nf-clos1basesuc` use set variables for the successors. The ports require no axioms of New Foundations.

### Earlier editions and pull requests

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Well-ordering and choice, finite subsets of unions of chains and a supremum for real connectedness (`aceq8`, `hist-finsschain`, `reconnlem3`) | Mario Carneiro, Jeff Hankins and Frédéric Liné, with expanded steps by Paul Chapman and the set.mm contributors | 6 | [set.mm 7-May-2015 · 83b32d3](https://github.com/metamath/set.mm/blob/83b32d3d61db449c2369acdf105d835ac3008d34/set.mm) |
| Closure and the induction step for a factorial limit (`faclimlem7`, `faclimlem9`) | Scott Fenton | 2 | [set.mm 7-Dec-2017 · 768abed](https://github.com/metamath/set.mm/blob/768abedf9a5d5cee7dbc8229d47ed0bcbbba572d/set.mm) |
| Permutation signs and finite support in the two-by-two Leibniz formula (`hist-m2detleiblem2`, `hist-m2detleiblem6`) | Alexander van der Vekens | 2 | [set.mm 23-Dec-2018 · 87dfedc](https://github.com/metamath/set.mm/blob/87dfedc24bf0df895dafdd5e27b7d5c67a0ebf28/set.mm) |
| Extending a coefficient function to obtain a zero linear combination (`lindslinindimp1lem3`) | Alexander van der Vekens | 1 | [set.mm 3-May-2019 · ad1f204](https://github.com/metamath/set.mm/blob/ad1f2040a37deff6fa699867a288e803a366ba9b/set.mm) |
| Double sums and products of sums with explicit finite support, extracting a summand and a left-module counterexample (`hist-gsumxp`, `hist-gsumdixp`, `hist-ldepsnlinc`) | Mario Carneiro, Alexander van der Vekens and Thierry Arnoux, with expanded steps by Norman Megill | 7 | [set.mm 5-Jul-2019 · 916efac](https://github.com/metamath/set.mm/blob/916efacadbc09f172e541055f4d5cf9cdd9bdf49/set.mm) |
| Existence and uniqueness of the nearest vector via reversed suprema, uniform eventual bounds and translated partitions (`hist-minveclem7`, `hist-fourierdlem31`, `hist-fourierdlem42`) | Mario Carneiro and Glauco Siliprandi, with expanded steps by Benoît Jubin, Norman Megill and Jeff Hankins | 12 | [set.mm 9-Mar-2020 · 4e19749](https://github.com/metamath/set.mm/blob/4e197497ab41446a4e4398e6a7124f91c02aa4f9/set.mm) |
| Surreal multiplication by induction on natural sums of eight birthdays (`hist-mulsproplem1`–`hist-mulsproplem5`) | Scott Fenton | 5 | [PR 4694](https://github.com/metamath/set.mm/pull/4694) · [b3c65d0](https://github.com/metamath/set.mm/blob/b3c65d0548fbff5e026b265be2cc4349b5549831/set.mm) |
| Possible values of the greatest common divisor of an integer and three (`gcd3`) | Alexander van der Vekens | 1 | [PR 5597](https://github.com/metamath/set.mm/pull/5597) · [34ca3c3](https://github.com/metamath/set.mm/blob/34ca3c3ca247802cf7d2839caf8daa3220a8fce2/set.mm) |
| Sumsets as images of Cartesian products, principal left ideals and sums of ideals (`elgrpsumset`, `sumsetsnpridl`, `sumsetidllsp`) | Thierry Arnoux | 9 | [PR 3787](https://github.com/metamath/set.mm/pull/3787) · [f8dc027](https://github.com/metamath/set.mm/blob/f8dc027b8ffc9ec99183dc41524c626dec8f06ad/set.mm) |
| Exercises on equivalence, inclusions of unions and intersections, and real inequalities (`3binotan1i`, `inssinun1i`, `le2subge0i`) | Owen Orger, with OpenAI Codex | 11 | [PR 5609](https://github.com/metamath/set.mm/pull/5609) · [c616fa0](https://github.com/metamath/set.mm/blob/c616fa0a11ba9e163ef56b8e3f800553ce507abf/set.mm) |

The historical proof `hist-minveclem7` gives an alternative derivation of the nearest-vector result `minvec`. It expresses the infimum of the distances as a supremum in the reverse order and makes the hypotheses about the topology, metric and range explicit.

Nim Forematics verified all 66,370 proofs with `./forematics mm/set.mm`.
A second Nim Forematics run verified all 109 additions together with their prerequisites in a 9,549-proof extract. The extract contained the seven ZFC axioms, first-order logic, syntax and definitions. It omitted all 12 additional assumptions.

## Public proofs of disjoint unions, countability and closed walks

These 142 proofs build on [Forematics 7139e57](https://github.com/treeform/forematics/commit/7139e57299c9b16bf3e89a9db8e68d3b6ceb7420). OpenAI Codex adapted 139 public proofs and proved three statements proposed in the comments of `iset.mm`. Counts include supporting lemmas and historical formulations of known results. The additions use existing axioms, definitions and syntax.

### Functions on disjoint unions and countable sets

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Functions and relations defined by cases, left and right evaluation, injectivity and dominance of disjoint unions (`djucasefun`, `djucasedm`, `djucasef1`, `djucaseinl`, `djudom`) | Benoît Jubin and Jim Kingdon, using Mario Carneiro and Benoît Jubin’s construction | 9 | [iset.mm cfc51d0](https://github.com/metamath/set.mm/blob/cfc51d0352f4c61dfd2ce8cbbe2d0820c900b2b6/iset.mm#L74003-L74171) |
| Function, domain and injectivity laws with the two injections restricted to the respective domains (`djufun`, `djudm`, `djuinj`) | Benoît Jubin, using Mario Carneiro and Benoît Jubin’s construction | 3 | [iset.mm cfc51d0](https://github.com/metamath/set.mm/blob/cfc51d0352f4c61dfd2ce8cbbe2d0820c900b2b6/iset.mm#L74374-L74431) |
| Equality of the two constructions and the range of each (`djucasern`, `djudcase`, `djudrn`) | Statements from Benoît Jubin and Mario Carneiro, new proofs by OpenAI Codex | 3 | [iset.mm cfc51d0](https://github.com/metamath/set.mm/blob/cfc51d0352f4c61dfd2ce8cbbe2d0820c900b2b6/iset.mm#L74033-L74036) · [iset.mm cfc51d0](https://github.com/metamath/set.mm/blob/cfc51d0352f4c61dfd2ce8cbbe2d0820c900b2b6/iset.mm#L74376-L74407) |
| An explicit bijection after adding a point to omega, and injections after removing a point or a finite subset (`omp1eomlem`, `omp1eom`, `difinfsnlem`, `difinfsn`, `difinfinf`, `inffinp1`) | Jim Kingdon | 6 | [iset.mm cfc51d0](https://github.com/metamath/set.mm/blob/cfc51d0352f4c61dfd2ce8cbbe2d0820c900b2b6/iset.mm#L74172-L74371) · [iset.mm cfc51d0](https://github.com/metamath/set.mm/blob/cfc51d0352f4c61dfd2ce8cbbe2d0820c900b2b6/iset.mm#L156164-L156190) |
| Characterizing countability by a surjection from a subset of omega (`ctsslemn0`, `ctsscl`, `ctsslemr`, `ctss`) | Jim Kingdon, with expanded steps by Jeff Madsen and Benoît Jubin | 4 | [iset.mm cfc51d0](https://github.com/metamath/set.mm/blob/cfc51d0352f4c61dfd2ce8cbbe2d0820c900b2b6/iset.mm#L74509-L74672) |
| Choosing enumerations, countable unions and subsets of the natural numbers (`omctfn`, `omiunct`, `ssomct`, `ssnnctlemct`, `ssnnct`) | Jim Kingdon | 5 | [iset.mm cfc51d0](https://github.com/metamath/set.mm/blob/cfc51d0352f4c61dfd2ce8cbbe2d0820c900b2b6/iset.mm#L156465-L156564) |

The port expands `df-case` and `df-djud` using the existing left and right injections. The theorem `djudcase` proves that restricting the injections before composition gives the same relation. In both forms the range is exactly the union of the original ranges.

In `difinfinf` the proof starts with an injection from omega. In `ctss` the extra point in the target allows an enumeration even when the original set is empty. Classical excluded middle discharges the source’s decidability hypotheses. The proof of `omctfn` uses `ac6s2` to choose a sequence of enumerations. The proof of `ssnnctlemct` uses the existing recursion on omega via `om2uzf1oi`.

### Relations and ordered pairs

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Irreflexive, asymmetric and negatively transitive relations, preorders, fixed points and incomparability (`dfirrefrels7`, `elnegtrrelsrel`, `elpreospreo`, `dffix4`, `incompareltovvdif`) | Peter Mazsa, adapted by OpenAI Codex | 15 | [mazsa/set.mm · ef2cb59](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/set.mm#L556770-L558681) · [CC0](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/LICENSE) |
| Union within a relation’s domain and range, the empty domain quotient, and common targets under a parallel product (`uniinxpdmrn`, `dmcnvepressn0qs`, `ss1cosscnvpp`) | Peter Mazsa, adapted by OpenAI Codex with expanded steps by Richard Penner | 3 | [mazsa/set.mm · ef2cb59](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/set.mm#L552775-L552818) · [Quotient](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/set.mm#L555811-L555819) · [Parallel product](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/set.mm#L556296-L556321) · [CC0](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/LICENSE) |
| Reversal of ordered pairs, its graph and inverse, bijections between relations and their converses, and the second projection (`nf-dfswap4`, `nf-elswap`, `nf-brswap`, `nf-cnvswap`, `nf-swapf1o`, `nf-swapres`, `nf-df2nd2`) | Scott Fenton, adapted with OpenAI Codex using the class of ordered pairs as the domain | 7 | [nf.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) |
| Preimages of ordered pairs and the converse of a class as its image under reversal (`nf-brswap2`, `nf-dfcnv2`) | set.mm contributors, adapted with OpenAI Codex using an explicit reversal map | 2 | [nf.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) |

The proofs expand the source’s names for classes of relations using existing restricted class abstractions. For example, `dfirrefrels7` shows that to test a relation for irreflexivity it suffices to look for loops at points of its domain. The proof of `dffix4` uses Scott Fenton’s existing `Fix` notation in his mathbox. The proof of `ss1cosscnvpp` writes the parallel product using the two projections to keep the mathboxes independent.

In the ports from `nf.mm` the reversal map is a bijection on the class of ordered pairs. Its restriction maps a relation bijectively onto its converse. These statements require no axioms of New Foundations.

### Pull requests

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Infimum of sizes of members of a class, including invariance under removing positive infinity (`undiscolminxr`, `undiscolminmpi`), generalized by omitting unused coloring hypotheses | Ender Ting | 2 | [PR 5196](https://github.com/metamath/set.mm/pull/5196) · [3d06ffb](https://github.com/metamath/set.mm/blob/3d06ffbf31763ed073a682ff45561f7a4d02c7d4/set.mm) |
| Reducing an equivalence with a conjunction and commuting quantifiers in a substitution proof (`wl-bian2bi`, `sballem`) | Wolf Lammen and Norman Megill, with revisions by Wolf Lammen and Steven Nguyen | 2 | [PR 5581](https://github.com/metamath/set.mm/pull/5581) · [9daaada](https://github.com/metamath/set.mm/blob/9daaadad687800554c5534bb475f28a50fa94f96/set.mm) |
| A quantified witness when no instance satisfies a predicate (`nexmolem`) | Wolf Lammen | 1 | [PR 5319](https://github.com/metamath/set.mm/pull/5319) · [0004d2f](https://github.com/metamath/set.mm/blob/0004d2f8c8d4411b8497703ddab99943770ed727/set.mm) |
| Morley side identity for either nontrivial cube root of unity (`hist-morlemeqd`) | Jorge Agra | 1 | [PR 5566](https://github.com/metamath/set.mm/pull/5566) · [87031a1](https://github.com/metamath/set.mm/blob/87031a1ff8cbeea1ab7c762810fe15a93c6fa662/set.mm) |
| Multiplication identities, bounds on quotients, divisibility and the odd completion of Liouville’s function (`fmulassd`, `fldiv2boundsd`, `prmgt3mulned`, `liouodd23valsd`) | Zhi Wang | 23 | [PR 5560](https://github.com/metamath/set.mm/pull/5560) · [2b857b3](https://github.com/metamath/set.mm/blob/2b857b375741305241151385c0fcc6d9c9933a8e/set.mm) |
| Exercises on unions, intersections, arithmetic closure and distributivity (`uneq12ineqi`, `elssinuni`, `nn0addmulcl2i`, `2adddirevd`) | Owen Orger, with OpenAI Codex | 9 | [PR 5609](https://github.com/metamath/set.mm/pull/5609) · [c616fa0](https://github.com/metamath/set.mm/blob/c616fa0a11ba9e163ef56b8e3f800553ce507abf/set.mm) |

The two proofs from PR 5196 apply to arbitrary classes after removing six unused coloring hypotheses. The side identity `hist-morlemeqd` allows either nontrivial cube root of unity.

### Earlier editions of set.mm

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Complement of a closed real interval (`cdrci`) | Frédéric Liné | 1 | [set.mm 27-Feb-2013 · 3f525b0](https://github.com/metamath/set.mm/blob/3f525b0bc2545b05adbb8258ef72ea4c4daf21d1/set.mm) |
| The symmetric group operation and the family of all finite intersections (`symgoprab`, `abfi`, `ficli`) | Frédéric Liné and Paul Chapman | 5 | [set.mm 28-Nov-2013 · e0d904b](https://github.com/metamath/set.mm/blob/e0d904b5ced34c145c3ff32906b551a9ea417620/set.mm) |
| Finiteness of a set indexed by a finite set with at most one value per index (`firnfi`) | Jeff Madsen | 1 | [set.mm 28-Feb-2014 · 94dc3ad](https://github.com/metamath/set.mm/blob/94dc3ad674701f48bf4d40e21a7c2a3311ed7d6e/set.mm) |
| Exponential series terms and the complex exponential on the unit circle (`hist-eftval`, `eft0vali`, `efielcirc`) | Paul Chapman, with expanded steps by the set.mm contributors | 4 | [set.mm 30-May-2014 · c14cf57](https://github.com/metamath/set.mm/blob/c14cf57905a8b1f909f58e7fab3281bff808b9a9/set.mm) |
| Measurability under almost-everywhere equality, cardinal bounds and the intersection of Tarski classes (`mbfeq`, `tarax3d4`, `inttar1`) | Frédéric Liné and Mario Carneiro, with expanded steps by Norman Megill and Andrew Salmon | 5 | [set.mm 20-Aug-2014 · d9e30ee](https://github.com/metamath/set.mm/blob/d9e30ee54e2cf2387cf0cf9c5d87b8e3cf5d5eaf/set.mm) |
| Transferring universal quantification to the image of a subset (`raleqfn`) | Jeff Madsen, with expanded steps by Mario Carneiro | 1 | [set.mm 30-Nov-2014 · e2363e0](https://github.com/metamath/set.mm/blob/e2363e04ce6bf979ad984304624e9b77c5f36c85/set.mm) |
| Parity in base four, change of codomain for continuous functions, left cancellation and discrete topology (`dec2dvds3`, `cncffvrn`, `njtlc`, `dtopcl`) | Mario Carneiro, Frédéric Liné and Paul Chapman | 5 | [set.mm 28-Feb-2015 · b960c05](https://github.com/metamath/set.mm/blob/b960c05c4477f6cc689a98189bd18f01d71ce1c3/set.mm) |
| Functions on two elements and the unique line through two distinct points in an incidence geometry (`repfuntw`, `efp2`) | Frédéric Liné, with expanded steps by Norman Megill | 2 | [set.mm 2-Nov-2015 · d9b75ab](https://github.com/metamath/set.mm/blob/d9b75ab10693d6e132ece351deeff7a0adc53041/set.mm) |
| Embedding the reals in sequences of rationals (`hist-rpnnen1`) | Mario Carneiro | 1 | [set.mm 28-Dec-2020 · 30ec865](https://github.com/metamath/set.mm/blob/30ec86509ddc2e00968523025c26fa3d8f307896/set.mm) |
| Extending a closed walk by traversing an edge in both directions (`numclwwlkovf2ex`) | Alexander van der Vekens, with expanded steps by Mario Carneiro, Stefan O’Rear and Jim Kingdon | 1 | [set.mm 8-Jan-2022 · 4e32cf8](https://github.com/metamath/set.mm/blob/4e32cf84fb0c52a22059e9eecf85e8cc6cf4af08/set.mm) |
| Splitting a closed walk into a shorter closed walk and a final excursion to a neighbor, using substrings (`hist-extwwlkfab`, `numclwlk1lem2f1o`) | Alexander van der Vekens, with expanded steps by Glauco Siliprandi | 8 | [set.mm 10-Jul-2022 · 106719d](https://github.com/metamath/set.mm/blob/106719dc8e237bea87877e1a6413352bbf778585/set.mm) |
| Counting one-edge extensions and encoding closed walks by substrings (`hist-wwlksnexthasheq`, `hist-clwlknf1oclwwlkn`) | Alexander van der Vekens, with expanded steps by Norman Megill | 4 | [set.mm 10-Oct-2022 · 22c5236](https://github.com/metamath/set.mm/blob/22c5236a21f0f1a6e6bd2b0ffd6e4fb9cb9f2a7b/set.mm) |
| Carrying the cross term in multiplication of decimal numerals (`hist-decpmul`) | Steven Nguyen | 1 | [set.mm 8-Jan-2023 · ea0e468](https://github.com/metamath/set.mm/blob/ea0e4681446abcc1a870dd697fc2c67c40034f0c/set.mm) |
| Transferring nonfreeness under distinct-variable conditions (`dvelimfw`, `dvelimdfw`, `dvelimnfw`) | Gino Giotto | 3 | [set.mm 14-Jan-2024 · fac4d62](https://github.com/metamath/set.mm/blob/fac4d62d1656ffc24f6243b00da83fe71de237a0/set.mm) |
| Reading components of product structures and bounding a fifth power of a binary logarithm using 3/2 (`hist-prdsvallem`, `hist-3lexlogpow5ineq2`) | metakunt and Mario Carneiro, with revisions by Thierry Arnoux | 3 | [set.mm 10-Jul-2024 · d5e19de](https://github.com/metamath/set.mm/blob/d5e19de6f4e3c36a240370e7e0b33292947dd8e7/set.mm) |
| The degree of a finite tower of quadratic field extensions is a power of two (`hist-fldext2chn`) | Thierry Arnoux | 1 | [set.mm 9-Oct-2025 · 1d1df35](https://github.com/metamath/set.mm/blob/1d1df35660fbd2956f8516c8fab50edd6c538181/set.mm) |
| The zero-dimensional simplex with coordinates numbered from one (`hist-k0004val0`) | Richard Penner | 1 | [set.mm 10-Jul-2026 · 629288a](https://github.com/metamath/set.mm/blob/629288adebd1ef5617b74cc52df4ea322fd4bb2b/set.mm) |

The historical real-number embedding `hist-rpnnen1` uses the earlier approximation lemmas already in Forematics. The closed-walk proofs split walks into substrings and construct bijections to count them. Gino Giotto’s nonfreeness proofs use distinct-variable conditions on the auxiliary variables and avoid `ax-13`.

Nim Forematics verified all 66,512 proofs with `./forematics mm/set.mm`.
A second Nim Forematics run verified all 142 additions together with their prerequisites in a 10,850-proof extract. The extract contained the seven ZFC axioms, first-order logic, syntax and definitions. It omitted all 12 additional assumptions.

## Public proofs of enumeration, splitting fields and arithmetic

These 131 proofs build on [Forematics a65a7e1](https://github.com/treeform/forematics/commit/a65a7e11616f1e117d9073f8bd4b398a4f5c040b). Counts include supporting lemmas and historical formulations of known results. OpenAI Codex adapted the proofs to the existing axioms, definitions and syntax. Each statement retains its source credit.

### Finite and countably infinite sets

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Finiteness of classes of ordered pairs, enumeration by a finite ordinal and the two possible sizes of an unordered pair (`opabfi`, `fienum`, `pr1or2`) | Jim Kingdon | 3 | [iset.mm cfc51d0](https://github.com/metamath/set.mm/blob/cfc51d0352f4c61dfd2ce8cbbe2d0820c900b2b6/iset.mm#L71664-L71686) · [iset.mm cfc51d0](https://github.com/metamath/set.mm/blob/cfc51d0352f4c61dfd2ce8cbbe2d0820c900b2b6/iset.mm#L71922-L72040) · [iset.mm cfc51d0](https://github.com/metamath/set.mm/blob/cfc51d0352f4c61dfd2ce8cbbe2d0820c900b2b6/iset.mm#L76098-L76106) |
| Order on an enumeration of integers and the size of a set equinumerous with a finite ordinal (`om2uzled`, `hashennn`) | Jim Kingdon | 2 | [iset.mm cfc51d0](https://github.com/metamath/set.mm/blob/cfc51d0352f4c61dfd2ce8cbbe2d0820c900b2b6/iset.mm#L113153-L113169) · [iset.mm cfc51d0](https://github.com/metamath/set.mm/blob/cfc51d0352f4c61dfd2ce8cbbe2d0820c900b2b6/iset.mm#L119181-L119204) |
| Removing repeated entries from an enumeration to construct a bijection (`ennnfonelemj0` through `ennnfone`) | Jim Kingdon, with expanded steps by Jeff Madsen and Benoît Jubin | 24 | [iset.mm cfc51d0](https://github.com/metamath/set.mm/blob/cfc51d0352f4c61dfd2ce8cbbe2d0820c900b2b6/iset.mm#L155314-L156080) |
| Countable infinity in terms of images of finite initial segments and injections from omega (`ctinfomlemom`, `ctinfom`, `ctinf`) | Jim Kingdon, with expanded steps by Jeff Madsen and Benoît Jubin | 3 | [iset.mm cfc51d0](https://github.com/metamath/set.mm/blob/cfc51d0352f4c61dfd2ce8cbbe2d0820c900b2b6/iset.mm#L156081-L156216) |

The proof of `ennnfone` scans a surjection from the nonnegative integers. It appends a value to a finite list only the first time it occurs. If every finite initial segment misses some value, the lists grow without bound. Their union is a bijection from omega onto the target. The proof of `ctinf` uses `inffinp1` from the preceding batch to establish this condition when omega injects into the target.

The ports use classical excluded middle for decidable equality. They omit unused hypotheses from 17 supporting lemmas. The integer enumeration uses Forematics’ recursion restricted to omega. The port of `frec2uzled` uses an integer starting point as a standing hypothesis, and the proof of `hashennn` uses `hashgval`. The proofs of `opabfi` and the reverse implication of `fienum` use `ssfi` and `fofi`.

### Splitting fields, arithmetic and logic

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Permutations fixing fields generated by symmetric polynomials, extending embeddings to splitting fields and excluding transported roots from radical towers (`splyfracfldfix`, `rhmextminplyroots`, `rhmextsplpolynoroot`) | Beckett Kaplinski, with OpenAI Codex | 7 | [PR 5643](https://github.com/metamath/set.mm/pull/5643) · [a65b6ca](https://github.com/metamath/set.mm/blob/a65b6caf455a9f02bda6aa9d7609de26c3260848/set.mm) |
| Implication under two nested quantified substitutions (`sbi1lem`) | Wolf Lammen, from a proof by Steven Nguyen | 1 | [PR 5319](https://github.com/metamath/set.mm/pull/5319) · [93d90b8](https://github.com/metamath/set.mm/blob/93d90b8e7ab1f581cc4248e9083cef45e517994f/set.mm) |
| Negation and values at minus one for two extensions of Liouville’s function (`lioumodmulnegd`, `liouoddm1d`) | Zhi Wang | 3 | [PR 5560](https://github.com/metamath/set.mm/pull/5560) · [7524c22](https://github.com/metamath/set.mm/blob/7524c22caefc7333ea76c873daa2b3c3b69d8b56/set.mm) |
| Bounds on floors of real quotients, reduction modulo a positive real and periodicity of the odd completion (`fldiv2bndd`, `modp1m1d`, `liouoddsubpd`) | Zhi Wang | 6 | [PR 5560](https://github.com/metamath/set.mm/pull/5560) · [615bb6d](https://github.com/metamath/set.mm/blob/615bb6dccd48f48283261fd8a851406ac912b45b/set.mm) |
| Canonical residues, products of congruent integers and scaling pairs with equal Liouville values (`fzomodcand`, `lioumodmulcongd`, `lioupairmulrexd`) | Zhi Wang | 10 | [PR 5560](https://github.com/metamath/set.mm/pull/5560) · [43e59a0](https://github.com/metamath/set.mm/blob/43e59a024a04c33b017d1265fb463f34eab92d7b/set.mm) |
| Substitution and specialization of a multiplication identity on an initial interval (`fmuleq2`, `fmulinspecd`) | Zhi Wang | 2 | [PR 5560](https://github.com/metamath/set.mm/pull/5560) · [59f4fb0](https://github.com/metamath/set.mm/blob/59f4fb0f433d91c72b861d0091984a79a890b30f/set.mm) |
| Exercises on implication chains, subclass inclusion and translation of a real inequality (`3syladantri`, `sstrun2i`, `leadd12i`) | Owen Orger, with OpenAI Codex | 7 | [PR 5609](https://github.com/metamath/set.mm/pull/5609) · [f3808cf](https://github.com/metamath/set.mm/blob/f3808cfe4a7f94525e9fe8c04a95231e8bfb0fc6/set.mm) |

The seven proofs from PR 5643 supplement the earlier Abel–Ruffini import. In particular, `rhmextsplpolynoroot` excludes a transported root from a radical tower under explicit splitting and permutation hypotheses on at least five indexed roots.

### Relative complements and singleton families

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Relative complements in the product of the domain and range, including when the symmetric part is recovered (`irrefimrefrel2`, `cnvssdmrndif`, `dmrndifsscnv`, `dmrndifvvdifincnv`) | Peter Mazsa, adapted by OpenAI Codex | 7 | [mazsa/set.mm · ef2cb59](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/set.mm#L556804-L556810) · [Irreflexivity](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/set.mm#L557340-L557459) · [Relative complements](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/set.mm#L558129-L558334) · [CC0](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/LICENSE) |
| Membership tests for three classes of relations and transitivity of the symmetric part of a singleton restriction (`elirrefrels2`, `elasymrels4`, `elnegtrrels2`, `trrelressnincnv`) | Peter Mazsa, adapted by OpenAI Codex | 6 | [mazsa/set.mm · ef2cb59](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/set.mm#L557473-L557506) · [Asymmetry](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/set.mm#L558182-L558211) · [Transitivity](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/set.mm#L558590-L558644) · [CC0](https://github.com/mazsa/set.mm/blob/ef2cb596ab60f42b3e506c54cdb3bae446970046/LICENSE) |
| Definite description by double union and singleton filtering (`nf-dfiota4`) | Scott Fenton, adapted with OpenAI Codex using the class of singletons | 1 | [nf.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) |
| Relational images of singleton families and of iterated singleton subsets (`nf-elimapw1`, `nf-elimapw12`, `nf-elimapw13`, `nf-elima1c`, `nf-elimapw11c`) | set.mm contributors, adapted with OpenAI Codex using set variables for candidate elements | 5 | [nf.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) |
| Full columns indexed by singletons, their sethood, and formulas for singleton unions and relational images (`nf-p6eq`, `nf-elp6`, `nf-p6exg`, `nf-dfuni12`, `nf-dfimak2`) | Scott Fenton, adapted with OpenAI Codex using explicit class abstractions and a new sethood proof from the range | 5 | [nf.mm · 1bc863b](https://github.com/metamath/set.mm/blob/1bc863b01ac1731c577ee98cfc82cd588c8a24f6/nf.mm) |

Mazsa’s `ALT` predicates use complements relative to the Cartesian product of the domain and range. These statements spell out that product, which can be smaller than the class of all ordered pairs. For example, `cnvssdmrndif` requires the reverse of each related pair to stay in this product as well as to fall outside the relation. The proofs of `elirrefrels4`, `elasymrels4` and `elnegtrrels2` work for arbitrary classes and include sethood in the membership test.

The ports from `nf.mm` use the existing class of singletons. In `nf-p6exg` a bound obtained from the range of a set relation establishes sethood without adding an axiom of New Foundations.

### Earlier editions of set.mm

| Selected results | Contributors | Proofs | CC0 source |
| --- | --- | ---: | --- |
| Euclidean algorithm on ordered pairs, scaled complex exponentials and total orders under converse (`hist-eucalginv`, `hist-eucalglt`, `hist-efgh`, `dutos2`) | Paul Chapman and Frédéric Liné, with expanded steps by the set.mm contributors | 6 | [set.mm 29-Sep-2013 · c530531](https://github.com/metamath/set.mm/blob/c5305316470be421e8a1b53027e0cda9eeb0aada/set.mm) |
| Comparison, successors, addition, multiplication and carrying in base four (`hist-decltc`, `hist-decsucc`, `hist-decaddc`, `hist-decmac`) | Mario Carneiro | 12 | [set.mm 29-Mar-2014 · af42998](https://github.com/metamath/set.mm/blob/af429986f9b00e3236c4a95b3a7310e1ae140aba/set.mm) |
| Real parts, imaginary parts and complex conjugates of finite partial sums (`serre`, `serim`, `sercj`) | Paul Chapman, with revisions by Mario Carneiro | 3 | [set.mm 26-Jun-2014 · 68ff133](https://github.com/metamath/set.mm/blob/68ff133c9b3df18080626f3c581b44431498420f/set.mm) |
| The base-four digit operation and closure of linear subspaces under addition (`decfv`, `decfcl`, `lss0cld`, `lssvacld`) | Mario Carneiro and Stefan O'Rear | 4 | [set.mm 28-Jan-2015 · 6c199f5](https://github.com/metamath/set.mm/blob/6c199f5e7c05c7c978fd4cd06adeea42e5b15fbf/set.mm) |
| Locating both inputs of an operation from a nonempty value (`elovdm2`) | Frédéric Liné | 1 | [set.mm 25-Jun-2015 · a20c903](https://github.com/metamath/set.mm/blob/a20c903ef81ee5cdbf3e99719970a2375e5cf1d5/set.mm) |
| Totient multiplicativity, Euler’s congruence, divisor pairs, countable additivity, disjoint translates and one-sided derivative bounds (`hist-phimullem`, `hist-eulerthlem2`, `hist-voliunlem3`, `hist-vitalilem3`, `hist-dvferm1lem`) | Mario Carneiro, with expanded steps by Norman Megill and Jim Kingdon | 13 | [set.mm 10-Feb-2016 · db50cf7](https://github.com/metamath/set.mm/blob/db50cf718f92728cfaa157be320121d981a210c9/set.mm) |

The historical labels beginning with `hist-dec` use base four. The expression `( ( 4 x. A ) + B )` combines a higher part with a units value. For example, `hist-decsucc` handles the carry when that value is three. The formulas do not require new numeral syntax.

The proof of `hist-eulerthlem2` uses an enumeration of reduced residues from zero through the predecessor of the modulus. In `hist-voliunlem3` and `hist-vitalilem3`, each set is compared explicitly with every earlier set. These are historical formulations of results also treated in the modern database.

Nim Forematics verified all 66,670 proofs with `./forematics mm/set.mm`.
A second run verified all 131 additions with their prerequisites in a 12,808-proof extract containing only first-order logic, syntax, definitions and the seven ZFC axioms. It omitted the 12 additional assumptions. A third run verified the 32 proofs adapted from `iset.mm` and their prerequisites in a 4,475-proof extract that also omitted the axiom of choice.
