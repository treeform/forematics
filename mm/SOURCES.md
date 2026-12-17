# Proof sources and credits

Forematics started with the [14 December 2026 edition of set.mm](https://github.com/metamath/set.mm/blob/e731dd2f4a0ef7c8832721de78656c9a12c0b9d2/set.mm).
The table records additional contributions imported on 17 December 2026.
Each revision links to the source used for the port. The counts cover 4,910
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
* Nineteen new symbols each have a syntax declaration and a definition. The ports add no new logical axioms.
