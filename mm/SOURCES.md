# Proof sources and credits

Forematics started with the [14 December 2026 edition of set.mm](https://github.com/metamath/set.mm/blob/e731dd2f4a0ef7c8832721de78656c9a12c0b9d2/set.mm).
The table records additional contributions imported on 17 December 2026.
Each revision links to the source used for the port. The counts cover 1,051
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

## Adaptations

* Mackay’s development follows Glauco Siliprandi’s measure theory in the same mathbox, with its own chapter. The bundled database supplies the original file’s `set.mm` include.
* The Descartes proof uses the current `relopab` in place of the former `relopabv`. The Liouville development calls its numerator lemma `qnumnz` because this fork already has a different `qnumne0`.
* Nine new symbols each have a syntax declaration and a definition. The ports add no new logical axioms.
