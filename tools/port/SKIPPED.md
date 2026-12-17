# Mathlib theorems not ported, and why

A running record for whoever ports next. Read it before choosing candidates and
add to it when you drop something. Names are Mathlib names; labels in code font
are set.mm labels. "Ported" lists live in the worksheets (`theorems*.py`,
`agent_*.py`), so this file only covers what was left out.

Status words:

- **exists**: set.mm already has it under the given label.
- **reverse**: it is an existing set.mm theorem with the equation or equivalence
  written the other way round, or one direction of an existing equivalence.
- **blocked**: set.mm lacks a definition or lemma it needs at a usable place.
- **open**: nothing in the way, just not done yet.
- **hard**: possible, but needs induction or a long proof with these tools.

## Tool limits to know about

- Every essential proof step is written by hand. There is no search and no
  automatic rewriting, so anything Lean proves with `simp`, `omega` or `ring`
  has to be spelled out.
- Induction is possible only by applying an existing set.mm induction theorem
  with every case as an explicit step. Nobody has done it yet with these tools.
- A theorem can use only what comes earlier in set.mm than its insertion point.
  Mathboxes are at the end of the file, so their theorems are never available.
- Names that Mathlib generates with `@[to_additive]` or `@[to_dual]` without
  writing the generated name in the source were accepted in the early order
  theory batches (inferred from the pattern). Later batches cite only names
  that appear literally in the source.

## Lattices (`Mathlib.Order.Defs.Lattice`, `Mathlib.Order.Lattice`)

| Mathlib | Status | Note |
|---|---|---|
| `sup_eq_left`, `sup_eq_right`, `left_eq_sup`, `right_eq_sup` and the `inf` forms | exists | `latleeqj1`, `latleeqj2`, `latleeqm1`, `latleeqm2` |
| `sup_le_iff`, `le_inf_iff` | exists | `latjle12`, `latlem12` |
| `sup_le_sup`, `inf_le_inf` and one-sided forms | exists | `latjlej12`, `latjlej1`, `latjlej2`, `latmlem12`, `latmlem1`, `latmlem2` |
| `sup_comm`, `sup_assoc`, `sup_idem`, `sup_left_comm`, `sup_right_comm`, `sup_sup_sup_comm`, `sup_sup_distrib_left`, `sup_sup_distrib_right`, `sup_left_right_swap` | exists | `latjcom`, `latjass`, `latjidm`, `latj12`, `latj32`, `latj4`, `latjjdi`, `latjjdir`, `latj31` |
| `inf_sup_self`, `sup_inf_self`, `le_inf_sup` | exists | `latabs2`, `latabs1`, `latledi` |
| `left_lt_sup`, `inf_lt_left` | exists | `latnle`, `latnlemlt` |
| `inf_left_comm`, `inf_right_comm`, `inf_inf_inf_comm`, `inf_inf_distrib_left`, `inf_inf_distrib_right` | ported under new labels | set.mm had them only for ortholattices in a mathbox (`latm12`, `latm32`, `latm4`, `latmmdiN`, `latmmdir`). The general versions are `latmlcom`, `latmrcom`, `latm4com`, `latmmdi`, `latmmdi2`. |
| dual of `le_iff_exists_sup` | ported as a helper | `latleexm`. The dual's name is not written in the Mathlib source, so its comment does not claim a ported theorem. |
| `le_sup_iff`, `lt_sup_iff`, `sup_lt_iff`, `sup_eq_top_iff`, all `min`/`max` lemmas | blocked | They need a totally ordered set to be a lattice. `toslat` exists only in a mathbox. |
| modular inequality in every lattice | exists | `mod1ile`, `mod2ile`. |
| `sup_inf_assoc_of_le`, `inf_sup_assoc_of_le`, `IsModularLattice.inf_sup_inf_assoc` | ported for `DLat` as helpers | `dlatjmass`, `dlatmjass`, `dlatmjmass`. Mathlib states them for modular lattices; distributive lattices get them through an instance. |
| other modular lattice lemmas | blocked | No modular lattice class in the main part. |
| `Disjoint`, `Codisjoint`, `IsCompl` lemmas | blocked | No such notions in set.mm. |
| `Monotone.map_sup` and other lemmas about monotone functions | blocked | No monotone function predicate in the main part. |

## Bounded and complete lattices

Ported for `CLat` only, because the main part of set.mm has the least and
greatest elements with usable lemmas only there (`p0le`, `ple1` need the whole
base set to have a bound).

| Mathlib | Status | Note |
|---|---|---|
| `le_sSup`, `sSup_le`, `sSup_le_sSup`, `sSup_union`, `sSup_singleton` | exists | `lubub`, `lubl`, `lubss`, `lubun`, `lubsn` |
| `sInf_le`, `le_sInf_iff`, `sInf_le_sInf` | exists | `clatglble`, `clatleglb`, `clatglbss` |
| strict order with bottom and top (`bot_lt_iff_ne_bot` and relatives) | ported | `clat0lt` … `clat0ltnle`. Compare `opltn0`, `atlltn0` for other classes. |
| closure of bottom and top | duplicated on purpose | `clat0cl`, `clat1cl` restate the mathbox theorems `clatp0cl`, `clatp1cl`, which come too late in the file to use. |
| `eq_bot_iff`, `eq_top_iff`, `bot_unique`, `top_unique` | reverse | Of the ported `clatle0`, `clat1le`. |
| `sSup_eq_top`, `lt_sSup_iff`, `le_sSup_iff_forall_lt` | blocked | Stated for complete linear orders. |
| `sSup_lt_iff`, `lt_sInf_iff` | ported | `clatlublt`, `clatltglb` (`agent_lat2clat.py`); current Mathlib states them with upper bounds for complete semilattices. |
| `sSup_eq_of_forall_le_of_forall_lt_exists_gt`, `sInf_eq_of_forall_ge_of_forall_gt_exists_lt` | ported | `clatlubeqlt`, `clatglbeqlt`; helper `clatglbeq1sn` is the dual of `clatlubeq0sn`. |
| `Monotone.*`, `Antitone.*`, `OrderIso.map_sSup` | blocked | `Monot` and `MGalConn` are only in a mathbox. |
| distributive lattice lemmas (`sup_inf_left`, `inf_sup_left`, `le_of_inf_le_sup_le`, `eq_of_inf_eq_sup_eq`) | exists | `dlatjmdi`, `dlatmjdi`, `dlatlecan`, `dlatcan`; nothing left there. |
| `isLUB_sSup`, `isLUB_iff_sSup_eq`, `sSup_mem_upperBounds` | blocked | No `IsLUB` predicate; `lubprop` plays that role. |
| all `iSup` and `iInf` lemmas | blocked | No indexed supremum notation in the main part. Would need `( U ` ran F )` and a design decision. |
| `sSup_image`, `sSup_range`, `Monotone.le_map_sSup`, `OrderIso.map_sSup` | blocked | Need images or order maps. |

## Bounds and bounded orders, second pass (`Mathlib.Order.Bounds.Basic`, `BoundedOrder.Basic`, `CompleteLattice.Basic`)

| Mathlib | Status | Note |
|---|---|---|
| `sSup_le_sSup_of_isCofinalFor` | ported | `clatlubcof`, with the cofinality condition written out. Its unnamed dual is the helper `clatglbcof`. |
| `isLUB_le_iff`, `le_isGLB_iff` | covered | Same as the ported `clatluble` and the existing `clatleglb` for `CLat`. |
| `isLUB_lowerBounds`, `isGLB_le_isLUB`, `isGLB_le_isLUB_of_nonempty_inter` | covered | The ported `clatlublb`, `clatglblelub`, `clatglblelubin`. |
| `isGLB_iff_le_iff`, `isBot_iff_eq_bot`, `isMin_iff_eq_bot` | ported | `clatglbeqb`, `clat0eqb`, `clatmin0b`; generated duals with literal uses in Mathlib. |
| `inf_left_le_sup_right` and its three relatives | exists | `latmlej21`, `latmlej12`, `latmlej11`, `latmlej22` |
| `subsingleton_of_bot_eq_top`, `not_isMax_iff_ne_top`, `not_isTop_iff_ne_top` | reverse | Of the ported `clat0eq1b`, `clatmax1b`, `clat1eqb`. |
| `IsCofinalFor.*`, `upperBounds_*`, `bddAbove_*`, `IsLeast.*`, `IsGreatest.*`, `IsLUB.*` | blocked | No bound-set or least-upper-bound predicates; set.mm writes these with quantifiers. |
| `Lattice.ext`, `sup_ind`, product and dual-order instance lemmas | not applicable | Structure or instance facts. |

## Posets and total orders (`Mathlib.Order.Basic`, `Order.Defs.PartialOrder`, `Order.Defs.LinearOrder`)

| Mathlib | Status | Note |
|---|---|---|
| `le_antisymm_iff`, `le_trans`, `le_refl` | exists | `posasymb`, `postr`, `posref` |
| `lt_iff_le_and_ne`, `lt_iff_le_not_ge`, `le_iff_lt_or_eq` | exists | `pltval`, `pltval3`, `pleval2` |
| `lt_irrefl`, `lt_asymm`, `ne_of_lt`, `le_of_lt`, `not_le_of_gt` | exists | `pltirr`, `pltnlt`, `pltne`, `pltle`, `pltnle` |
| `lt_trans`, `lt_of_lt_of_le`, `lt_of_le_of_lt` | exists | `plttr`, `pltletr`, `plelttr` |
| `le_total`, `lt_iff_not_ge` | exists | `tleile`, `tltnle` |
| `le_of_lt_or_eq`, `le_of_eq_or_lt`, `lt_or_eq_of_le`, `eq_or_lt_of_le` | reverse | One direction of `pleval2` or of the ported `posleeqorlt`. |
| `le_of_not_gt`, `lt_of_not_ge`, `eq_or_gt_of_not_lt`, `ne_iff_lt_or_gt` | reverse | Of the ported `tosnlt`, `tosnle`, `tosnlteqorgt`, `tosltorgtne`. |
| `le_of_forall_le`, `le_of_forall_ge`, `le_of_forall_lt` | reverse | One direction of the ported `posleall`, `posgeall`, `tosltall`. |
| `ge_imp_ge_of_le_of_le`, `gt_imp_gt_of_le_of_le` | exists | The ported `posle3trd`, `poslt3trd` with the letters renamed; `≥` is `≤` flipped. |
| `min_def`, `max_def`, `min_le_iff`, `le_max_iff`, all `min`/`max` lemmas | blocked | See lattices: no join or meet on a totally ordered set in the main part. |
| possible overlap | check | The ported `tosltorge` and `tostri` were not compared with the mathbox theorems `tlt2`, `tlt3`. |

## Groups (`Mathlib.Algebra.Group.Defs`, `Mathlib.Algebra.Group.Basic`)

set.mm writes groups additively: `.+`, `N` for the inverse, `.0.`, `.-`.

| Mathlib | Status | Note |
|---|---|---|
| `mul_inv_cancel_left`, `inv_mul_cancel_right` | exists | `grpasscan1`, `grpasscan2` |
| `mul_inv_rev`, `inv_inv`, `inv_inj`, `inv_one` | exists | `grpinvadd`, `grpinvinv`, `grpinv11`, `grpinvid` |
| `mul_left_cancel_iff`, `mul_right_cancel_iff` | exists | `grplcan`, `grprcan` |
| `mul_eq_left`, `mul_eq_right` | exists | `grpidrcan`, `grpidlcan` |
| `inv_eq_iff_mul_eq_one`, `eq_inv_iff_mul_eq_one` | exists | `grpinvid1`, `grpinvid2` |
| `div_eq_one`, `div_left_inj`, `inv_div`, `div_inv_eq_mul`, `one_div` | exists | `grpsubeq0`, `grpsubrcan`, `grpinvsub`, `grpsubinv`, `grpinvval2` |
| `div_self'`, `div_one`, `mul_div_assoc`, `div_mul_cancel`, `mul_div_cancel_right` | exists | `grpsubid`, `grpsubid1`, `grpaddsubass`, `grpnpcan`, `grppncan` |
| `div_mul_div_cancel`, `mul_div_mul_right_eq_div`, `div_div_div_cancel_right` | exists | `grpnpncan`, `grppnpcan2`, `grpnnncan2` |
| `mul_one_div`, `div_eq_mul_one_div` | reverse | Of `grpsubadd0sub`. |
| `eq_inv_of_mul_eq_one_left/right`, `eq_of_div_eq_one`, `eq_of_inv_mul_eq_one`, `eq_of_mul_inv_eq_one`, `div_ne_one_of_ne` | reverse | One direction of existing or ported equivalences. |
| `eq_mul_inv_of_mul_eq`, `eq_inv_mul_of_mul_eq`, `inv_mul_eq_of_eq_mul`, `mul_inv_eq_of_eq_mul`, `eq_mul_of_mul_inv_eq`, `eq_mul_of_inv_mul_eq`, `mul_eq_of_eq_inv_mul`, `mul_eq_of_eq_mul_inv`, `eq_div_of_mul_eq'`, `div_eq_of_eq_mul''`, `eq_mul_of_div_eq`, `mul_eq_of_eq_div` | reverse | One direction of the ported `grpinvmuleq`, `grpmulinveq`, `grpeqinvmul`, `grpeqmulinv`, `grpsubeqadd`, `grpeqsubadd`. |
| `mul_eq_one_iff_inv_eq`, `mul_eq_one_iff_inv_eq'` | reverse | Of `grpinvid1`, `grpinvid2`. |
| `one_div_one` | exists | An instance of `grpsubid` with the identity. |
| `mul_div_assoc'`, `mul_div` | reverse | Of `grpaddsubass`. |
| `div_mul_eq_div_div_swap` | reverse | Of `grpsubsub4`. |
| `eq_of_one_div_eq_one_div` | reverse | One direction of the ported `grpsublcan`. |
| `eq_iff_eq_of_mul_eq_mul`, `ne_iff_ne_of_mul_eq_mul` | ported for groups | `grpaddeqeqd`, `grpaddeqned`. Mathlib states them for cancellative commutative monoids. |
| `pow_sub`, `inv_pow`, `one_div_pow`, `div_pow` | exists | `mulgsubdir2` (also `mulgsubdir`), `mulginvcom`, `mulg0sub`, `mulgsubdi`. |
| `pow_eq_pow_mod` | ported in part | `mndmulgmodid` for a positive modulus. Lean's `m % 0 = m` case has no match. |
| `Commute.self_pow`, `Commute.pow_self`, `Commute.pow_pow_self` | exists | The ported `mndmulgaddcom`, `mndmulgcom`. |
| `inv_bijective` | exists | `grpinvf1o` |
| `inv_involutive`, `leftInverse_inv`, `rightInverse_inv`, `leftInverse_div_mul_left` and the other `leftInverse_*` | exists pointwise | `grpinvinv`, `grpnpcan`, `grppncan`, `grpasscan1`, `grpasscan2`. set.mm has no involution or left-inverse predicate; the ported `grpinvco` covers the composition form. |
| cancel-monoid lemmas (`mul_eq_left` and friends) for monoids | blocked | No cancellative monoid class. Ported for groups instead. |

## Abelian groups (`Mathlib.Algebra.Group.Basic`, commutative sections)

| Mathlib | Status | Note |
|---|---|---|
| `mul_inv`, `inv_div_inv` | exists | `ablinvadd`, `ablsub2inv` |
| `div_eq_iff_eq_mul'`, `div_eq_iff_comm` | exists | `ablsubadd`, `ablsubsub23` |
| `mul_div_mul_comm`, `mul_div_right_comm`, `mul_comm_div` | exists | `ablsub4`, `abladdsub`, `ablsubadd23` |
| `mul_div_cancel_left`, `mul_div_cancel`, `mul_div_mul_left_eq_div` | exists | `ablpncan2`, `ablpncan3`, `ablpnpcan` |
| `div_div`, `div_right_comm`, `div_div_cancel`, `div_div_div_cancel_left` | exists | `ablsubsub4`, `ablsub32`, `ablnncan`, `ablnnncan1` |
| `div_div_self'` | exists | Same statement as `div_div_cancel`, so also `ablnncan`. |
| `div_mul_eq_div_div` | reverse | `ablsubsub4` read right to left. |
| `div_mul_eq_mul_div` | reverse | `abladdsub` read right to left, with the letters renamed. |
| `div_mul_div_comm` | reverse | `ablsub4` read right to left. |
| `div_mul` | reverse | `ablsubsub` read right to left. |
| `div_eq_of_eq_mul'`, `eq_div_of_mul_eq''`, `eq_mul_of_div_eq'`, `mul_eq_of_eq_div'` | reverse | One direction of `ablsubadd` or of the ported `ableqsubadd`. |
| `const_div_involutive` | exists pointwise | `ablnncan`. No involution predicate. |

## Subgroups (`Mathlib.Algebra.Group.Subgroup.Defs`, `Subgroup.Basic`, `Submonoid.Defs`)

| Mathlib | Status | Note |
|---|---|---|
| `Subgroup.mul_mem`, `Subgroup.inv_mem`, `div_mem`, `Subgroup.one_mem`, `zpow_mem`, `pow_mem` | exists | `subgcl`, `subginvcl`, `subgsubcl`, `subg0cl`, `subgmulgcl`, `submmulgcl` |
| `Subgroup.inv_mem_iff`, `Subgroup.mul_mem_cancel_left/right`, `Subgroup.div_mem_comm_iff`, `Subgroup.exists_inv_mem_iff_exists_mem` | covered | Protected duplicates of the root lemmas ported as `subginvclb`, `subgaddclb1`, `subgaddclb2`, `subgsubcomb`, `subgrexinv`. |
| `Subgroup.Normal.mem_comm_iff` | exists | `nsgbi` |
| `Subgroup.Normal.mem_comm` | reverse | One direction of `nsgbi`. |
| `mem_normalizer_iff'`, `mem_set_normalizer_iff'` | exists | `elnmz` |
| `mem_normalizer_iff`, `mem_set_normalizer_iff` and their `''` forms | ported | `nmzconj`, `nmzconj2`, stated as equivalent to the `elnmz` condition without naming the normalizer, because a hypothesis defining it would be one line of about 90 characters. |
| `inv_mem_of_notMem`, `mem_of_inv_notMem` | blocked | No such class in set.mm. |
| `mem_eqLocusM` | exists | Generic `fndmin`. |
| possible overlap | check | The mathbox theorem `nelsubgcld` is the contrapositive of one direction of the ported `subgaddclb2`. |

## Monoid and group homomorphisms (`Mathlib.Algebra.Group.Hom.Defs`, `Hom.Basic`, `Subgroup.Ker`)

| Mathlib | Status | Note |
|---|---|---|
| `map_one`, `map_mul`, `map_pow` | exists | `mhm0`/`ghmid`, `mhmlin`/`ghmlin`, `mhmmulg` |
| `map_inv`, `map_div`, `map_zpow` | exists | `ghminv`, `ghmsub`, `ghmmulg` |
| `injective_iff_map_eq_one`, `ker_eq_bot_iff` | exists | `ghmf1`, `kerf1ghm` |
| `map_eq_one_iff` for groups | exists | `f1ghm0to0`; the monoid version was ported as `mhmf1eq0`. |
| `div_mem_ker_iff` | reverse | Of `ghmeqker`. |
| `MonoidHom.comp_apply`, `coe_comp`, `comp_assoc`, `comp_id`, `id_comp` | exists | Generic function lemmas (`fvco3`, `coass`); `mhmco`, `ghmco` give closure. |
| `map_comp_mul` | exists | `mhmvlin` |
| `map_comp_pow`, `map_comp_zpow` | not applicable | No natural notation for the pointwise power of a function. |
| `map_div'`, `map_zpow'`, `map_comp_div'`, `map_comp_zpow'` | not applicable | Variants for a class set.mm does not have. |
| `MonoidHom.mem_ker`, `Subgroup.mem_comap`, `mem_map`, `mem_map_of_mem`, `mem_map_iff_mem` | exists | Generic preimage and image lemmas (`fvimacnv`, `elsn`, `fnfvima`, `f1elima`). |
| `MonoidHom.comp_mul`, `mul_comp`, `div_comp`, `inv_comp` | exists | `mhmvlin`, and generic `ofco`, `coass`. `comp_div`, `comp_inv` are the ported `ghmvsub`, `ghmvinv`. |
| `Function.Injective.isMulTorsionFree`, `hasUniqueRoots`, `Function.Surjective.isMulCommutative` | blocked | No such predicates in set.mm. |
| `iterate_map_*` | blocked | No iteration notation in that section. |
| `ext`, `coe_mk`, `toFun_eq_coe`, `copy_*`, `cancel_left/right` and other bundling lemmas | not applicable | Facts about Lean's bundled structures. |
| `comap_top`, `range_eq_top`, `map_top_of_surjective`, `range_eq_bot_iff`, `map_le_iff_le_comap`, `ker_eq_top_iff` | exists (generic) | `fimacnv`, `dffo2`, `foima`, `fconst5`, `funimass3`. |
| `comap_bot` | not applicable | Definitional: the kernel is the preimage of the identity. |

## Ring homomorphisms and subrings (`Mathlib.Algebra.Ring.Hom.Defs`, `Ring.Subring.*`, `GroupWithZero.Units.Lemmas`)

| Mathlib | Status | Note |
|---|---|---|
| `RingHom.map_zero`, `map_one`, `map_add`, `map_mul`, `map_sub` | exists | `rhm0`, `rhm1`, `rhmadd`, `rhmmul`, `rhmsub` |
| `map_units_inv`, `IsUnit.map`, `RingHom.isUnit_map`, `map_inv₀` | exists | `rhmunitinv`, `elrhmunit` (for a division ring through `drngunit`) |
| `map_zsmul`, `map_nsmul` for ring homomorphisms | exists | `ghmmulg`, `mhmmulg` through `rhmghm`. The Lean names are generated and not written in the source. |
| `map_intCast`, `eq_intCast` | exists | `rhmzrhval` (mathbox), `zrhrhmb` |
| `RingHom.codomain_trivial` | reverse | Contrapositive of the ported `rhmnzr`. |
| `map_div₀` | ported, generalized | `rhmdvr` divides by any unit of a ring. |
| `Subring.comap` | ported as a helper | `rhmpreimasubrg`: the preimage of a subring is a subring. This is a construction in Lean, not a theorem, so its comment does not claim a ported theorem. |
| `map_zpow₀` | blocked | No integer powers of division ring elements, and no lemma that a ring homomorphism restricts to the unit groups. |
| `Units.map_neg`, `Units.map_neg_one` | covered | The ported `rhmneg` applied to units. |
| `IsUnit.neg` | exists | `unitnegcl` |
| `IsUnit.mul_left_inj`, `IsUnit.mul_right_inj` | exists | The ported `unitrcan`, `unitlcan`. |
| `isUnit_iff_mulLeft_bijective`, `isUnit_iff_mulRight_bijective` | hard | Need the multiplication map as a function and a cancellation argument. |
| `Units.sq_eq_sq_iff_eq_or_eq_neg`, `Units.eq_or_eq_neg_of_sq_eq_sq` | covered | Special cases of the ported `idomsqeqsqor`. |
| `IsLocalHom` lemmas, `isUnit_map_of_leftInverse` | blocked | No local homomorphism predicate in set.mm. |
| `comp_apply`, `comp_id`, `ext`, `copy_*`, `mk'` | not applicable | Generic function facts or bundling. `rhmco` gives closure under composition. |
| `Subring.one_mem`, `add_mem`, `mul_mem` | exists | `subrg1cl`, `subrgacl`, `subrgmcl` |
| `natCast_mem` | covered | Special case of the ported `subrgzrhcl`. |
| `Subring.coe_add`, `coe_mul`, `coe_zero`, `coe_one` | exists | `ressplusg`, `ressmulr`, `subrg0`, `subrg1` |
| `Subring.mem_comap`, `mem_map`, `coe_map`, `RingHom.mem_range`, `coe_range` | exists | Generic image and preimage lemmas; `rhmima`, `rnrhmsubrg` |
| `Subring.mem_bot` | covered | The ported `subrgintzrh` (the least subring is the image of the integers) with `fvelrnb`. |
| `Subring.mem_inf`, `mem_sInf` | exists | `subrgin`, `subrgint` |
| `Subring.list_sum_mem` | covered | `gsumwsubmcl` with `subrgsubg` and `subgsubm`. |
| `Subring.map_bot` | ported | `rhmimasubrgint` (`agent_subrg3.py`). |
| `Subring.map_sup`, `map_inf`, closure and centralizer lemmas | open | Lattice of subrings, not attempted. |

## Monoids and group multiples (`Mathlib.Algebra.Group.Basic`, `Mathlib.Algebra.Group.Monoid`)

| Mathlib | Status | Note |
|---|---|---|
| `mul_left_comm`, `mul_right_comm`, `mul_mul_mul_comm` | exists | `cmn12`, `cmn32`, `cmn4` |
| `left_inv_eq_right_inv` | exists | `mndlrinv`, in a mathbox. Not usable from the main part, and not re-proved. |
| `pow_zero`, `pow_one`, `pow_two`, `mul_pow` | exists | `mulg0`, `mulg1`, `mulg2`, `mulgnn0di` |
| `one_zpow`, `zpow_neg`, `inv_zpow`, `zpow_add`, `zpow_add_one`, `zpow_mul`, `zpow_mul'` | exists | `mulgz`, `mulgneg`, `mulginvcom`, `mulgdir`, `mulgp1`, `mulgassr`, `mulgass` |
| `mul_zpow`, `div_zpow` (commutative) | exists | `mulgdi`, `mulgsubdi` |
| `zpow_neg_coe_of_pos`, `zpow_neg_one` | exists | `mulgnegnn`, `mulgm1` |
| `inv_zpow'`, `mul_zpow_self` | reverse | Of `mulgneg2`, `mulgp1`. |
| `zpow_natCast_sub_natCast` | reverse | An instance of `mulgsubdir`. |
| `zpow_eq_zpow_emod`, `zpow_eq_zpow_emod'` | exists in part | `mulgmodid` covers a positive modulus. Lean's `emod` with zero or negative modulus has no direct match. |
| `mul_pow_mul`, `pow_mul_pow_eq_one` | ported | `mndmulgaddmul`, `mndmulgaddeq0`, the first proofs by induction with these tools (see the guide). |
| `zpow_induction_left`, `zpow_induction_right` | hard | Induction principles. |
| `mul_left_iterate`, `mul_right_iterate`, `pow_iterate`, `zpow_iterate` | blocked | No function iteration notation in that section. |
| `zpow_natCast`, `zpow_ofNat`, `zpow_negSucc` | not applicable | Coercion or definitional facts of Lean. |
| generalized on purpose | note | `mulgsub1`, `mulg1sub` are stated for all integers; Mathlib states them for natural numbers. |

## Rings (`Mathlib.Algebra.Ring.Defs`, `Ring.Basic`, `Ring.Commute`)

| Mathlib | Status | Note |
|---|---|---|
| `neg_mul`, `mul_neg`, `neg_mul_neg` | exists | `ringmneg1`, `ringmneg2`, `ringm2neg` |
| `mul_neg_one`, `neg_one_mul` | exists | `ringnegr`, `ringnegl` |
| `mul_sub`, `sub_mul`, `left_distrib`, `right_distrib` | exists | `ringsubdi`, `ringsubdir`, `ringdi`, `ringdir` |
| `mul_zero`, `zero_mul` | exists | `ringrz`, `ringlz` |
| `neg_mul_eq_neg_mul`, `neg_mul_eq_mul_neg`, `neg_eq_neg_one_mul` | reverse | Of the three rows above. |
| `two_mul` | reverse | Of `ringo2times`. |
| `Even.neg_zpow` | ported | `eexpnegzd`; `Odd.neg_zpow` is `oexpnegnz` in a mathbox. |

## Domains and nonzero rings (`Mathlib.Algebra.GroupWithZero.Defs`, `GroupWithZero.Basic`, `Ring.Basic`, `Ring.Commute`)

Ported after `idomringd`, which comes after `Domn`, `IDomn`, `NzRing` and `CRing`.

| Mathlib | Status | Note |
|---|---|---|
| `zero_eq_mul_self`, `zero_ne_mul_self`, `eq_zero_of_mul_self_eq_zero` | reverse | Of the ported `domnmsq0`, `domnmsqne0`. |
| `left_eq_mul₀`, `right_eq_mul₀` | reverse | Of the ported `domnmuleql1`, `domnmuleqr1`. |
| `mul_eq_zero`, `zero_eq_mul`, `mul_ne_zero`, `mul_eq_zero_iff_right` | exists / reverse | `domneq0`, `domnmuln0`, `domneq0r`. |
| `mul_right_inj'`, `mul_left_inj'`, `mul_left_cancel₀`, `mul_right_cancel₀` | exists | `domnlcanb`, `domnrcanb`, `domnlcan`, `domnrcan`. |
| `ne_zero_and_ne_zero_of_mul`, `left_ne_zero_of_mul`, `right_ne_zero_of_mul` | exists | `domnmuln0rd` (mathbox), or one direction of the ported `domnmulne0b`. |
| `one_ne_zero`, `zero_ne_one` | exists / reverse | `nzrnz`. |
| `neg_one_ne_zero` | exists | `nzrneg1ne0`, in a mathbox. |
| `mul_left_comm`, `mul_right_comm`, `mul_mul_mul_comm` for a commutative ring | exists | `crng12d`, `crng32d`, `crng4`. |
| `mul_pow` (commutative ring), `pow_succ` for ring powers | exists | Through `mulGrp`: `mulgnn0di` with `crngmgp`, and `mulgnn0p1`. No ring-specific copies. |
| `neg_pow_two`, `neg_one_pow_two`, `pow_two_sub_pow_two` | covered | Aliases of the ported `ringnegsq`, `ringneg1sq`, `crngsqsubsq`. |
| `eq_or_eq_neg_of_sq_eq_sq`, `sq_ne_one_iff` | reverse | Of the ported `idomsqeqsqor`, `domnsqeq1`. |

## Divisibility in rings (`Mathlib.Algebra.Divisibility.*`, `GroupWithZero.Divisibility`, `Ring.Divisibility.Basic`)

set.mm's `X .|| Y` means `E. z e. B ( z .x. X ) = Y`, a left multiple. That is
Mathlib's `RightDvd`; Mathlib's `∣` is `( ||r ` ( oppR ` R ) )`. The ports keep
each Mathlib statement with `.||` in place of `∣` where that is true for left
multiples in any ring, and assume `CRing` where the literal form puts the
multiplier on the right.

| Mathlib | Status | Note |
|---|---|---|
| `dvd_refl`, `dvd_trans` | exists | `dvdsrid`, `dvdsrtr` |
| `dvd_mul_left`, `mul_dvd_mul_right` | exists | `dvdsrmul`, `dvdsrmul1` |
| `dvd_zero`, `zero_dvd_iff` | exists | `dvdsr01`, `dvdsr02` |
| `eq_zero_of_zero_dvd`, `Dvd.intro_left`, `dvd_def` | reverse | One direction of `dvdsr02`, `dvdsr2`. |
| `isUnit_iff_dvd_one`, `isUnit_of_dvd_unit` | exists | `crngunit`, `dvdsunit` |
| `Units.coe_dvd`, `Units.dvd_mul_left`, `Units.mul_left_dvd` | covered | The `IsUnit` forms were ported as `unitdvdsr`, `dvdsrmulunit`, `unitmuldvdsr`. |
| `GroupWithZero.dvd_iff` | ported | `drngdvdsr`, anchored after `dvrrsub`. |
| `dvd_pow_self_iff`, `pow_dvd_pow_of_dvd_of_le` | ported | `dvdsrexpselfb`, `dvdsrexple2` (`CRing`). |
| `pow_dvd_pow_iff` | ported for integers | `expdvdsb` (`agent_dvdsexp.py`); the general domain form is open. |
| `dvd_antisymm`, `eq_of_forall_dvd` | blocked | Need a ring whose only unit is 1. |
| `IsRelPrime`, `IsPrimal`, `DvdNotUnit` lemmas | blocked | No such definitions in set.mm. |
| associated elements, `Irreducible` and `Prime` lemmas | open | Associates and ring primes exist only in mathboxes. Irreducibles (`isirred`, `irred…`) were not compared with Mathlib. |
| `op_rightDvd_op_iff` | ported | `opprdvds`; set.mm's `.||` is `RightDvd`, so this is the literal form. |
| `op_dvd_op_iff` | covered | Would be about `( oppR ` ( oppR ` R ) )`; content is `opprdvds` with `dvdsr2`. |

## Ring units and division (`Mathlib.Algebra.Group.Units.*`, `Mathlib.Algebra.Ring.Units`)

| Mathlib | Status | Note |
|---|---|---|
| `divp_self`, `divp_one`, `divp_assoc`, `divp_mul_cancel`, `mul_divp_cancel`, `divp_eq_one_iff_eq`, `divp_add_divp_same` | exists | `dvrid`, `dvr1`, `dvrass`, `dvrcan1`, `dvrcan3`, `dvreq1`, `dvrdir` |
| `one_divp`, `inv_eq_one_divp` | exists / reverse | `ringinvdv` and its reverse. |
| `Units.mul_inv_eq_one` | exists | `dvreq1` once division is unfolded. |
| `eq_divp_iff_mul_eq` | reverse | Of the ported `dvreqmul`. |
| `Units.inv_eq_of_mul_eq_one_left/right`, `Units.eq_inv_of_mul_eq_one_left/right` | reverse | One direction of the ported `unitlinveq`, `unitrinveq`. |
| `divp_mul_divp` | exists | `rdivmuldivd`. |
| division ring facts | see below | Ported as `drng...`; details in the division rings section. |
| note | overlap | The ported `unitasscan2`, `unitasscan4` are `dvrcan1`, `dvrcan3` with division written as multiplying by the inverse. |

## Division rings (`Mathlib.Algebra.GroupWithZero.*`)

In Lean the inverse and division of a division ring are total (`0⁻¹ = 0`). In
set.mm `( invr ` R )` and `( /r ` R )` mean something only on units, so every
ported statement carries the needed `X =/= .0.` hypotheses. The Lean subscript
zero in names is written `<HTML>&#8320;</HTML>` in the set.mm comments.

| Mathlib | Status | Note |
|---|---|---|
| `mul_eq_zero`, `mul_ne_zero_iff`, `mul_eq_zero_iff_right` | exists | `drngmul0or`, `drngmulne0`, `drngmuleq0` (also `domneq0`). |
| `mul_eq_zero_iff_left` | exists | `ringunitnzdiv`, `ringinvnzdiv` for units, through `drngunit`. |
| `mul_ne_zero` | reverse | One direction of `drngmulne0`. |
| `inv_ne_zero`, `mul_inv_cancel₀`, `inv_mul_cancel₀` | exists | `drnginvrn0`, `drnginvrr`, `drnginvrl`. |
| `mul_right_inj'`, `mul_left_inj'` | exists | `domnlcanb`, `domnrcanb` (a division ring is a `Domn` by `drngdomn`); implication forms `drngmullcan`, `drngmulrcan` are in a mathbox. |
| `mul_inv_rev` (division ring) | exists | `drnginvmuld`, in a mathbox. |
| `inv_eq_zero`, `zero_eq_inv`, `div_zero`, `div_self_eq_one₀`, `div_ne_zero_iff`, two-sided `div_eq_zero_iff` | blocked | Need `0⁻¹ = 0`. `div_eq_zero_iff` was ported as `drngdveq0` with the divisor assumed nonzero. |
| `eq_div_iff`, `div_eq_iff_mul_eq`, `eq_div_iff_mul_eq` | reverse | Of the ported `drngdveq`. |
| `zero_div`, `mul_div_mul_right`, `mul_div_mul_left`, `div_div_cancel₀` | ported with a hypothesis | `drng0dv`, `drngdvcan5`, `flddvcan5l`, `flddvdvcan`. Lean allows a zero divisor because `0⁻¹ = 0`; set.mm needs that element nonzero too. |
| commutative division lemmas (`div_eq_div_iff`, `div_div`, `div_mul_div_comm`, `div_add_div`, `div_sub_div` and others) | ported for `Field` | Labels `fld…` in `agent_fld.py`. Several are the `CRing` unit versions with nonzero elements turned into units. |
| `div_add_div_same` | exists | No longer in Mathlib; it was `add_div` reversed, which is `dvrdir`. |
| `div_sub_div_same`, `add_div`, `sub_div` | exists / reverse | `dvrsubdir`, `dvrdir`. |
| `mul_eq_mul_of_div_eq_div` | reverse | One direction of the ported `flddveqdv`. |
| `div_eq_div_of_div_eq_div` | reverse | One direction of the ported `flddveqdv23` once the divisor is assumed nonzero. |
| `mul_div_cancel_left_of_imp`, `mul_div_cancel_of_imp'` | blocked | The implication hypothesis exists only to cover a zero divisor. |

## Left modules and vector spaces (`Mathlib.Algebra.Module.Defs`, `Module.NatInt`, `GroupWithZero.Action.*`, `Group.Action.Defs`, `Module.Torsion.Free`)

set.mm writes `.x.` for `( .s ` W )`, `F` for the scalar ring, `K` for its base,
`M` and `N` for scalar and vector negation. `two_smul` was ported with
`( .1. .+^ .1. )` because rings have no numeral 2 there.

| Mathlib | Status | Note |
|---|---|---|
| `smul_zero`, `zero_smul`, `one_smul`, `smul_add`, `add_smul`, `mul_smul` | exists | `lmodvs0`, `lmod0vs`, `lmodvs1`, `lmodvsdi`, `lmodvsdir`, `lmodvsass` |
| `smul_neg`, `neg_smul`, `neg_one_smul`, `smul_sub`, `sub_smul` | exists | `lmodvsinv2`, `lmodvsneg` and `lmodvsinv`, `lmodvneg1`, `lmodsubdi`, `lmodsubdir` |
| `smul_smul` | reverse | Of `lmodvsass`. |
| `smul_eq_zero`, `smul_ne_zero_iff`, `smul_right_inj`, `smul_left_inj` | exists | `lvecvs0or`, `lvecvsn0`, `lvecvscan`, `lvecvscan2` |
| `smul_ne_zero` | reverse | One direction of `lvecvsn0`. |
| `inv_smul_eq_iff₀`, `eq_inv_smul_iff₀` | reverse | Of `lvecinv`. |
| `Module.eq_zero_of_zero_eq_one` | exists | `lmod0rng` (mathbox), stated with `NzRing`. |
| `smul_eq_zero_of_left`, `smul_eq_zero_of_right` | open | Only `lmod0vs`, `lmodvs0` after substituting an equality; too trivial. |
| `Convex.combo_self`, `Convex.combo_eq_smul_sub_add` | ported | `lmodcombo`, `lmodcombosub` (`agent_o21lmod.py`). |
| `smul_eq_zero_iff_eq` | covered | Group-action form of the ported `lmodvs0u`. |
| `ofNat_smul_eq_nsmul`, `Nat.smul_one_eq_cast`, `Int.smul_one_eq_cast` | open | Numeral casts; the last two are ring facts. |
| `smul_mul_smul_comm`, `smul_mul_assoc`, `mul_smul_comm` | exists for algebras | See the associative algebras section. |
| `map_natCast_smul`, `map_intCast_smul`, `inv_natCast_smul_eq` and relatives | blocked | Need additive maps between modules or division by numerals. |
| `smul_inv₀`, `smul_div₀'`, `smul_pow`, `smul_zpow` | blocked | Actions on groups or monoids with zero; not module facts. |

## Ordered monoids and groups (`Mathlib.Algebra.Order.Monoid.Unbundled.Basic`, `Order.Group.Unbundled.Basic`)

set.mm's `oMnd` is a totally ordered monoid whose addition is monotone on the
right only: `a .<_ b -> ( a .+ c ) .<_ ( b .+ c )`. Left monotonicity needs the
extra hypothesis `( oppG ` M ) e. oMnd`, or commutativity.

| Mathlib | Status | Note |
|---|---|---|
| `mul_le_mul_right'`, `div_le_div_right` | exists | `omndadd`, `ogrpsub` |
| `mul_le_mul'` | exists | `omndadd2d` (commutative), `omndadd2rd` (opposite group ordered) |
| `mul_lt_mul_iff_right`, `mul_lt_mul_iff_left` | exists | `ogrpaddltbi`, `ogrpaddltrbid` |
| `inv_lt_inv_iff` | exists | `ogrpinvlt`, equivalence written the other way. |
| `Right.inv_le_one_iff`, `Right.inv_lt_one_iff` | exists | `ogrpinv0le`, `ogrpinv0lt`, equivalence written the other way. |
| `Left.inv_le_one_iff` and other `Left.*` sign lemmas | reverse | In a group they say the same as the `Right.*` versions already there. |
| `Right.add_pos`, `Right.mul_lt_one` | covered | Mathlib defines them as aliases; the general forms were ported as `ogrpltadd2`, `ogrpaddlt2`. |
| `mul_inv_le_iff_le_mul` and relatives | reverse | The ported `ogrpsubleadd`, `ogrplesub` with subtraction written as adding an inverse. |
| `inv_le_one'`, `one_le_inv'` | exists | Deprecated aliases of `Left.inv_le_one_iff`, `Left.one_le_inv_iff`, which say the same as `ogrpinv0le`, `ogrpinvge0`. |
| `Left.inv_le_self`, `Left.self_le_inv`, `Left.inv_lt_self`, `Left.self_lt_inv`, `neg_le_self`, `neg_lt_self` | covered | Same statements as the `Right.*` versions ported as `ogrpinvleself` and the others. |
| `Left.one_le_mul`, `Left.add_nonneg` and other `Left.*` sign lemmas for monoids | covered | Same statements as the ported `omndaddge0`, `omndaddle0`. |
| `sub_le_self_iff`, `sub_lt_self_iff`, `sub_le_self`, `sub_lt_self` | covered | Additive names of `div_le_self_iff`, `div_lt_self_iff`, ported as `ogrpsubleself`, `ogrpsubltself`. |
| `div_lt_div_iff_right`, `div_lt_div_right`, `div_lt_div_iff_left`, `div_le_div_left`, `div_lt_div_left` | exists | `ogrpsubltbi`, `ogrpsublt`, `ogrpsubltbi2`, `ogrpsubbi2`. |
| `add_pos_of_pos_of_nonneg`, `add_pos_of_nonneg_of_pos`, `add_neg_of_neg_of_nonpos`, `add_neg_of_nonpos_of_neg`, their `Left.*`/`Right.*` forms | covered | Aliases of the general forms ported as `omndltadd2r`, `ogrpltaddle2r`, `omndaddlt2r`, `ogrpaddltle2r`, `ogrpltaddle2`, `omndltadd2`, `ogrpaddltle2`, `omndaddlt2`. |
| `add_lt_add_of_le_of_lt`, `add_lt_add_of_lt_of_le`, `add_lt_add` | covered | Same statements as the ported `ogrpadd2lelt`, `ogrpadd2ltle`, `ogrpadd2lt`. |
| `add_eq_zero_iff_of_nonneg`, `le_add_of_le_of_nonneg` | covered | Additive names of the ported `omndaddeq0`, `omndleadd2r`. |
| `one_le_of_le_mul_right` and the seven similar one-direction lemmas | reverse | One direction of the `le_mul_iff_one_le_*` equivalences. |
| commutative variants with a prime (`le_div_iff_mul_le'`, `div_le_iff_le_mul'`, `inv_mul_le_iff_le_mul'` and so on) | covered | Differ from ported theorems only by commuting a sum. |
| `mul_inv_le_mul_inv_iff`, `mul_inv_le_one_iff_le`, `le_mul_inv_iff_mul_le` and relatives | reverse | Ported subtraction theorems with subtraction written as adding an inverse. |
| `one_le_div'`, `div_le_one'`, `one_lt_div'`, `div_lt_one'` | exists | The ported `ogrpsubge0`, `ogrpsuble0`, `ogrpsubgt0`, `ogrpsublt0`. |
| `mul_le_mul_iff_of_ge`, `mul_eq_mul_iff_eq_and_eq`, `trichotomy_of_mul_eq_mul` | ported for groups | `ogrpadd2lebi`, `ogrpadd2eqbi`, `ogrpadd2tri`, for groups ordered on both sides. Monoid versions need strict monotonicity, which `oMnd` does not give. |
| `mul_left_inj_of_comparable`, `mul_right_inj_of_comparable` | covered | For groups this is cancellation: `grprcan`, `grplcan`. |
| `div_le_inv_mul_iff` | ported | `ogrpsubleinv`, for groups ordered on both sides. |
| `min_le_max_of_mul_le_mul` | hard | Not attempted. |
| `le_of_forall_one_lt_lt_mul`, `le_iff_forall_one_lt_lt_mul`, `exists_square_le` | hard | Quantified hypothesis or conclusion plus a case split. |
| `mul_max`, `max_mul`, `mul_min`, `min_mul` | blocked | No max or min on an ordered monoid at that point in set.mm. |
| `Monotone.*`, `StrictMono.*`, `cmp_*`, `MulLECancellable.*` and other typeclass lemmas | blocked | Function monotonicity, `cmp` and typeclass plumbing have no counterpart. |

## Ordered rings and fields (`Mathlib.Algebra.Order.Ring.*`, `Order.GroupWithZero.Basic`, `Order.ZeroLEOne`)

The `oRing` and `oField` section is in the main part of set.mm. An `oRing` only
gives `0 ≤ a → 0 ≤ b → 0 ≤ a * b`, so strict lemmas need extra hypotheses.

| Mathlib | Status | Note |
|---|---|---|
| `mul_nonneg`, `Left.mul_nonneg`, `Right.mul_nonneg` | exists | `orngmul` |
| `mul_self_nonneg` | exists | `orngsqr` |
| `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right` | exists | `ornglmulle`, `orngrmulle` |
| `zero_le_one` | exists | `orng0le1` |
| `mul_pos`, `mul_lt_mul_of_pos_left`, `mul_lt_mul_of_pos_right` | exists | `orngmullt`, `ornglmullt`, `orngrmullt`, stated for division rings. In a general `oRing` they fail when there are zero divisors. A version for `Domn` would be a possible generalization. |
| `mul_self_add_mul_self_nonneg` | not applicable | No longer in Mathlib. |
| `mul_nonneg_iff` | ported | `orngmulge0bi`, for `oRing` plus `DivRing`; false with zero divisors. |
| strict sign lemmas (`mul_neg_of_pos_of_neg`, `mul_pos_of_neg_of_neg`, `mul_lt_mul_of_neg_left`, `mul_self_pos`) | ported for division rings | `orngmullt0` … `orngsqrgt0`, stated with `R e. DivRing` as `orngmullt` is. A `Domn` version is still possible. |
| `inv_pos`, `inv_nonneg`, `inv_neg_iff`, `inv_nonpos`, `one_div_pos`, `div_pos`, `div_nonneg` | ported with a hypothesis | `ofldinvgt0` … `oflddvge0`; they need the inverted element or divisor nonzero. The proofs never use commutativity, so they could be restated for `oRing` plus `DivRing`. |
| note | generalized | The ported `orng0lt1`, `orngneg1lt0` assume `NzRing`; `orng0lt1` generalizes `ofldlt1`. |

## Associative algebras (`Mathlib.Algebra.Algebra.Defs`, `Algebra.Basic`)

set.mm's `AssAlg` no longer requires the scalar ring to be commutative, unlike
Mathlib's `Algebra`. The ported theorems do not assume it.

| Mathlib | Status | Note |
|---|---|---|
| `smul_mul_assoc`, `mul_smul_comm`, `smul_mul_smul_comm` | exists | `assaass`, `assaassr`, `assa2ass2` |
| `mul_smul_mul_comm` | reverse | Of `assa2ass2`. |
| `Algebra.smul_def` | reverse | Of `asclmul1`; the right-hand form is `asclmul2`. |
| `algebraMap_eq_smul_one` | exists | `asclval`, `asclfval` |
| `algebraMap.coe_zero`, `coe_one`, `coe_mul`, `coe_neg` | exists | `ascl0`, `ascl1`, `ascldimul`, `asclinvg` |
| `smul_pow` | exists | `assamulgscm` |
| `Algebra.commute_algebraMap_left`, `commute_algebraMap_right` | covered | Wrappers of the ported `asclmulcom`. |
| `algebraMap_smul`, `smul_algebra_smul_comm`, `smul_algebraMap` | blocked | Need modules over the algebra or scalar towers. |
| `algebraMap_injective`, `algebraMap_eq_zero_iff`, `algebraMap_eq_one_iff` | blocked | Need a faithful action. |
| `algebraMap.coe_sum`, `coe_prod` | ported | `asclgsum`, `asclgsummgp`; the product form assumes a `CRing` of scalars. |
| note | changed form | The ported `asclzrh` (`coe_natCast`) is stated for integers. |

## Ideals (`Mathlib.RingTheory.Ideal.Defs`, `Ideal.Lattice`, `Ideal.Span`)

set.mm's `LIdeal` are left ideals. Statements needing the other side use
`CRing` or two-sided ideals (`2Ideal`).

| Mathlib | Status | Note |
|---|---|---|
| `Ideal.zero_mem`, `add_mem`, `mul_mem_left`, `sub_mem` | exists | `lidl0cl`, `lidlacl`, `lidlmcl`, `lidlsubcl` |
| `Ideal.eq_top_iff_one` | exists | `lidl1el` |
| `Ideal.ne_top_iff_one` | reverse | Of `lidl1el`. |
| `Ideal.eq_top_of_isUnit_mem`, `span_eq`, `mem_span_singleton`, `span_singleton_le_span_singleton`, `span_singleton_eq_span_singleton`, `span_singleton_eq_top` | exists in a mathbox | `lidlunitel`, `rspidlid`, `ellpi`, `dvdsrspss`, `rspsnasso`, `unitpidl1`. Not usable from the main part and not re-proved. |
| `Ideal.subset_span`, `mem_span_singleton_self`, `span_one`, `span_zero`, `mem_span_singleton'` | exists | `rspssid`, `rspsnid`, `rsp1`, `rsp0`, `elrspsn` |
| `Ideal.mem_span` | exists | `rspvalint`, in intersection form. |
| `Ideal.mem_span_pair`, `span_insert_zero`, `span_sdiff_singleton_zero`, `span_pair_zero`, `span_pair_left_add`, `add_left`, `add_right`, `right_add`, `span_pair_neg`, `span_pair_sub_right'`, `sub_left`, `sub_right`, `sub_left'`, `mul_sub_mul_mem` | ported | `agent_idl2.py`. The scalar base of `ringLMod` is rewritten with `baseid`, `strfvi` and `rlmsca2`. |
| `Ideal.span_pair_add_right_mul` family (12 names including the `sub_*_mul` ones) | ported | `rspprmul1` to `4`, `rspprmulc1` to `4`, `rspprmsub1`, `2`, `rspprmsubc1`, `2` (`agent_idl3.py`); the `z * y` forms hold in any ring with left ideals. |
| `Ideal.span_pair_comm` | trivial | `prcom` with `fveq2i`. |
| `Ideal.span_insert_neg` | ported | `rspunneg`. |
| `Ideal.span_singleton_abs`, `span_insert_abs`, `span_pair_abs` | open | Need ordered rings. |
| `Ideal.mem_inf`, `mem_sInf`, `eq_top_of_isUnit_mem`, `span_eq`, `mem_span_singleton`, `span_singleton_le_span_singleton`, `span_singleton_eq_span_singleton`, `span_singleton_eq_top` | exists in a mathbox | `inlidl`, `intlidl`, `lidlunitel`, `rspidlid`, `ellpi`, `dvdsrspss`, `rspsnasso`, `unitpidl1`. Not usable from the main part and not re-proved. |
| `Ideal.span_union`, `span_insert`, `mem_span_insert'` | ported | `rspun`, `rspunsn`, `elrspsnun` (`agent_r17rsp.py`). |
| `Ideal.mem_iff_of_associated` | blocked | No associated-elements notion in the main part. |
| `Ideal.factors_decreasing` | hard | Strict ideal inclusion in a domain. |
| note | wider than Mathlib | `lidldvdscl`, `rspprdvds1`, `rspprdvds2` hold in any ring here, because both divisibility and ideals are left-sided in set.mm. |

## Categories (`Mathlib.CategoryTheory.Category.Basic`, `Iso`, `EpiMono`)

set.mm writes composition in the classical order and treats isomorphisms as a
set of morphisms with an inverse function, so the ports follow Mathlib's
unbundled `IsIso` lemmas. Lemmas about the bundled `X ≅ Y` structure have
nothing to map to.

| Mathlib | Status | Note |
|---|---|---|
| `Category.id_comp`, `comp_id`, `assoc`, `cancel_epi`, `cancel_mono` | exists | `catlid`, `catrid`, `catass`, `epii`, `moni` |
| `epi_of_epi_fac`, `mono_of_mono_fac` | covered | The ported `epicoepi`, `moncomon`. |
| `eq_of_comp_left_eq`, `id_of_comp_left_id`, `eq_of_comp_right_eq`, `id_of_comp_right_id` | ported | `agent_catext.py` (anchor `moncob`). |
| `Iso.hom_inv_id`, `inv_hom_id` | exists | `invcoisoid`, `isocoinvid` |
| `IsIso.inv_inv`, `IsIso.id`, `inv_id`, `comp_isIso` | exists | `invinv`, `idiso`, `idinv`, `isoco` |
| bundled `Iso.*` move lemmas | covered | The ported `IsIso` forms `isoinvcoeq`, `isocoinveq`, `invfveq`. |
| `IsIso.eq_inv_comp`, `eq_comp_inv`, `inv_eq_of_hom_inv_id` and relatives | reverse | Of the ported `isoinvcoeq`, `isocoinveq`, `isoinveq1`, `isoinveq2`. |
| `hom_inv_id_assoc`, `inv_hom_id_assoc`, `isIso_of_hom_comp_eq_id`, `isIso_of_comp_hom_eq_id`, `Iso.hom_eq_inv`, `epi_comp_iff_of_isIso`, `mono_comp_iff_of_isIso`, `cancel_iso_hom_right_assoc`, `cancel_iso_inv_right_assoc` | ported | `agent_cat2.py`. Names made by `reassoc` are accepted when used literally in Mathlib. |
| `Functor.mapIso`, `map_id`, `map_comp` | exists | `funciso`, `funcid`, `funcco` |
| split monos and epis | exists | `sectmon`, `sectepi`, `monsect`, `episect`, `sectco`, `funcsect` |
| `cube_lemma_of_epi`, `cube_lemma_of_mono` | open | Not attempted. |
| `Iso.ext`, `trans_assoc`, `homToEquiv` | not applicable | Bundled-structure lemmas. |
| note | names | `cancel_mono_id`, `cancel_mono_assoc_iff`, `mono_of_mono`, `mono_comp_iff_of_mono`, `IsIso.mono_of_iso` are generated duals not written at their declaration; the worker confirmed literal uses elsewhere in Mathlib. `epi_comp` and `IsIso.epi_of_iso` are instances in Lean. |

## Order of an element (`Mathlib.GroupTheory.OrderOfElement`)

set.mm's `( od ` G )` is `0` when no positive multiple is the identity, the same
convention as Lean's `orderOf`.

| Mathlib | Status | Note |
|---|---|---|
| `orderOf_eq_zero_iff`, `orderOf_pos_iff`, `IsOfFinOrder.*`, `finite_powers`, `infinite_powers` | blocked | No finite-order predicate; `( O ` A ) e. NN` plays its role. The ported `odeq0` covers `orderOf_eq_zero_iff'`. |
| `pow_orderOf_eq_one` | exists | `odid` |
| `orderOf_dvd_iff_pow_eq_one`, `pow_eq_one_iff_modEq` | exists | `oddvdsnn0` |
| `orderOf_dvd_of_pow_eq_one` | reverse | One direction of `oddvdsnn0`. |
| `pow_mod_orderOf`, `zpow_mod_orderOf` | exists in part | `odmodnn0`, `odmod` for positive order; `mod 0` is undefined in set.mm. |
| `orderOf_inv`, `orderOf_dvd_iff_zpow_eq_one`, `orderOf_dvd_sub_iff_zpow_eq_zpow` | exists | `odinv`, `oddvds`, `odcong` |
| `pow_eq_pow_iff_modEq` | exists for groups | `odcong`, and `mndodcong` for positive order. |
| `pow_inj_mod` (cancel monoids) | blocked | No cancellative monoid class. The finite-order form is ported as `mndodmodeq`. |
| `orderOf_submonoid`, `Subgroup.orderOf_coe` | exists | `submod`, `subgod` |
| `MulEquiv.orderOf_eq` | covered | An instance of the ported `odmhmf1`. |
| `exists_pow_eq_self_of_coprime` | exists for groups | `odbezout` |
| `orderOf_eq_prime` | reverse | One direction of the ported `odeqprm`. |
| `orderOf_dvd_of_mem_zpowers` | exists pointwise | `odmulg2` |
| `orderOf_eq_of_pow_and_pow_div_prime` | hard | Needs a prime factor of a quotient; not short. |
| `exists_pow_eq_pow_two_mul`, `orderOf_units` | ported | `mndmulg2mul`, `unitod` (anchored after `unitaddmul`). |
| `orderOf_neg_one`, `Units.orderOf_neg_one` | ported | `mgpodneg1`, `unitodneg1` (`agent_chr2.py`); nonzero ring, value `if ( C = 2 , 1 , 2 )`. |
| `Commute.orderOf_mul_dvd_lcm`, `orderOf_dvd_lcm_mul`, `orderOf_mul_dvd_mul_orderOf`, `orderOf_mul_eq_mul_orderOf_of_coprime` | hard | Need lcm arguments. |
| `orderOf_neg_one`, `orderOf_units` | ported | `mgpodneg1`, `unitod`. |
| note | changed form | `mndodinj` is a biconditional (Lean's `InjOn` is one direction). `odmulgcop`, `odinfmulgeq` are stated for groups. |

## Commuting elements (`Mathlib.Algebra.Group.Commute.Defs`, `Commute.Basic`, `Ring.Commute`)

set.mm has no `Commute` predicate. Ported lemmas carry an explicit hypothesis
`( X .+ Y ) = ( Y .+ X )`.

| Mathlib | Status | Note |
|---|---|---|
| `Commute.right_comm`, `Commute.left_comm`, `Commute.mul_mul_mul_comm` | exists | `mnd32g`, `mnd12g`, `mnd4g` |
| `Commute.self_zpow`, `Commute.zpow_self`, `Commute.zpow_zpow_self` | exists | `mulgaddcom`, the ported `mulgcom` |
| `Commute.inv_right`, `Commute.inv_left` | exists in a mathbox | `grpcominv1`, `grpcominv2`. The `_iff` forms were ported as `grpcominvrb`, `grpcominvlb`. |
| `Commute.inv_inv`, `Commute.inv_left_self` | reverse | Of the ported `grpcominvinvb`, `grpaddinvcom`. |
| `Commute.refl`, `symm`, `symm_iff`, `one_right`, `one_left` | exists in effect | Trivial with `eqcom`, `mndlid`, `mndrid`. |
| `Commute.conj`, `Commute.div_mul_div_comm` | reverse | Of the ported `grpcomconjb`, `grpcomsub4`. |
| `Commute.div_right`, `Commute.div_left` | not found | Not in the two source files checked. |
| function-level commutation and regular-element lemmas | blocked | No such notions in set.mm. |
| ring forms (`Commute.add_right`, `sub_right`, `neg_right`, `neg_one_right` and the left forms) | ported | `ringcomaddr` … `ringcomneg1l` in `agent_ring2.py`. |
| note | changed form | `mndcomaddr`, `mndcomaddl` are stated for monoids (Mathlib: semigroups). `grpmulginvaddcom` is stated for integers (Mathlib: natural numbers). |

## Submodules, spans and module homomorphisms (`Mathlib.Algebra.Module.Submodule.*`, `LinearAlgebra.Span.Defs`, `Module.LinearMap.Defs`)

| Mathlib | Status | Note |
|---|---|---|
| `Submodule.zero_mem`, `add_mem`, `smul_mem`, `neg_mem`, `sub_mem` | exists | `lss0cl`, `lssvacl`, `lssvscl`, `lssvnegcl`, `lssvsubcl` |
| `Submodule.smul_mem_iff'`, `smul_mem_iff''` | covered | Group-action forms of the ported `lssvsclbu`. |
| note | overlap | The ported `lssgsumvscl` (`Submodule.sum_smul_mem`) generalizes the mathbox theorem `gsumlsscl`. |
| `subset_span`, `span_mono`, `span_eq`, `span_span` | exists | `lspssid`, `lspss`, `lspid`, `lspidm` |
| `span_singleton_le_iff_mem`, `mem_span_singleton_self`, `mem_span_singleton` | exists | `ellspsn5b`, `lspsnid`, `ellspsn` |
| `span_insert_zero`, `span_empty`, `span_zero_singleton`, `span_singleton_eq_bot` | exists | `lspun0`, `lsp0`, `lspsn0`, `lspsneq0` |
| `span_union`, `span_insert` | exists | `lsmsp2` (the span of a union is the subspace sum). |
| `span_univ`, `span_inter` | ported | `lspbas`, `lspin` (`agent_o21lsp.py`). |
| `span_le`, one direction | exists | `lspssp`; the equivalence was ported as `lspssb`. |
| `span_smul_le`, `span_eq_closure`, `span_induction`, `span_nat_eq`, `span_int_eq` | blocked | Pointwise scalar multiples of sets, submonoid closure or induction principles. |
| `mem_span_pair` | exists | `lspprel`. |
| `mem_span_insert'`, `mem_span_triple` | ported | `lspsnunel2`, `lsptpel`. |
| `LinearMap.ker_smul`, `ker_smul'` | blocked | No natural notation for a scalar multiple of a homomorphism. |
| `LinearMap.map_smul` | exists | `lmhmlin` |
| `LinearMap.map_smul_inv`, `map_smul_of_tower` | blocked | Need semilinear maps or scalar towers. |
| `LinearMap.ker_eq_bot'`, `ker_eq_bot` | exists | `ghmf1`, `kerf1ghm` through `lmghm`. |
| `LinearMap.sub_mem_ker_iff` | reverse | Of `ghmeqker`. |
| `LinearMap.mem_ker`, `Submodule.mem_map`, `mem_comap`, `map_mono`, `comap_mono`, `ker_comp`, `map_le_iff_le_comap` | exists (generic) | Image and preimage lemmas; `lmhmima`, `lmhmpreima`, `lmhmkerlss` give closure. |
| `Submodule.map_bot`, `map_span` | exists | The ported `ghmima0` through `lmghm`, and `lmhmlsp`. |
| `LinearMap.ker_smul`, `ker_smul'` | open | Need the pointwise scalar multiple of a homomorphism over a field. |
| `comp_apply`, `ext`, `copy_*`, `restrictScalars_*` | not applicable | Bundling or generic function facts; `lmhmco` gives closure. |

## Topology (`Mathlib.Topology.Closure`, `Topology.Basic`, `Topology.Continuous`)

The main part of set.mm already has nearly all of the core interior, closure and
continuity theory. The gaps were inclusions for unions and intersections,
iff-characterizations, the closure and interior idempotence identities and the
"maps into" forms of continuity. A few lemmas exist only in mathboxes.

| Mathlib | Status | Note |
|---|---|---|
| `interior_subset`, `subset_closure`, `interior_maximal`, `closure_minimal`, `isOpen_interior`, `isClosed_closure` | exists | `ntrss2`, `sscls`, `ssntr`, `clsss2`, `ntropn`, `clscld` |
| `interior_mono`, `closure_mono`, `interior_inter`, `interior_interior`, `closure_closure` | exists | `ntrss`, `clsss`, `ntrin`, `ntridm`, `clsidm` |
| `interior_empty`, `interior_univ`, `closure_empty`, `closure_univ` | exists | `ntr0`, `ntrtop`, `cls0`, `clstop` |
| `IsOpen.interior_eq`, `interior_eq_iff_isOpen`, `IsClosed.closure_eq`, `closure_eq_iff_isClosed`, `closure_subset_iff_isClosed` | exists | `isopn3i`, `isopn3`, `cldcls`, `iscld3`, `iscld4` |
| `isClosed_of_closure_subset`, `IsClosed.closure_subset`, `notMem_of_notMem_closure` | reverse | One direction of `iscld4`, or the contrapositive of `sscls`. |
| `closure_eq_compl_interior_compl`, `interior_eq_compl_closure_compl`, `interior_compl`, `closure_compl` | exists | `clsval2`, `ntrval2`, `ntrdif`, `clsdif` |
| `mem_closure_iff`, `isOpen_iff_forall_mem_open` | exists | `elcls`, `elcls2`, `eltop2` |
| `closure_union` | exists | `clsun`, in a mathbox, so not usable from the main part. |
| `closure_inter_subset` | covered | Same statement as the ported `clsin`. |
| `interior_iInter_subset`, `interior_iInter₂_subset` | blocked | An indexed intersection with a bound index runs into a distinct-variable condition of `ssiin`. Only the `sInter` form was ported (`ntrint`). |
| `IsOpen.inter`, `isOpen_sUnion`, `IsOpen.union`, `IsClosed.union`, `IsClosed.inter`, `isClosed_sInter`, `IsOpen.sdiff`, `isClosed_compl_iff` | exists | `inopn`, `uniopn`, `unopn`, `uncld`, `incld`, `intcld`, `difopn`, `isopn2` |
| `Set.Finite.isOpen_sInter`, `Set.Finite.isClosed_sUnion`, `Set.Finite.isClosed_biUnion` | exists | `fiinopn`, `unicld`, `iuncld` |
| `subset_closure_inter_union_closure_compl_left/right` | blocked | Need `closure_union`, which exists only in a mathbox. |
| `Set.Finite.interior_biInter`, `Set.Finite.closure_biUnion` | hard | Need induction over finite sets. |
| `Disjoint` lemmas for closures and interiors | ported with an empty intersection | `ntrundisj`, `clsinntrun`, `clsinopn0`, `opnincls0`. The last two are contrapositives of one direction of the ported `clsinopnn0`. |
| `isOpen_iff_of_cover`, `TopologicalSpace.ext_iff_isClosed`, `isClosed_imp` | ported | `iunopnb`, `toponcldeq`, `cldrabim` (`agent_r17top.py`). |
| `interior_iInter_of_finite`, `Finset.interior_iInter`, `closure_iUnion_of_finite` | hard | Finite or indexed families. |
| neighborhood lemmas that are not filter statements (`mem_interior_iff_mem_nhds`, `interior_mem_nhds`, `IsOpen.mem_nhds_iff`, `subset_interior_iff_nhds`, `interior_eq_nhds'`) | ported | `ntrelnei`, `ntrnei`, `opnneipb`, `neipssntr`, `ntrrabnei`, with `( ( nei ` J ) ` { P } )`. |
| `mem_nhds_iff`, `mem_of_mem_nhds`, `IsOpen.mem_nhds`, `isOpen_iff_mem_nhds` | exists | `isneip`, `ssnei`, `opnneip`, `opnnei` |
| `nhds_basis_*`, `eventually_*`, `tendsto_*`, `nhdsWithin_*` | blocked | Filter statements. |
| all `frontier` lemmas | blocked | No frontier notion in the main part. |
| all `Dense` and `DenseRange` lemmas | blocked | No dense-set notion in the main part. |
| filter-based lemmas | blocked | Need filters in a form set.mm does not use here. |
| `continuous_def`, `IsOpen.preimage`, `continuous_iff_isClosed`, `IsClosed.preimage`, `Continuous.comp`, `continuous_id`, `continuous_const` | exists | `iscn`, `cnima`, `iscncl`, `cnclima`, `cnco`, `idcn`, `cnconst` |
| `image_closure_subset_closure_image` and its iff form | exists | `cnclsi`, `cncls` |
| `Continuous.closure_preimage_subset`, `preimage_interior_subset_interior_preimage` and its iff form | exists | `cncls2i`, `cnntri`, `cnntr` |
| `continuous_iff_continuousAt`, `Continuous.continuousAt` | exists | `cncnp`, `cncnpi` |
| `Continuous.iterate` | hard | Needs induction. |
| possible overlap | check | The mathbox has a generic `ntrcls*` operator theory that was not compared with the ported theorems. |

## Finite sums (`Mathlib.Algebra.BigOperators.*`)

set.mm writes a finite sum as `( G gsum F )`. Almost every basic Mathlib lemma
already exists; only a handful were missing.

| Mathlib | Status | Note |
|---|---|---|
| `Finset.sum_empty`, `sum_singleton`, `sum_insert`, `sum_pair`, `sum_const_zero` | exists | `gsum0`, `gsumsn`, `gsumunsn`, `gsumpr`, `gsumz` |
| `sum_add_distrib`, `sum_neg_distrib`, `sum_sub_distrib` | exists | `gsumadd`, `gsuminv`, `gsumsub` and their `mpt` forms |
| `sum_union`, `sum_const`, `mul_sum`, `sum_mul`, `sum_comm`, `sum_le_sum`, `sum_ite_eq`, `sum_subset` | exists | `gsumsplit`, `gsumconst`, `gsummulc2`, `gsummulc1`, `gsumcom`, `gsumle`, `gsummpt1n0`, `gsumres` |
| `sum_congr` | not applicable | Equality substitution, not a separate theorem. |
| `map_sum` for monoid and group homomorphisms | exists | `gsummhm`; the ring and module forms were ported as `gsumrhm`, `gsumlmhm`. |
| `Subgroup.sum_mem`, `Submonoid.sum_mem` | exists | `gsumsubgcl`, `gsumsubmcl` |
| `sum_insert_of_eq_zero_if_notMem` | ported | `gsummptunz2`. |
| note | names | `Finset.sum_eq_zero`, `sum_eq_single_of_mem`, `sum_nonpos` are generated by `@[to_additive]` from the product versions; the worker confirmed literal uses elsewhere in Mathlib. |

## Metric spaces (`Mathlib.Topology.MetricSpace.*`)

set.mm has no closed-ball operator. Closed balls appear through a hypothesis
`S = { z e. X | ( P D z ) <_ R }`, as in `blcld`, and the ported closed-ball
theorems are stated the same way.

| Mathlib | Status | Note |
|---|---|---|
| `dist_self`, `dist_comm`, `dist_triangle`, `dist_triangle_left`, `dist_triangle_right`, `dist_nonneg` | exists | `met0`, `metsym`, `mettri`, `mettri2`, `mettri3`, `metge0` |
| `abs_dist_sub_le`, `dist_dist_dist_le_left` | exists | `metrtri`, `msrtri` |
| `dist_eq_zero` | exists | `meteq0`, `xmeteq0` |
| `zero_eq_dist`, `eq_of_dist_eq_zero`, `dist_pos` | reverse | Of `meteq0`, `metgt0`. |
| `mem_ball`, `mem_ball_self`, `pos_of_mem_ball`, `nonempty_ball`, `mem_ball_comm` | exists | `elbl`, `blcntr`, `blgt0`, `xbln0`, `blcom` |
| `ball_subset_ball`, `ball_subset`, `ball_half_subset`, `ball_subset_ball'` | exists | `ssbl`, `blss2`, `blhalf` |
| `closedBall_subset_ball`, `ball_disjoint_ball` | exists | `blsscls2`, `bldisj` |
| `isOpen_ball`, `ball_mem_nhds`, `isOpen_iff`, `mem_nhds_iff` | exists | `blopn`, `blnei`, `elmopn2`, `neibl` |
| note | real radius | The ported `cblblinn0`, `blcblinn0`, `cblbldisj`, `blcbldisj` need a real closed-ball radius; with an infinite radius they fail for extended metrics. |
| `dist_triangle4_left`, `dist_triangle4_right` for extended metrics | ported as helpers | `xmettri4l`, `xmettri4r`; Mathlib has only `edist_triangle4` (ported as `xmettri4`). |
| `mem_of_closed'`, `isOpen_singleton_iff`, `closedBall_zero'` | ported | `metelcld`, `xmetsnopn`, `cbl0cls`. |
| `dist_le_Ico_sum_dist`, `dist_le_range_sum_dist` | hard | Need finite sums and induction. |
| `dist_congr_right`, `dist_congr_left` | ported | `psmetcongr1`, `psmetcongr2` (`agent_o21psm.py`); the general `dist_congr` is `metideq` in a mathbox. |
| sphere lemmas (`mem_sphere`, `sphere_subset_closedBall`, `sphere_disjoint_ball`, `ball_union_sphere`, `closedBall_sdiff_sphere`, `closedBall_sdiff_ball`, `isClosed_sphere`, `closure_sphere` and relatives) | ported | `agent_sph.py` (anchor `cbl0cls`), through a hypothesis `T = { z e. X | ( P D z ) = R }`. |
| `Metric.mem_closure_range_iff`, `denseRange_iff`, `dense_iff`, `cauchySeq_iff`, `continuousAt_iff'`, `continuous_iff'` | ported | `metelclsrn`, `metdensrn`, `metdens` (`agent_sph.py`); `cauf2`, `metcnpnei`, `metcnnei` (`agent_cau.py`, anchor `iscauf`). |
| `Isometry.*`, `IsometryEquiv` | blocked | `Ismty` exists only in a mathbox. |
| `Metric.isBounded_iff`, `isBounded_ball`, `IsCompact.isBounded` | blocked | `Bnd` and `TotBnd` exist only in a mathbox. |
| `Metric.continuous_iff`, `continuousAt_iff`, `uniformContinuous_iff`, `isClosed_closedBall`, `continuous_dist`, `Metric.tendsto_atTop`, `cauchySeq_iff'` | exists | `metcn`, `metcnp2`, `metucn`, `blcld`, `metdcn`, `lmmbr2`, `iscauf` |
| `Metric.dense_iff_iUnion_ball` | ported | `metdensiun` (`agent_metdens.py`). |
| `mem_closure_range_iff_nat`, `continuousOn_iff'` | open | About 45 steps, or a `nhdsWithin` statement. |
| `cauchySeq_bdd` | hard | Needs a maximum over a finite initial segment. |
| frontier lemmas | blocked | No frontier notion. |
| `nndist`/`edist` lemmas, uniformity lemmas | blocked | No such distances or uniformities in this form. |
| note | naming | The ported `bleq0` takes an extended real radius; set.mm would normally call that `xbleq0`. |

## Normal subgroups, cosets, quotient groups, subgroup sums (`Mathlib.Algebra.Group.Subgroup.*`, `GroupTheory.Coset.*`, `GroupTheory.QuotientGroup.Defs`)

A left coset is written `( { X } .(+) S )` with the subgroup sum, a right coset
`( S .(+) { X } )`. The coset relation is `( G ~QG S )`.

| Mathlib | Status | Note |
|---|---|---|
| `Subgroup.Normal.conj_mem`, `Normal.mem_comm_iff` | exists | `nsgconj`, `nsgbi` |
| `normal_of_isMulCommutative`, `normal_top`, `normal_bot`, `Normal.comap`, `Normal.map` | exists | `ablnsg`, `nsgid`, `0nsg`, `ghmnsgpreima`, `ghmnsgima` |
| `QuotientGroup.leftRel_apply`, `mk_one`, `mk_mul`, `mk_inv`, `mk_div` | exists | `eqgval`, `qus0`, `qusadd`, `qusinv`, `qussub` |
| `QuotientGroup.mk_pow` | covered | Special case of the ported `qusmulg`. |
| `QuotientGroup.mk_eq_one_iff`, `subsingleton_iff` | exists | `eqg0el` with `eqgid`; `qustriv`, `qustrivr` |
| `ker_mk'`, `mk_surjective`, `eq_class_eq_leftCoset`, `leftCoset_mem_leftCoset`, `leftCoset_assoc` | exists in a mathbox | `qusker`, `qusrn`, `quslsm`, `grplsmid`, `lsmssass` |
| `rightRel_apply`, `rightRel_eq_top` | blocked | No right coset relation in set.mm. |
| `normal_of_eq_cosets`, `normal_iff_eq_cosets` | ported | `lsmsnnsg`, `nsglsmsn` (converse of `lsmsncom`, through `isnsg` and `grpinvinv`). |
| `le_sup_left`, `le_sup_right`, `sup_le`, `closure_le`, `subset_closure`, `closure_mono` | exists | `lsmub1`, `lsmub2`, `lsmlub`, and generic `mrcsscl`, `mrcssid`, `mrcss` with `subgacs` |
| `mem_sup_of_normal_right`, `mem_sup_of_normal_left`, `mul_normal`, `normal_mul` | ported | `lsmnsgmrcel`, `lsmnsgmrcel2`, `lsmnsgmrc2`, `lsmnsgmrc` (`agent_ghmlsm.py`): the sum with a normal subgroup is the preimage of an image under the quotient map. |
| `conjugates_subset_normal`, `normalClosure` lemmas | blocked | No conjugacy class or normal closure notions. |
| note | changed form | `eqgeqex` holds for any subgroup (Mathlib: normal). `lsmssmrc` is a set inclusion (Mathlib: per element). |

## Compactness, connectedness, separation (`Mathlib.Topology.Compactness.Compact`, `Connected.*`, `Separation.*`)

Compactness and connectedness of a subset are stated for the subspace topology
`( J |`t S )`. set.mm's `Conn` allows the empty space, so it matches Mathlib's
`IsPreconnected`. Most basics already existed.

| Mathlib | Status | Note |
|---|---|---|
| `IsCompact.image`, `IsClosed.isCompact`, `isCompact_iff_finite_subcover`, `Set.Finite.isCompact_biUnion` | exists | `imacmp`, `cmpcld`, `cmpsub`, `fiuncmp` |
| finite intersection property forms | exists | `cmpfi`, `cmpfii` |
| `IsCompact.image_of_continuousOn` | blocked | No `ContinuousOn`. |
| cluster-point and filter lemmas about compactness | blocked | Filter statements. |
| `IsPreconnected.image`, `union`, `closure`, `subset_isClopen`, `IsClopen.eq_univ`, `isPreconnected_iUnion` | exists | `connima`, `unconn`, `clsconn`, `connsubclo`, `connclo`, `iunconn` |
| connected component lemmas | ported | Compared in `agent_ccmp.py` (`conncompdisj`, `conncompeq`, `conncompeqb`). |
| `isClosed_singleton`, `Set.Finite.isClosed`, `t2_separation`, `IsCompact.isClosed`, `T2Space.t1Space`, `T1Space.t0Space` | exists | `t1sncld`, `t1ficld`, `hausnei`, `hauscmp`, `haust1`, `t1t0` |
| `isClosed_singleton_inter` | ported | `t1sninc` (`agent_t1b.py`). |
| specialization, R0 and R1 lemmas | blocked | No such notions. |
| T0 characterizations | check | `t0sep`, `t0dist` were not compared in detail. |
| note | borderline | The ported `t1sepb` is `ist1-2` after contraposition. |

## Filters (`Mathlib.Order.Filter.*`)

A set.mm filter is always proper, so Mathlib's `NeBot` assumptions disappear and
nothing about the improper filter carries over. Mathlib orders filters by
reverse inclusion, so its `f ⊔ g` is set.mm's `( F i^i G )`.

| Mathlib | Status | Note |
|---|---|---|
| `univ_mem`, `mem_of_superset`, `inter_mem` | exists | `filtop`, `filss`, `filin` |
| `empty_notMem`, `nonempty_of_mem` | exists | `0nelfil`, `fileln0` |
| `compl_notMem` | exists | `fbncp` (stated for filter bases; use `filfbas`) |
| `exists_mem_subset_iff` | reverse | Of `elfilss`. |
| `mem_sup` | exists | `elin` with `( F i^i G )` (`infil`). |
| `congr_sets` | ported | `filcongr`, with the agreement set `{ x e. X | ( x e. A <-> x e. B ) }`. |
| `Even.neg_zpow` | ported | `eexpnegzd` (`agent_r17zpow.py`), for complex numbers with an integer exponent. |
| `mem_inf_iff`, `mem_inf_of_left`, `inter_mem_inf`, `mem_inf_principal` | blocked | No meet of filters in set.mm. |
| `empty_mem_iff_bot`, `NeBot` lemmas | blocked | No improper filter. |
| `mem_principal`, `mem_pure` | blocked | No principal or pure filter notion. |
| `biInter_mem`, `iInter_mem` | blocked | No indexed intersection lemmas for filters. |
| `Ultrafilter.compl_mem_iff_notMem`, `Ultrafilter.union_mem_iff` | reverse | Of `ufilb`, `ufprim`. |
| `Ultrafilter.mem_or_compl_mem` | exists | `ufilss` |
| `Ultrafilter.unique`, `Ultrafilter.eq_of_le`, `Ultrafilter.exists_le`, `Ultrafilter.of_le` | exists | `ufilmax`, `isufil2`, `filssufil`, `ufli` |
| `Ultrafilter.em`, `eventually_*`, `frequently_*` | blocked | No `Eventually` or `Frequently` in set.mm. |
| `Filter.image_mem_map`, `mem_map_iff_exists_image`, `map_mono`, `map_id`, `map_map` | exists | `imaelfm`, `elfm`, `fmss`, `fmid`, `fmco` |
| `Filter.map_principal`, `map_pure` | ported | `fmfgsn`, `fmfgsnsn` (`agent_o21fm.py`); set.mm filters are proper, so the set must be nonempty. |
| `Filter.map_const` | open | Needs the `elfm` characterisation, about 30 steps. |
| `comap` lemmas, `map_le_iff_le_comap` | blocked | No `comap` in set.mm. |
| note | borderline | The ported `ufilb2` is `ufilb` with the negation on the other side. |

## Group actions (`Mathlib.Algebra.Group.Action.*`, `GroupTheory.GroupAction.*`)

Ported in `agent_gact.py` (anchor `orbsta2`). Orbits are written `[ A ] .~`
with the relation hypothesis of `gaorb`.

| Mathlib | Status | Note |
|---|---|---|
| `one_smul`, `mul_smul`, `smul_left_cancel_iff` | exists | `gagrpid`, `gaass`, `galcan` |
| `smul_smul` | reverse | Of `gaass`. |
| `smul_left_cancel` | reverse | One direction of `galcan`. |
| `smul_eq_iff_eq_inv_smul`, `eq_inv_smul_iff` | reverse | Of `gacan` and of the ported `gainveq`. |
| `MulAction.bijective`, `MulAction.injective` | exists | `gapm` |
| `MulAction.orbitRel` is an equivalence relation | exists | `gaorber` |
| `MulAction.mem_fixedPoints`, `mem_fixedBy` | exists in a mathbox | `isfxp`, `fxpgaval`; not usable in the main part. |
| `mem_fixedPoints'`, `subsingleton_orbit_iff_mem_fixedPoints`, `mem_fixedPoints_iff_card_orbit_eq_one` | blocked | No fixed point set in the main part. |
| `MulAction.smul_orbit`, `smul_orbit_subset` | ported | `gaorbima` (`agent_gact3.py`). |
| `mapsTo_smul_orbit`, `MulAction.orbit_smul_subset` | covered | By the ported `gaorbcl`, `gaorbga`. |
| `orbit_subgroup_subset`, `mem_orbit_of_mem_orbit_subgroup` | ported | `gaorbsubgss`, `gaorbsubg` (`agent_gact2.py`). `orbitRel_subgroup_le` was not found in current Mathlib. |
| `stabilizer_smul_eq_stabilizer_map_conj`, `stabilizerEquivStabilizer*` | hard | Conjugate subgroups or isomorphisms between stabilizers. |
| `orbit_eq_univ`, `pretransitive_iff_*` | blocked | No transitive action predicate in set.mm. |

## Division mixed with addition and negation, subfields (`Mathlib.Algebra.Field.Basic`, `Ring.Basic`, `Field.Subfield.*`)

Ported in `agent_dvadd.py` (anchor `fld1dvmcan`) and `agent_sdrg2.py` (anchor
`sdrgint`). Lean allows a zero divisor because `0⁻¹ = 0`; the ports assume the
divisor is a unit or nonzero.

| Mathlib | Status | Note |
|---|---|---|
| `add_div`, `sub_div`, `div_sub_div_same` | exists / reverse | `dvrdir`, `dvrsubdir` |
| `one_add_div`, `div_add_one`, `one_sub_div`, `div_sub_one` | reverse | Of the ported `dvraddidl`, `dvraddidr`, `dvrsubidl`, `dvrsubidr`. |
| `add_div_eq_mul_add_div`, `add_div'`, `div_add'`, `sub_div'` | exists | `dvrladd`, `dvrradd`, `dvrlsub` (unit divisor in a ring) |
| `neg_div'`, `neg_div` | exists / reverse | `dvrneg` |
| `div_neg_eq_neg_div` | covered | Same statement as the ported `dvrneg2`. |
| `neg_inv`, `self_eq_inv₀` | reverse | Of the ported `unitinvneg`, `drnginveqid`. |
| `one_div_neg_eq_neg_one_div`, `one_div_neg_one_eq_neg_one` | covered | Instances of `dvrneg2`, `dvridneg`. |
| `inv_eq_self₀` | ported with a hypothesis | `drnginveqid` assumes `X =/= .0.`; the zero case relies on `0⁻¹ = 0`. |
| `isSelfInv_*`, `isSelfNeg_inv_iff` | blocked | No such predicates in set.mm. |
| `Commute.div_add_div`, `div_sub_div`, `one_div_add_one_div`, `inv_add_inv`, `inv_sub_inv` | ported | `dvrcomadd`, `dvrcomsub`, `dvrcom1add`, `unitcominvadd`, `unitcominvsub` (`agent_dvadd2.py`); units of a ring, commuting as equations. |
| `add_self_div_two`, `add_halves`, `sub_half`, `half_sub` | ported | `dvr2self`, `dvrhalves`, `dvrsubhalf`, `dvrhalfsub`, with `( .1. .+ .1. ) e. U`. |
| `Subfield.inv_mem`, `Subfield.div_mem` | exists in a mathbox | `sdrginvcl`, `sdrgdvcl` |
| `Subfield.coe_add`, `coe_mul`, `coe_sub`, `coe_neg`, `coe_zero`, `coe_one` | exists | Subring facts through `sdrgsubrg`. |
| `Subfield.intCast_mem` | covered | `subrgzrhcl` with `sdrgsubrg`. |
| `Subfield.zpow_mem`, `ratCast_mem`, `qsmul_mem` and similar | blocked | No integer powers or rational casts in a general division ring. |
| `Subfield.mem_inf`, `coe_inf` | covered | Helper `sdrgin` with `elin`. |
| `Subfield.comap`, `map` | ported (constructions) | `sdrgpreima`, `sdrgima` (`agent_sdrgima.py`). Membership and lattice lemmas for them are open. |

## Full and faithful functors, initial and terminal objects, natural transformations (`CategoryTheory.Functor.FullyFaithful`, `Limits.Shapes.IsTerminal`, `NatTrans`)

Ported in `agent_full.py` (anchor `ffthiso`), `agent_termo.py` (anchor
`termoeu1w`) and `agent_nat.py` (anchor `fucid`).

| Mathlib | Status | Note |
|---|---|---|
| `Functor.map_injective`, `map_injective_iff` | exists | `fthf1`, `fthi` |
| `Functor.map_surjective`, `map_preimage` | exists | `fullfo`, `fulli` |
| `Faithful.comp`, `Full.comp`, `Full.id`, `Faithful.id` | exists | `cofth`, `cofull`, `idffth` |
| `isIso_of_fully_faithful` | exists | `ffthiso` |
| `Functor.mono_of_mono_map`, `epi_of_epi_map` | exists | `fthmon`, `fthepi` |
| `Functor.map_mono`, `PreservesMonomorphisms` | not applicable | Not a set.mm notion. |
| `Faithful.of_iso`, `Full.of_iso`, `Faithful.of_comp_iso`, `Faithful.div` | open | Need natural isomorphisms of functors. |
| `Functor.isSplitEpi_iff` | ported | `ffthsplitepi` (`agent_full2.py`). |
| `IsTerminal.from_self`, `IsInitial.to_self` | exists | `termoid`, `initoid` |
| `IsTerminal.comp_from`, `IsInitial.to_comp` | covered | Instances of the ported `termohomeq`, `initohomeq`. |
| `IsTerminal.uniqueUpToIso`, `IsInitial.uniqueUpToIso` | exists | `termoeu1`, `initoeu1` |
| `NatTrans.naturality`, `vcomp_app` | exists | `nati`, `fuccoval` |
| `NatTrans.congr_app` | trivial | An instance of `fveq1`. |

## Quotient rings (`Mathlib.RingTheory.Ideal.Quotient.Defs`, `Quotient.Basic`)

Ported in `agent_qusr.py` (anchor `lpigen`). `quslidleq`, `quslidleq0`,
`qusrspsneq0`, `qusrspsn0` hold for left ideals in any ring; the ones about the
unity need two-sided ideals.

| Mathlib | Status | Note |
|---|---|---|
| `Ideal.Quotient.mk_eq_mk_iff_sub_mem` | covered | Same statement as `Ideal.Quotient.eq` (`quslidleq`). |
| `Quotient.ring`, `commRing`, `mk` as a homomorphism, `mk_mul`, `one` | exists | `qusring`, `qus2idrng`, `quscrng`, `qusrhm`, `qusmul2idl`, `qusmulcrng`, `qus1` |
| `Quotient.isDomain_iff_prime` | exists | `qsidom`, commutative rings only. |
| `Quotient.mk_surjective` | exists in a mathbox | `qusrn` |
| `Quotient.subsingleton_iff` | ported with a hypothesis | `qus1elb` (`agent_qusr2.py`); two-sided ideal. |
| `Quotient.lift`, `factor`, `quotEquivOfEq` lemmas | blocked | No lift construction for quotient rings in the main part. |
| `maximal_ideal_iff_isField_quotient`, `exists_inv` | exists in a mathbox | `qsfld`, `qsdrng` |

## Prime ideals (`Mathlib.RingTheory.Ideal.Prime`)

Ported in `agent_prmidl.py` (anchor `2idlmcl`). set.mm's `PrmIdeal` is prime in
the ideal-wise sense, which matches Mathlib's element-wise `IsPrime` only in
commutative rings, so the element lemmas are ported for `CRing`.

| Mathlib | Status | Note |
|---|---|---|
| `Ideal.isPrime_iff`, `IsPrime.ne_top`, `IsPrime.mem_or_mem`, `IsPrime.mul_notMem` | exists | `isprmidlc`, `prmidlnr`, `prmidlc`, `prmidlc2` |
| `isPrime_bot`, `IsDomain.of_bot_isPrime` | exists | `prmidl0`, commutative rings only. |
| `primeCompl`, `mem_primeCompl_iff` | exists | `prmidlsubm` |
| `not_isPrime_iff` | ported | `nprmidlc` (`agent_prmidl2.py`), `CRing`. |
| `sInfPrimeCompl` lemmas, `primeCompl_bot` | blocked | No counterpart. |

## Subspaces, bases, homeomorphisms (`Mathlib.Topology.Constructions`, `Topology.ContinuousOn`, `Topology.Bases`, `Topology.Homeomorph.*`)

Ported in `agent_rest.py` (anchor `cnrest2r`), `agent_hmeo.py` (anchor
`cmphaushmeo`) and `agent_bas.py` (anchor `neissex`). Mathlib's
`ContinuousOn f s` is written `( F |` A ) e. ( ( J |`t A ) Cn K )`.

| Mathlib | Status | Note |
|---|---|---|
| `isOpen_induced_iff`, `IsOpen.preimage_val`, `IsOpen.image_val`, `isClosed_induced_iff`, `IsClosed.image_val` | exists | `elrest`, `elrestr`, `restcld`, `restopn2`, `restcldr` |
| `continuous_codRestrict_iff`, `Continuous.subtype_mk`, `Continuous.codRestrict` | exists | `cnrest2`, `cnrest2r` |
| `Continuous.restrict` | exists in a mathbox | `cnres2` |
| `Continuous.continuousOn`, `continuousOn_univ`, `ContinuousOn.union_of_isClosed` | exists | `cnrest`, `restid`, `paste` |
| subspace of a subspace | exists | `restabs`, `restco` |
| embedding and inducing lemmas | blocked | No embedding or inducing notion. |
| closure in a closed subspace, interior in an open subspace | blocked | Mathlib only has embedding forms; `closure_subtype` is ported as `restclsel`. |
| `isOpen_iff_of_cover` | ported | `iunopnb` (`agent_r17top.py`, with `toponcldeq`, `cldrabim`). |
| `continuousOn_open_iff`, `continuousOn_iff_isClosed`, `ContinuousOn.comp`, `continuousOn_singleton` | ported | `cnrestopnb`, `cnrestcldb`, `cnrestco`, `cnrestsn` (`agent_rest2.py`, anchor `cndis`). |
| `IsTopologicalBasis.isOpen_iff`, `.isOpen`, `.open_eq_sUnion`, `.exists_subset_of_mem_open`, `.mem_closure_iff`, `.continuous_iff`, `.sdiff_empty`, `isTopologicalBasis_of_isOpen_of_nhds`, `isTopologicalBasis_opens`, `.of_isOpen_of_subset` | exists | `eltg2b`, `bastg`, `eltg3`, `tg2`, `elcls3`, `tgcn`, `basdif0`, `basgen2`, `topbas`, `2basgen` |
| `IsTopologicalBasis.isOpenMap_iff`, `.dense_iff`, `.nhds_hasBasis`, `.open_eq_iUnion` | blocked | No open maps, dense sets, filter bases here. |
| `IsTopologicalBasis.finite_sUnion`, `isTopologicalBasis_singleton_empty` | open | No clean form found. |
| `Homeomorph.isOpen_image`, `isClosed_image`, `image_closure`, `image_interior`, `trans`, `refl`, `symm` | exists | `hmeoopn`, `hmeocld`, `hmeocls`, `hmeontr`, `hmeoco`, `idhmeo`, `hmeocnv` |
| `Homeomorph.isOpen_preimage`, `isClosed_preimage`, `preimage_closure`, `preimage_interior` | reverse | The image forms applied to `hmeocnv`. |
| `Homeomorph.isConnected_image`, `isConnected_preimage` | covered | Ported as `hmeoconn`, `hmeocnvconn` (`Conn` is preconnected). |
| `IsOpenMap`, `IsClosedMap`, `IsHomeomorph`, sigma-compact lemmas | blocked | No such notions in the main part. |

## Centralizers, centers and conjugation (`Mathlib.Algebra.Group.Center`, `GroupTheory.Subgroup.Centralizer`, `Algebra.Group.Conj`)

Ported in `agent_cntz.py` (anchor `cntrnsg`), `agent_cntz2.py` (anchor
`cntzcmnf`) and `agent_conj.py` (anchor `conjnsg`). Conjugation is written
`( ( A .+ B ) .- A )` and the normalizer as in `elnmz`.

| Mathlib | Status | Note |
|---|---|---|
| `mem_centralizer_iff`, `mem_center_iff` families | exists | `elcntz`, `cntzel`, `elcntzsn`, `elcntr`, `cntri` |
| `centralizer_subset`, `le_centralizer_iff`, `centralizer_univ`, `centralizer_eq_univ`, `centralizer_eq_iInf` | exists | `cntz2ss`, `cntzrec`, `cntrval`, `cntzcmn`, `cntziinsn` |
| `centralizer_union` | exists in a mathbox | `cntzun` |
| `Set.center_eq_univ`, `center_eq_top` | exists / reverse | `cmnbascntr` |
| `normal_of_le_center` | exists | `cntrsubgnsg`, `cntrnsg` |
| `conj_injective`, `Subgroup.Normal.conj_mem` | exists | `conjghm`, `nsgconj`, `conjsubg`, `conjnmz` |
| `mem_centralizer_iff_commutator_eq_one` | blocked | No commutator element notation in the main part. |
| `normalizer_singleton` | open | Long with the `elnmz` form. |
| `center_eq_iInf`, `map_center_le_center`, `comap_center_le_center` | ported | `cntriin`, `ghmcntr`, `ghmcntr2` (`agent_cntz3.py`). |
| `IsMulCentral`, `IsConj`, `ConjClasses`, product and opposite forms | blocked | No such notions in the main part. |

## Submonoids and monoid homomorphisms (`Mathlib.Algebra.Group.Submonoid.*`, `Hom.Defs`, `Hom.Basic`)

Ported in `agent_subm.py` (anchor `submacs`), `agent_subm2.py` (anchor
`cycsubm`) and `agent_mhm.py` (anchor `ghmplusg`). Constructions (`comap`,
`mrange`, `mker`, `subtype`, `inclusion`, `mrangeRestrict`, `MonoidHom.mul`)
are helpers without a Mathlib theorem name.

| Mathlib | Status | Note |
|---|---|---|
| `Submonoid.one_mem`, `mul_mem`, `pow_mem`, `list_prod_mem`, `prod_mem` | exists | `subm0cl`, `submcl`, `submmulgcl`, `gsumwsubmcl`, `gsumsubmcl` |
| closure basics (`mem_closure`, `subset_closure`, `closure_le`, `closure_mono`, `closure_eq`, `closure_union`) | exists | Generic `mrc...` lemmas with `submacs`. |
| `closure_induction`, `closure_eq_mrange` | exists | `mndind`, `gsumwspan` |
| `mem_powers`, `mem_powers_iff` | exists | `cycsubmcl`, `cycsubmel`, `cycsubm` |
| `powers_eq_closure` | reverse | Of the ported `mrcsubmsn`. |
| `mem_map`, `mem_comap`, `map_map`, `comap_comap` and similar | exists | Generic image and preimage lemmas. |
| `map_exists_right_inv`, `map_exists_left_inv`, `map_mul_eq_one` | exists | `mhmrinvex`, `mhmlinvex`, `mhmaddeq0` |
| `mem_sup`, `sup_eq_range`, `mem_closure_pair`, `Submonoid.prod` | open | Need submonoid joins or products of structures. |

## Normed groups, rings, modules (`Mathlib.Analysis.Normed.*`)

Ported in `agent_nmgrp.py` (anchor `nmgt0`) and `agent_nrgexp.py` (anchor
`nmdvr`). A set.mm normed ring has a multiplicative norm, so `norm_mul_le` and
`norm_pow_le` are weaker than what exists.

| Mathlib | Status | Note |
|---|---|---|
| `dist_eq_norm`, `norm_sub_rev`, `norm_neg`, `norm_add_le`, `norm_sub_le`, `norm_nonneg`, `norm_zero`, `norm_eq_zero` | exists | `ngpds`, `nmsub`, `nminv`, `nmtri`, `nmmtri`, `nmge0`, `nm0`, `nmeq0` |
| `dist_zero_right`, `norm_pos_iff` | reverse | Of `nmval`, `nmgt0`. |
| `abs_norm_sub_norm_le`, `norm_sub_norm_le`, `dist_norm_norm_le` | exists | `nmrtri`, `nm2dif` |
| `dist_add_left`, `dist_add_right`, `dist_neg_neg`, `dist_sub_right` | exists | `ngplcan`, `ngprcan`, `ngpinvds`, `ngpsubcan` |
| `dist_sub_left`, `dist_sub_sub_le` | naming | Generated names never used literally in Mathlib. |
| `mem_closedBall_iff_norm`, `mem_closedBall_zero_iff`, `norm_le_of_mem_closedBall`, `mem_sphere_iff_norm`, `norm_le_norm_add_const_of_dist_le` | ported | `agent_nmcbl.py` (anchor `nmsuble0`). |
| `norm_add₄_le`, `dist_le_norm_add_norm`, `eq_of_norm_sub_le_zero` | ported | `nmtri4`, `ngpdsle`, `nmsuble0` (`agent_nmgrp2.py`). |
| `norm_mul`, `norm_one`, `norm_inv`, `norm_div`, `norm_smul` | exists | `nmmul`, `nm1`, `nminvr`, `nmdvr`, `nmvs` |
| `norm_pow` | ported | `nmexp` needs `NzRing`; mathbox `abvexp` has the absolute value form. |
| `norm_zpow` | blocked | No integer powers in division rings. |

## Topological groups (`Mathlib.Topology.Algebra.Group.*`, `Monoid.*`)

Ported in `agent_tgp.py` (anchor `tgplacthmeo`).

| Mathlib | Status | Note |
|---|---|---|
| `continuous_mul`, `Continuous.mul`, `continuous_const_mul`, `Homeomorph.mulLeft` | exists | `tmdcn`, `cnmpt1plusg`, `tmdlactcn`, `tgplacthmeo` |
| `continuous_inv`, `Homeomorph.inv`, `continuous_pow`, `continuous_zpow` | exists | `tgpinv`, `grpinvhmeo`, `tmdmulg`, `tgpmulg` |
| `Subgroup.isClosed_of_isOpen`, `topologicalClosure`, `t2Space_iff_one_closed` | exists | `opnsubg`, `clssubg`, `clsnsg`, `tgphaus` |
| `isOpenMap_mul_left` and similar | blocked | No open-map notion; image forms were ported. |
| `IsOpen.mul_left`, `IsOpen.mul_right`, `IsOpen.div_left` | hard | No lemma writes `( S .(+) U )` as a union of translates; about 50 steps directly. |
| `IsCompact.inv`, `IsCompact.image_of_continuousOn`, `IsPreconnected.image` | ported | `tgpinvcmp`, `cnrestcmp`, `cnrestconn`. |
| separation, compactness and connectedness preserved by homeomorphisms | exists | `haushmph`, `t0hmph`, `t1hmph`, `reghmph`, `nrmhmph`, `cmphmph`, `connhmph` |

## Univariate polynomials (`Mathlib.Algebra.Polynomial.*`)

Ported in `agent_ply1coe.py` (anchor `ply1scleq`), `agent_evl1.py` (anchor
`evl1expd`) and `agent_deg1.py` (anchor `mon1pid`). Mathboxes hold several
polynomial facts (`coe1zfv`, `coe1vr1`, `coe1mon`, `deg1vr`, `evl1at0`,
`deg1pow`), which are not duplicated.

| Mathlib | Status | Note |
|---|---|---|
| `coeff_zero`, `coeff_add`, `coeff_sub`, `coeff_C_mul`, `coeff_X_pow_mul` | exists | `coe1z`, `coe1addfv`, `coe1subfv`, `coe1sclmulfv`, `coe1pwmulfv` |
| `C_0`, `C_1`, `C_add`, `C_sub`, `C_mul`, `C_neg`, `C_pow`, `C_inj` | exists | `ply1scl0`, `ply1scl1`, generic `ascl...` lemmas, `ply1scleq` |
| `degree_zero`, `degree_C`, `degree_one`, `degree_X_pow`, `degree_neg`, `degree_add_le`, `degree_sub_le`, `degree_smul_le`, `degree_mul` | exists | `deg1z`, `deg1scl`, `mon1pid`, `deg1pw`, `deg1invg`, `deg1addle`, `deg1suble`, `deg1vscale`, `deg1mul2` |
| `degree_X` | exists in a mathbox | `deg1vr` |
| `degree_pow_le` | ported | `deg1pwle2` (`agent_deg1b.py`), by induction; the multiple is written with `*e`. |
| `coeff_eq_zero_of_degree_lt`, `le_degree_of_ne_zero`, `degree_le_iff_coeff_zero` | exists | `deg1lt`, `deg1ge`, `deg1leb` |
| `leadingCoeff_zero`, `leadingCoeff_eq_zero` | blocked | The coefficient at `-oo` is not zero. |
| `leadingCoeff_one`, `leadingCoeff_X`, `coeff_mul_X_zero`, `coeff_X_mul_zero` | ported | `deg1idldg`, `deg1vr1ldg` (need `NzRing`), `coe1mulvr10`, `coe1vr1mul0`. |
| `Monic.ne_zero`, `Monic.leadingCoeff` | exists | `mon1pn0`, `mon1pldg` |
| `IsRoot` facts | blocked | No root predicate; roots are `( `' ( O ` f ) " { .0. } )`. |

## Square matrices (`Mathlib.LinearAlgebra.Matrix.Defs`, `Data.Matrix.Diagonal`, `LinearAlgebra.Matrix.Determinant.Basic`)

Ported in `agent_mattpos.py` (anchor `mattposm`), `agent_dmattpos.py` (anchor
`scmatsrng1`) and `agent_mdetsc.py` (anchor `mdetmul`).

| Mathlib | Status | Note |
|---|---|---|
| `Matrix.add_apply`, `sub_apply`, `neg_apply`, `smul_apply`, `one_apply`, `mul_apply`, `ext_iff` | exists | `matplusgcell`, `matsubgcell`, `matinvgcell`, `matvscacell`, `mat1ov`, `matmulcell`, `eqmat` |
| `transpose_apply`, `transpose_transpose`, `transpose_one`, `transpose_smul`, `transpose_mul` | exists | `ovtpos`, `mattpostpos`, `mattpos1`, `mattposvs`, `mattposm` |
| `transpose_injective` | ported | `mattposf1` (`agent_r17tpos.py`). |
| `diagonal_apply`, `diagonal_zero`, `diagonal_one`, `diagonal_add` and the other `diagonal d` lemmas | blocked | No construction of a diagonal matrix from a vector; `DMat` is the set of diagonal matrices. |
| `diagonal_apply_ne`, `diagonal_mul_diagonal` | exists for `DMat` | `dmatelnd`, `dmatmul` |
| `det_one`, `det_transpose`, `det_mul`, `det_zero`, `det_diagonal` | exists | `mdet1`, `mdettpos`, `mdetmul`, `mdet0`, `mdetdiag` |
| row forms `det_zero_of_row_eq`, `det_updateRow_add`, `det_updateRow_smul` | exists | `mdetralt`, `mdetr0`, `mdetrlin`, `mdetrsca` |
| `det_zero_of_column_eq`, `det_eq_zero_of_column_eq_zero` | ported | `mdetcalt`, `mdetc0` (`agent_mdetc.py`), through `mdettpos`. |
| `det_updateCol_*` | open | Not attempted. |
| `det_pow`, `transpose_pow`, `transpose_sum` | hard | Induction or sums over matrices. |
| `det_neg_eq_smul`, `det_smul_of_tower`, right scalar multiplication | blocked | No counterpart for the actions involved. |

## Module homomorphism kernels and ranges, linear independence (`Mathlib.Algebra.Module.Submodule.Ker`, `Range`, `Map`, `Equiv.*`, `LinearAlgebra.LinearIndependent.*`)

Ported in `agent_lmhmk.py` (anchor `lmicsym`), `agent_lmhmlsm.py` (anchor
`lsmssspx`) and `agent_lindn0.py` (anchor `lsslinds`).

| Mathlib | Status | Note |
|---|---|---|
| `LinearEquiv.trans`, `symm` | exists | `lmimco`, `lmictra`, `lmimcnv`, `lmicsym` |
| `LinearEquiv.apply_symm_apply`, `symm_apply_apply` | exists | Generic `f1ocnvfv2`, `f1ocnvfv1` through `lmimf1o`. |
| `LinearMap.mem_range`, `range_eq_top`, `range_comp`, `range_comp_le_range`, `range_id`, `map_le_range`, `Submodule.map_top`, `comap_top`, `map_comap_le`, `le_comap_map` | exists | Generic image and preimage lemmas. |
| `LinearMap.disjoint_ker` | ported | `lmhmdisjker`. `Submodule.map_inf` for injective maps is the generic `imain`. |
| `LinearMap.ker_neg`, `range_neg` | blocked | No natural notation for the negative of a homomorphism. |
| `LinearIndependent.mono`, `map'`, `notMem_span` | exists | `lindsss`, `lindfres`, `lindfmm`, `lindsmm`, `lindfind2`, `lindsind2` |
| `LinearIndepOn.singleton`, `linearIndepOn_singleton_iff` | exists in a mathbox | `lindssn`, `lbslsat` |
| `Basis.span_eq`, `Basis.linearIndependent` | exists | `lbssp`, `lbslinds` |
| `LinearIndepOn.zero_notMem_image` | ported | `lindfima0`. |
| `linearIndepOn_insert` and relatives | open | Not attempted. |

## Integer casts, characteristic, integers mod n (`Mathlib.Data.Int.Cast.*`, `Algebra.CharP.*`, `Data.ZMod.Basic`)

Ported in `agent_zrh.py` (anchor `zrhpropd`), `agent_chr.py` (anchor `domnchr`)
and `agent_zn.py` (anchor `znrrg`). One map `ZRHom` serves both `Nat.cast` and
`Int.cast`, so the natural number forms are covered by the integer ones.

| Mathlib | Status | Note |
|---|---|---|
| `Int.cast_zero`, `Int.cast_one`, `RingHom.eq_intCast'` | exists | `zrh0`, `zrh1`, `zrhrhmb` |
| `Int.cast_neg`, `Int.cast_commute`, `map_intCast` | exists in a mathbox | `zrhneg`, `zrhcntr` (the equation form was ported as `zrhcom`), `rhmzrhval` |
| `zsmul_one` | reverse | Of `zrhmulg`. |
| `Int.cast_inj`, `Int.cast_eq_zero`, `ringChar.eq_zero`, `CharZero` facts | exists in a mathbox | `zrhchr`, `zrhker`, `zrhf1ker` |
| `AddMonoidHom.ext_int`, `MonoidHom.ext_int` | blocked | Only the ring case was ported (`zrhrhmeq`). |
| `CharP.cast_eq_zero`, `cast_eq_zero_iff`, `intCast_eq_intCast`, `char_is_prime_or_zero` | exists | `chrid`, `chrdvds`, `chrcong`, `domnchr` |
| `CharP.char_ne_one`, `ringChar_ne_one` | reverse | One direction of `chrnzr`. |
| `CharTwo.add_cancel_left`, `add_cancel_right`, `add_eq_zero`, `add_eq_iff_eq_add`, `two_nsmul` | ported | `chrtwoaddcanl`, `chrtwoaddcanr`, `chrtwoadd0b`, `chrtwoaddeq`, `chrtwomulg2` (`agent_chr2.py`). |
| `CharTwo.intCast_cases`, `intCast_eq_ite` | ported | `chrtwozrh01`, `chrtwozrhif` (`agent_chr3.py`); the natural number forms are covered. |
| `CharTwo.range_intCast`, `natCast_eq_mod` | ported | `chrtwozrhrn`, `chrtwozrhmod` (`agent_r17chr.py`). |
| `add_pow_char` and relatives | exists in a mathbox / hard | `freshmansdream` for commutative rings. |
| `ZMod.intCast_zmod_eq_zero_iff_dvd`, `intCast_eq_intCast_iff_dvd_sub`, `card`, `intCast_surjective`, `ringChar_zmod_n` | exists | `zndvds0`, `zndvds`, `znhash`, `znzrhfo`, `znchr` |
| `ZMod.val_*`, `ZMod.cast_*`, `ne_neg_self` | blocked | No `val` or lift map out of `Z/nZ`. |

## Neighborhoods, dense sets, limit points, products (`Mathlib.Topology.NhdsSet`, `Neighborhoods`, `Closure`, `DerivedSet`, `Perfect`, `ClusterPt`, `Constructions.SumProd`)

Ported in `agent_nei.py` (anchor `ntrrabnei`), `agent_dens.py` (anchor
`topssnei`), `agent_lp.py` (anchor `perfi`), `agent_perf.py` (anchor `t1sepb`)
and `agent_tx.py` (anchor `txconn`). A set neighborhood is
`s e. ( ( nei ` J ) ` t )`, a dense set is `( ( cls ` J ) ` S ) = X`,
`derivedSet` is `limPt`, and `Preperfect C` is `( J |`t C ) e. Perf`.

| Mathlib | Status | Note |
|---|---|---|
| `subset_interior_iff_mem_nhdsSet`, `mem_nhdsSet_iff_exists`, `IsOpen.mem_nhdsSet`, `subset_of_mem_nhdsSet`, `nhdsSet_mono` | exists | `neiint`, `isnei`, `opnneissb`, `opnneiid`, `ssnei`, `neiss` |
| `nhdsSet_inter_le` | exists in a mathbox | `neiin` |
| `nhdsSet_interior`, `nhdsSet_insert`, `exists_open_set_nhds` | covered | By the ported `opnneieq`, `neiuneq`, `neipsb`. |
| `bUnion_mem_nhdsSet`, `isOpen_singleton_iff_nhds_eq_pure` | ported | `neiiun`, `opnsnnei` (`agent_nei2.py`). |
| `mem_closure_iff_nhds`, `accPt_iff_nhds`, `isClosed_iff_accPt` | exists | `neindisj2`, `islp2`, `cldlp` |
| filter forms (`nhds_basis_*`, `eventually_*`, `nhdsWithin_*`) | blocked | Filter statements. |
| `dense_univ`, `not_isOpen_singleton` | exists | `clstop`, `maxlp`, `perfi` |
| `Dense.interior_compl`, `Dense.of_closure`, `Dense.closure`, `Dense.nonempty` | reverse | One direction of `densntrdif`, `densclsb`, `densn0`. |
| `DenseRange.dense_image`, `dense_of_mapsTo`, `DenseRange.comp`, `denseRange_subtypeVal`, `DenseRange.nonempty_iff`, `Continuous.range_subset_closure_image_dense`, `IsTopologicalBasis.dense_iff` | ported | `agent_dens2.py` (anchor `cnclsi`); a dense range is `( ( cls ` K ) ` ran F ) = Y`. |
| `Dense.induction` | ported | `densrabind` (`agent_r17dens.py`). |
| `derivedSet_mono`, `derivedSet_subset_closure`, `isClosed_iff_derivedSet_subset`, `closure_eq_self_union_derivedSet`, `derivedSet_closure` | exists | `lpss3`, `lpsscls`, `cldlp`, `clslp`, `lpcls` |
| `preperfect_iff_subset_derivedSet`, `IsOpen.preperfect`, `preperfect_iff_perfect_closure` | exists | `restperf`, `perfopn`, `perfcls` |
| `Continuous.image_derivedSet` | ported | `lpima`; `AccPt.map` is a filter statement. |
| `Perfect.splitting`, Cantor-Bendixson lemmas | hard | Long proofs or countability. |
| `continuous_fst`, `continuous_snd`, `Continuous.prodMk`, `continuous_swap`, `IsOpen.prod`, `IsClosed.prod`, `closure_prod_eq`, `isOpen_prod_iff`, `prod_mem_nhds` | exists | `tx1cn`, `tx2cn`, `txcnmpt`, `txswaphmeo`, `txopn`, `txcld`, `txcls`, `eltx`, `neitx` |
| `isOpen_prod_iff'`, `mem_nhds_prod_iff` | ported | `txopnb`, `neitxex` (`agent_tx2.py`). |
| `continuous_prodMap_iff` | hard | The reverse direction needs nonempty factors and section maps. |
| frontier lemmas, `isOpenMap_fst` | blocked | No frontier or open-map notion. |

## Images and preimages (`Mathlib.Data.Set.Image`, `Mathlib.Data.Set.Function`)

Ported in `agent_ima.py` (anchor `f1imapss`). set.mm is dense here; search by
statement shape in closed, inference and deduction forms before adding more.

| Mathlib | Status | Note |
|---|---|---|
| `image_preimage_eq_inter_range`, `image_preimage_eq` (surjective), `preimage_image_eq` (injective) | exists | `funimacnv`, `foimacnv`, `f1imacnv` |
| `image_inter`, `image_sdiff` (injective) | exists | `imain`, `imadif` |
| `image_subset_iff`, `MapsTo.image_subset` | exists | `funimass3`, `funimass2`, `funimass5` |
| `image_eq_image`, `image_subset_image_iff`, `InjOn` forms | exists | `f1imaeq`, `f1imass`, `f1imapss` |
| `preimage_sdiff`, `preimage_inter`, `preimage_union`, `preimage_mono` | exists | `difpreima`, `inpreima`, `unpreima`, `sspreima` |
| `image_union`, `image_empty`, `image_mono`, `image_comp`, `image_eq_empty` | exists | `imaundi`, `ima0`, `imass2`, `imaco`, `fnimaeq0`, `imadisj` |
| `image_singleton`, `image_pair` | exists | `fnsnfv`, `fnimapr` |
| `range_comp`, `range_comp_subset_range`, `image_univ`, `range_eq_univ` | exists | `rnco2`, `rncoss`, `imadmrn`, `dffo2` |
| `preimage_range`, `preimage_inter_range`, `preimage_singleton_nonempty`, `subset_preimage_image` | exists | `cnvimarndm`, `fimacnvinrn`, `inisegn0`, `dminss` |
| `Nonempty.preimage'`, `subset_image_sdiff` | exists in a mathbox | `preiman0`, `imadifss` |
| `image_preimage_inter`, `range_sdiff_image`, `image_inter_nonempty_iff`, `disjoint_image_right` | covered / reverse | Commuted or negated forms of the ported ones. |
| `insert_image_compl_eq_range`, `InjOn.comp`, `InjOn.image_inter` | ported | `fnimadifsn`, `funcnvresco`, `imainres` (`agent_ima2.py`); InjOn is `Fun `' ( F |` A )`. |
| `BijOn.comp` | ported | `f1oresco` (`agent_r17bij.py`). |
| `image_symmDiff`, subtype, `Sum`, `Option` lemmas | blocked | No matching notion in the main part. |

## Real numbers as an ordered field (`Mathlib.Algebra.Order.Field.Basic`, `Order.Ring.Abs`, `Order.Group.MinMax`, `Order.Monoid.Unbundled.MinMax`)

Ported in `agent_rofdiv.py` (anchor `lt2mul2divd`) and `agent_rofabs.py`
(anchor `abs3lemd`), in deduction form. The gaps were division by negative
numbers, squares against absolute values, and algebra of `if`-style max and
min. set.mm is very dense here; search by statement shape before adding more.

| Mathlib | Status | Note |
|---|---|---|
| `half_pos`, `half_lt_self`, `add_halves`, `sub_half`, `one_half_lt_one` | exists | `halfpos2`, `halfpos`, `2halves`, `subhalfhalf`, `halflt1` |
| `left_lt_add_div_two`, `add_div_two_lt_right` | exists | `avglt1`, `avglt2` |
| `one_div_le_one_div`, `one_div_lt_one_div`, `le_one_div`, `one_div_lt` | exists | `lerec`, `ltrec`, `lerec2`, `ltrec1` |
| `div_le_one`, `div_lt_one`, `one_le_div`, `one_lt_div` | exists | `divle1le`, `divlt1lt`, `divge1b`, `divgt1b` |
| `div_le_iff₀`, `le_div_iff₀` and strict forms | exists | `ledivmul`, `lemuldiv`, `ltdivmul`, `ltmuldiv` |
| `abs_sub_lt_iff`, `abs_sub_le_iff`, `abs_le`, `abs_lt` | exists | `absdiflt`, `absdifle`, `absle`, `abslt` |
| `abs_sub_abs_le_abs_sub`, `abs_mul`, `abs_div`, `abs_pow`, `sq_abs`, `sq_eq_sq_iff_abs_eq_abs` | exists | `abs2dif`, `absmul`, `absdiv`, `absexp`, `absresq`, `sqabs` |
| `max_le_iff`, `lt_min_iff`, `le_max_left`, `min_le_left` | exists | `maxle`, `ltmin`, `max1`, `max2`, `min1`, `min2` |
| primed `c * a` forms of the negative-divisor lemmas, `inv_le_inv_of_neg` | covered | Commuted or `( 1 / A )` forms of the ported ones. |
| `one_lt_div_of_neg`, `div_lt_one_of_neg`, `mul_le_mul_right_of_neg`, `mul_pos_iff`, `div_pos_iff`, `div_neg_iff`, `div_nonneg_iff`, `div_nonpos_iff` | ported | `agent_rofdiv2.py` (anchor `recltneg1d`); the division forms assume `B =/= 0`. |
| `mul_neg_iff`, `mul_nonneg_iff`, `mul_nonpos_iff`, `mul_lt_mul_right_of_neg`, `mul_self_nonneg`, `mul_self_eq_zero`, `mul_self_le_mul_self_iff`, `mul_self_inj` | exists | `mul2lt0bi`, `mulge0b`, `mulle0b`, `ltmulneg`, `msqge0`, `msq0d`, `le2msq`, `msq11` |
| `one_div_le_of_neg`, `le_one_div_of_neg`, `lt_one_div_of_neg`, `mul_le_mul_of_nonpos_of_nonpos` | ported | `lerec1negd`, `lerec2negd`, `ltrec2negd`, `lemul12negd` (`agent_rofdiv3.py`). `one_div_lt_of_neg` is the mathbox `ltdiv23neg`. |
| `min_neg_neg`, `max_sub_sub_right`, `min_sub_sub_right`, `min_mul_of_nonneg`, `max_div_div_right`, `min_div_div_right`, `max_comm`, `min_comm`, `le_max_iff`, `lt_max_iff`, `min_le_iff`, `min_lt_iff`, `max_le_max`, `min_le_min`, `abs_eq_self`, `abs_nonpos_iff`, `abs_eq_abs` | ported | `agent_rofmax.py` (anchor `absmaxdifled`). |
| `max_lt_max`, `neg_abs_le`, `abs_eq`, `abs_eq_neg_self`, `abs_le_max_abs_abs`, `abs_eq_max_neg`, `max_eq_left_iff`, `min_eq_left_iff`, `min_le_max`, `max_assoc`, `max_left_comm`, `max_min_distrib_left` | ported | `agent_rofmax2.py` (anchor `abseqabsd`). `min_max_distrib_left` is a generated name with no literal use. |
| `min_lt_min`, `le_abs`, `lt_abs` | naming | Generated names with no literal use found in Mathlib. |
| `sq_lt_one_iff_abs_lt_one`, `one_le_sq_iff_one_le_abs`, `one_lt_sq_iff_one_lt_abs` | ported | `sqabslt1d`, `sqabsge1d`, `sqabsgt1d`. |
| `abs_max_sub_max_le_max`, `abs_min_sub_min_le_max` | ported | `absmax2difled`, `absmin2difled`. |
| `div_nonneg_of_nonpos`, `div_le_one_of_ge` | blocked | Rely on division by zero being zero. |

## Finite groups: Lagrange, index, cyclic groups, exponent (`GroupTheory.Index`, `Coset.Card`, `Subgroup.Finite`, `SpecificGroups.Cyclic*`, `Exponent`)

Ported in `agent_lag.py` (anchor `qus0subgadd`), `agent_lagghm.py` (anchor
`gicqusker`), `agent_odfin.py` (anchor `odsubdvds`), `agent_gexfg.py` (anchor
`gex1`) and `agent_cygfg.py` (anchor `cycsubgcyg2`). set.mm has no index
function; the index is `( # ` ( X /. ( G ~QG Y ) ) )`.

| Mathlib | Status | Note |
|---|---|---|
| `Subgroup.card_subgroup_dvd_card`, `card_eq_card_quotient_mul_card_subgroup` | exists | `lagsubg`, `lagsubg2` |
| `Subgroup.index_mul_card`, `card_mul_index`, `eq_top_of_card_eq` | reverse | Of `lagsubg2` and the ported `lagsubgeq`. |
| `Subgroup.card_le_of_le`, `card_lt_of_lt`, `eq_of_le_of_card_ge` | exists | Generic `hashss`, `hashpss`, `fisseneq`. |
| `Subgroup.index_eq_card_div`, `card_ker_mul_card_of_surjective`, `card_range_dvd` | ported | `lagidxdiv`, `lagghmker`, `lagghmrn` (`agent_lagidx.py`). |
| `Subgroup.index_bot` | changed form | `lagidx0` assumes a finite group. |
| `orderOf_dvd_card`, `Subgroup.orderOf_dvd_natCard` | exists | `oddvds2`, `odsubdvds` |
| `zpowers_eq_top_of_prime_card`, `mem_zpowers_of_prime_card` | ported | `cycsubgprm`, `cycsubgprmel` (`agent_cycprm.py`, anchor `cycsubg2`). |
| `isCyclic_of_prime_card`, `isCyclic_of_surjective`, `isCyclic_of_orderOf_eq_card`, `IsCyclic.exists_generator`, `IsCyclic.exponent_eq_card` | exists | `prmcyg`, `ghmcyg`, `iscygodd`, `iscyg3`, `cyggex`, `cyggexb` |
| `Subgroup.isCyclic`, `isCyclic_of_injective` | hard | A subgroup of a cyclic group is cyclic: needs the least positive multiple and division with remainder. |
| `IsCyclic.card_orderOf_eq_totient`, `isCyclic_of_card_pow_eq_one_le` | hard | Skipped. |
| `isSimpleGroup_of_prime_card`, `IsSimpleGroup.prime_card` | exists | `prmgrpsimpgd`, `ablsimpgprmd` |
| `CommGroup.is_simple_iff_prime_card` | exists | `ablsimpgd` |
| `Monoid.pow_exponent_eq_one`, `order_dvd_exponent`, `exp_eq_one_iff`, `exponent_ne_zero_of_finite`, `exists_orderOf_eq_exponent`, `exponent_dvd_iff_forall_pow_eq_one`, `Group.exponent_dvd_card`, `mul_comm_of_exponent_two` | exists | `gexid`, `gexod`, `gex1`, `gexcl2`, `gexex`, `gexdvds`, `gexdvds3`, `gex2abl` |
| `exponent_eq_prime_iff`, `orderOf_eq_two_iff`, `mul_notMem_of_orderOf_eq_two` | ported | `gexeqprm`, `gex2od2b`, `od2addnel` (`agent_r17gex.py`). |
| `lcm_orderOf_*`, `exponent_eq_iSup_orderOf`, `exponent_pi`, `exponent_prod` | hard | lcm over a family, products. |

## Finite set sizes (`Mathlib.Data.Finset.Card`, `Mathlib.Data.Set.Card`, `Mathlib.Data.Fintype.Card`)

Ported in `agent_hashcard.py` (anchor `opfi1ind`). set.mm subtracts in the
reals where Lean truncates at zero; the ported inequalities hold in both.

| Mathlib | Status | Note |
|---|---|---|
| `card_union_le`, `card_union_of_disjoint`, `card_union` | exists | `hashun2`, `hashun`, `hashun3` |
| `card_sdiff_of_subset`, `card_sdiff`, `card_erase_of_mem` | exists | `hashssdif`, `hashdif`, `hashdifsn` |
| `card_le_card`, `card_lt_card`, `ncard_inter_le_ncard_left`, `card_insert_of_notMem` | exists | `hashss`, `hashpss`, `hashin`, `hashunsng` |
| `card_eq_zero`, `card_pos`, `card_eq_one`, `card_eq_two`, `card_eq_three` | exists | `hasheq0`, `hashneq0`, `hash1snb`, `hash2exprb`, `hash3tpexb` |
| `card_inter_add_card_union`, `card_inter_add_card_sdiff`, `card_ne_zero` | reverse | Commuted or negated forms. |
| `card_erase_le`, `card_filter_le`, `card_erase_lt_of_mem` | exists | Instances of `hashss`, `hashpss`. |
| `card_image_of_injOn`, `card_le_card_of_injOn`, pigeonhole | exists | `hashimaf1` (mathbox), `hashf1rn`, `hashf1dmcdm`, `fphpd` |
| `Finite.injective_iff_surjective`, `card_product`, `card_powerset` | exists | `f1finf1o`, `fofinf1o`, `hashxp`, `hashpw` |
| `two_lt_card`, `card_le_one_iff_subset_singleton`, `card_le_card_of_surjOn`, `card_sub_card_eq`, `card_filter_eq_iff`, `card_filter_eq_zero_iff`, `inter_nonempty_of_card_lt_card_add_card` | ported | `agent_hashcard2.py` (anchor `hashsseqb`). |
| `exists_subset_card_eq`, `exists_subsuperset_card_eq` | hard | Need induction. |

## Algebra of sets (`Mathlib.Data.Set.Basic`, `Order.BooleanAlgebra.Set`, `Data.Set.Insert`, `Lattice.*`, `Order.SymmDiff`, `Data.Set.Prod`)

Ported in `agent_setalg.py` (anchor `iunun`) and `agent_setalg2.py` (anchor
`ssrnres`). set.mm has the symmetric difference `/_\` with only a few
theorems, so most gaps were there; the rest of this area is almost entirely
present. Many Mathlib names are now `sdiff_*`.

| Mathlib | Status | Note |
|---|---|---|
| union, intersection and difference identities (`inter_union_diff`, `diff_diff_right`, `union_sdiff_self`, `union_sdiff_distrib`, `diff_subset_iff`, `diff_eq_empty`, `diff_diff_cancel_left` and the like) | exists | `inundif`, `difdif2`, `undif2`, `difundir`, `ssundif`, `ssdif0`, `dfss4` and neighbours |
| `subset_sdiff_singleton`, `pair_eq_pair_iff`, `pair_comm` | exists | `ssdifsn`, `preq12b`, `prcom` |
| `symmDiff_comm`, `symmDiff_self`, `symmDiff_bot`, `symmDiff_assoc`, `symmDiff_eq_sup_sdiff_inf`, `mem_symmDiff` | exists | `symdifcom`, `symdifid`, `symdif0`, `symdifass`, `dfsymdif3`, `elsymdif` |
| `symmDiff_symmDiff_cancel_left`, `symmDiff_right_inj`, `symmDiff_of_ge`, `inter_symmDiff_distrib_right`, `symmDiff_nonempty` | covered | Commuted or negated forms of the ported ones. |
| `symmDiff_left_comm`, `symmDiff_right_comm`, `symmDiff_symmDiff_symmDiff_comm`, `symmDiff_eq_left`, `symmDiff_sdiff_eq_sup`, `symmDiff_symmDiff_inf`, `le_symmDiff_iff_left`, `sup_sdiff_symmDiff`, `symmDiff_eq_iff_sdiff_eq`, `union_symmDiff_subset`, `symmDiff_union_subset`, `sdiff_symmDiff` | ported | `agent_setalg3.py` (anchor `pssunsn`). |
| indexed unions and intersections (`iUnion_inter`, `iUnion_union_distrib`, `union_iInter`, `iUnion_diff`, `diff_iInter`, `iUnion_subset_iff`, `iUnion_comm`, `biUnion_insert`) | exists | `iunin1`, `iunun`, `iinun2`, `iundif1`, `iindif2`, `iunss`, `iuncom`, `iunxunsn` |
| `sUnion_union`, `sInter_union`, `sUnion_pair`, `sUnion_subset_iff`, `subset_sInter_iff` | exists | `uniun`, `intun`, `unipr`, `unissb`, `ssint` |
| `prod_inter_prod`, `prod_union`, `prod_diff_prod`, `prod_eq_empty_iff`, `prod_subset_prod_iff'` | exists | `inxp`, `xpundi`, `difxp`, `xpeq0`, `ssxpb` |

## Integer divisibility, gcd, lcm, coprimality, primes, parity (`Data.Nat.GCD.Basic`, `Algebra.GCDMonoid.Basic`, `RingTheory.Coprime.*`, `Data.Nat.Prime.*`)

Ported in `agent_ntgcd.py` (anchor `cncongr2`) and `agent_ntprm.py` (anchor
`expnprm`), in deduction form over the integers. set.mm is very dense here;
the gaps were in `lcm` (a thin section), in iff forms where only one direction
existed, and in prime powers.

| Mathlib | Status | Note |
|---|---|---|
| `gcd_comm`, `gcd_assoc`, `gcd_eq_zero_iff`, `gcd_mul_left`, `gcd_mul_lcm`, `gcd_neg`, `gcd_eq_left_iff`, `gcd_mul_dvd_mul_gcd` | exists | `gcdcom`, `gcdass`, `gcdeq0`, `mulgcd`, `lcmgcd`, `gcdneg`, `gcdzeq`, `mulgcddvds` |
| `Nat.gcd_right_comm`, `Nat.Coprime.dvd_mul_right` | exists in a mathbox | `gcd32`, `coprmdvdsb` |
| commuted siblings of the ported lemmas (`gcd_gcd_gcd_left`, `gcd_pow_right_dvd_pow_gcd`, `gcd_eq_of_dvd_sub_left`, `dvd_lcm_of_dvd_right`, `lcm_eq_right_iff`, `IsCoprime.mul_left_iff`) | covered | |
| `lcm_comm`, `lcm_assoc`, `lcm_dvd_iff`, `dvd_lcm_left`, `lcm_eq_zero_iff`, `lcm_same`, `lcm_neg` | exists | `lcmcom`, `lcmass`, `lcmdvdsb`, `dvdslcm`, `lcmeq0`, `lcmid`, `lcmneg` |
| `lcm_mul_left`, `lcm_mul_right` | hard | No route under 50 steps: zero cases plus cancelling against `lcmgcd`. |
| `IsCoprime.mul_dvd`, `dvd_of_dvd_mul_left`, `mul_left`, `pow`, `Nat.Coprime.of_dvd_left`, `Nat.coprime_pow_left_iff` | exists | `coprmdvds2`, `coprmdvds`, `rpmul`, `rpexp12i`, `rpdvds`, `rpexp` |
| `IsCoprime.add_mul_*`, `Nat.coprime_add_*` | covered | `gcdaddm`, `gcdadd`, and the ported `gcdcongrd`. |
| `Nat.Prime.eq_one_or_self_of_dvd`, `two_le`, `dvd_mul`, `dvd_of_dvd_pow`, `eq_two_or_odd`, `coprime_iff_not_dvd`, `coprime_primes`, `exists_prime_and_dvd`, `exists_infinite_primes`, `not_prime_mul` | exists | `dvdsprime`, `prmuz2`, `euclemma`, `prmdvdsexp`, `prm2orodd`, `coprm`, `prmrp`, `exprmfct`, `prmunb`, `nprm` |
| `Nat.dvd_prime_pow`, `Nat.eq_or_coprime_of_le_prime` | ported | `dvdsprmpwbd`, `prmeqorrpd` (`agent_ntprm2.py`). |
| `Nat.Prime.mul_eq_prime_sq_iff` | hard | Case split and cancellation, over 60 steps. |
| `Nat.minFac_prime`, `minFac_dvd`, `minFac_le_of_dvd`, `minFac_le`, `Prime.minFac_eq`, `minFac_eq_two_iff`, `not_prime_iff_minFac_lt` | ported | `agent_minfac.py` (anchor `maxprmfct`); the least prime factor is `inf ( { z e. Prime | z || N } , RR , < )`. |
| `minFac_sq_le_self`, `minFac_le_div` | ported | `minprmfctsqle`, `minprmfctlediv` (`agent_minfac2.py`). |
| `Int.even_mul`, `even_add_one`, `even_or_odd` | exists | `euclemma` with `2prm`, `oddp1even`, `zeo5` |
| `Int.even_add`, `Int.even_sub`, `Int.odd_sub`, `Int.odd_pow` | ported | `2dvdsaddbd`, `2dvdssubbd`, `n2dvdssubbd`, `n2dvdsexpbd`. |

## p-groups and binary products of groups (`Mathlib.GroupTheory.PGroup`, `Algebra.Group.Prod`)

Ported in `agent_pgp.py` (anchor `pgphash`), `agent_xps.py` (anchor
`xpsgrpsub`) and `agent_xpsghm.py` (anchor `abl32`). The projections,
injections and pairing of `( R Xs. S )` are helpers naming the Lean
constructions.

| Mathlib | Status | Note |
|---|---|---|
| `IsPGroup.iff_orderOf`, `of_card`, `of_bot`, `iff_card`, `exists_card_eq`, `to_subgroup` | exists | `ispgp`, `pgpfi1`, `pgp0`, `pgpfi`, `pgphash`, `subgpgp` |
| `IsPGroup.nontrivial_iff_card`, `disjoint_of_ne`, `of_card_dvd_pow` | ported | `pgpgt1b`, `pgpdisj`, `pgphashdvds` (`agent_pgp2.py`). |
| `IsPGroup.comap_of_ker_isPGroup`, `to_sup_of_normal_*` | open | Not attempted. |
| `IsPGroup.card_orbit`, `card_modEq_card_fixedPoints` | open | Need counting over group actions. |
| `IsPGroup.center_nontrivial`, `bot_lt_center` | hard | No class equation in set.mm. |
| `Prod.fst_mul`, `mk_mul_mk`, `fst_one`, `inv_mk`, `mk_div_mk` | exists | `xpsadd`, `xpsmnd0`, `xpsinv`, `xpsgrpsub` |
| `Commute.prod` | reverse | One direction of `xpscomm`. |
| `MonoidHom.fst_comp_inl`, `snd_comp_inl`, `fst_comp_inr`, `snd_comp_inr`, `prodMap` (construction) | ported | `agent_xpsghm2.py` (anchor `xpsabl`). |
| `MonoidHom.coprod`, `prod_unique` | open | Not attempted. |

## Powers and square roots of reals (`Mathlib.Algebra.Order.GroupWithZero.Basic`, `Order.Ring.Basic`, `Order.Ring.Abs`, `Ring.Parity`, `Analysis.Real.Sqrt`)

Ported in `agent_powle.py` (anchor `exp11nnd`), `agent_powpar.py` (anchor
`oexpreposd`) and `agent_sqrtle.py` (anchor `absdifled`). The gaps were
comparisons of a power with 1 or with its base, parity facts and square root
inequalities. In set.mm the square root of a negative real is imaginary, so
some ports carry an extra `0 <_` hypothesis.

| Mathlib | Status | Note |
|---|---|---|
| `pow_le_pow_left₀`, `pow_lt_pow_left₀`, `pow_le_pow_right₀`, `pow_le_one₀`, `one_le_pow₀`, `one_lt_pow₀`, `pow_nonneg`, `pow_pos`, `pow_eq_zero_iff` | exists | `leexp1a`, `expmordi`, `leexp2a`, `exple1`, `expge1`, `expgt1`, `expge0`, `expgt0`, `expeq0` |
| `pow_le_pow_iff_right₀`, `pow_lt_pow_iff_right₀`, `pow_right_injective₀`, `pow_lt_pow_iff_left₀`, `pow_left_inj₀` | exists | `leexp2`, `ltexp2`, `expcan`, `ltexp1d`, `exp11nnd` |
| `one_add_mul_le_pow`, `abs_pow`, `sq_eq_sq₀`, `neg_sq`, `inv_pow`, `div_pow`, `zpow_add₀`, `zpow_sub₀`, `zpow_mul`, `zpow_neg` | exists | `bernneq`, `absexp`, `sq11`, `sqneg`, `exprec`, `expdiv`, `expaddz`, `expsub`, `expmulz`, `expnegz` |
| `Odd.pow_nonneg_iff`, `Odd.pow_nonpos_iff`, `Even.pow_pos_iff`, `Even.pow_lt_pow_of_nonpos`, `le_of_pow_le_pow_left₀`, `sq_le_one_iff₀` | ported | `agent_powpar2.py`, `agent_powle2.py`. |
| `Odd.strictMono_pow`, `Odd.pow_lt_pow`, `Odd.pow_inj` | hard | Case split on signs. |
| `one_lt_zpow_iff_right₀`, `zpow_lt_one_iff_right₀`, `one_le_zpow_iff_right₀`, `zpow_le_one_iff_right₀` | ported | `expgt1zbd`, `explt1zbd`, `expge1zbd`, `exple1zbd` (`agent_powle2.py`). `one_lt_zpow₀` is covered by `expgt1`. |
| `Real.sqrt_le_sqrt`, `sqrt_lt_sqrt`, `sqrt_inj`, `sqrt_eq_zero`, `sq_sqrt`, `sqrt_sq`, `sqrt_mul`, `sqrt_div`, `sqrt_sq_eq_abs` | exists | `sqrtle`, `sqrtlt`, `sqrt11`, `sqrt00`, `resqrtth`, `sqrtsq`, `sqrtmul`, `sqrtdiv`, `absre` |
| `Real.lt_sq_of_sqrt_lt`, `le_sqrt_of_sq_le`, `sqrt_ne_zero` | reverse | Directions of the ported equivalences or of `sqrt00`. |
| `Real.one_le_sqrt`, `sqrt_eq_one`, `sqrt_pos`, `sqrt_inv`, `sqrt_le_self_iff`, `le_sqrt_self_iff`, `sqrt_lt_self_iff`, `sqrt_one_add_le` | ported | `agent_sqrtle2.py` (anchor `sqrtle1d`). |
| `Real.lt_sqrt_self_iff` | ported | `ltsqrtidd` (`agent_sqrtle3.py`). |
| `Real.sqrt_eq_cases`, `sqrt_eq_zero'`, `sq_sqrt'` | blocked | Rely on the square root of a negative real being zero. |

## Floor, ceiling, fractional part, modulo (`Mathlib.Algebra.Order.Floor.Defs`, `Floor.Ring`, `Data.Int.ModEq`)

Ported in `agent_flmod.py` (anchor `intfracq`), `agent_flmod2.py` (anchor
`addmodlteq`) and `agent_flmod3.py` (anchor `rplcmd`). Floor is dense in
set.mm but ceiling is thin. The fractional part is written `( A mod 1 )`.
Many floor facts exist only in the `-u ( |_ ` -u A )` form or in mathboxes
(`flsubz`, `leceifl`, `ltflcei`, `ceilbi`).

| Mathlib | Status | Note |
|---|---|---|
| `Int.floor_le`, `lt_floor_add_one`, `le_floor`, `floor_lt`, `floor_eq_iff`, `floor_mono`, `floor_intCast`, `floor_add_intCast` | exists | `flle`, `flltp1`, `flge`, `fllt`, `flbi`, `flwordi`, `flid`, `fladdz` |
| `Int.floor_le_ceil`, `ceil_intCast`, `le_ceil` | exists | `flleceil`, `ceilid`, `ceilge` |
| `Int.fract_nonneg`, `fract_lt_one`, `self_sub_floor`, `floor_add_fract`, `fract_fract` | exists | `fracge0`, `fraclt1`, `modfrac`, `intfrac`, `modabs2` |
| `Int.fract_add_intCast`, `fract_fract_add`, `fract_add_fract` | covered | `modcyc`, `modaddmod`, `modadd2mod` with modulus 1. |
| `Int.ModEq.add`, `sub`, `mul`, `neg`, `pow`, `modEq_iff_dvd`, `modEq_zero_iff_dvd`, `mod_modEq` | exists | `modadd12d`, `modsub12d`, `modmul12d`, `modnegd`, `modexp`, `moddvds`, `dvdsval3`, `modabs2` |
| `Int.abs_sub_lt_one_of_floor_eq_floor` | ported | `abssubfleq` (`agent_flmod7.py`, anchor `abs3lemd`). |
| `Int.floor_lt_zero`, `floor_le_neg_one_iff`, `floor_nonpos`, `floor_add_one`, `sub_one_lt_floor`, `ceil_pos`, `ceil_nonpos`, `ceil_nonneg`, `ceil_add_one`, `ceil_sub_intCast`, `ceil_add_ceil_le` | ported | `agent_flmod4.py` (anchor `ceileqflp1`). `floor_sub_one` is the mathbox `flsubz`. |
| `Int.fract_add_le`, `fract_add_fract_le`, `fract_neg`, `floor_add_eq_add_iff`, `fract_eq_fract` | ported | `agent_flmod5.py` (anchor `modnegb`). |
| `Int.mod_mul_left_mod`, `modEq_sub`, `ModEq.dvd_iff`, `modEq_and_modEq_iff_modEq_lcm` | ported | `modmul2mod`, `modeqsub` (needs `B < A`), `modeqdvdsb`, `modeqlcm`. |

## Functions and equivalence relations (`Mathlib.Logic.Function.Basic`, `Order.Setoid.Basic`, `Order.Setoid.Partition`)

Ported in `agent_fnrel.py` (anchor `2fvidinvd`), `agent_fnrel2.py` (anchor
`uniinqs`) and `agent_fnrel3.py` (anchor `setsidvald`). Function update is
written `( F sSet <. X , Y >. )`.

| Mathlib | Status | Note |
|---|---|---|
| `Injective.comp`, `Surjective.comp`, `Bijective.comp`, `Surjective.of_comp` | exists | `f1co`, `foco`, `f1oco`, `foco2` |
| `Surjective.of_comp_iff`, `Bijective.of_comp_iff`, `Injective.of_comp_iff'` | exists in a mathbox | `fnfocofob`, `f1ocof1ob2`, `f1cof1b` |
| `Injective.of_comp` | ported | `f1co2`; the mathbox `fcoresf1` has a restricted form. |
| `Injective.eq_iff`, `Surjective.forall`, `Surjective.exists`, `Injective.comp_left`, `Surjective.injective_comp_right` | exists | `f1fveq`, `cbvfo`, `cbvexfo`, `cocan1`, `cocan2` |
| `LeftInverse.injective`, `RightInverse.surjective` | exists | `fcof1`, `fcofo` |
| `Involutive.comp_self`, `Involutive.bijective` | exists | `2fvcoidd`, `2fvidf1od`, `nvof1o` |
| `funext_iff`, `update_self`, `update_idem`, `update_comm`, `update_eq_self` | exists | `eqfnfv`, `fvsetsid`, `setsabs`, `setscom`, `setsidvald` |
| `update_apply`, `update_eq_iff`, `comp_update` | ported | `fvsetsif`, `setseqb`, `cosets` (`agent_fnrel4.py`). |
| `forall_update_iff` | open | Needs explicit substitutions; awkward. |
| `Setoid.refl'`, `symm'`, `trans'`, `Quotient.eq`, `mem_classes`, `sUnion_classes`, `eqv_classes_disjoint` | exists | `erref`, `ersym`, `ertr`, `erth`, `ecelqs`, `uniqs2`, `erdisj`, `qsdisj` |
| `Setoid.ker` is an equivalence relation | exists in a mathbox | `fcoinver` |
| `Setoid.comap`, `map`, `lift` lemmas, `IndexedPartition` | open / blocked | No lattice of equivalence relations in the main part. |
| `Relation.comp_assoc`, inverse of a composite | exists | `coass`, `cnvco` |
| `ReflTransGen`, `Function.iterate`, `Semiconj` | not examined | Iterates are mathbox-only. |

## Subgroup closure, images of subgroups, quotient map (`Mathlib.Algebra.Group.Subgroup.Lattice`, `Map`, `Ker`, `Pointwise`, `GroupTheory.QuotientGroup.*`)

Ported in `agent_mrcsubg.py` (anchor `ghmkerss`) and `agent_ghmlsm.py` (anchor
`lsmsssubg`). The join of subgroups is `( K ` ( S u. T ) )` with `K` the
subgroup closure; several image theorems hold for any subset and use the sum
`.(+)` with the kernel.

| Mathlib | Status | Note |
|---|---|---|
| `Subgroup.closure_univ`, `closure_eq`, `closure_union`, `sup_eq_closure`, `closure_le`, `subset_closure` | exists | Generic `mrcid`, `mrcun`, `mrcssid`, `mrcsscl` with `subgacs`. |
| `Subgroup.mem_bot`, `mem_inf`, `eq_top_iff'` | exists | Generic `elsn`, `elin`, `eqss`. |
| `Subgroup.nontrivial_iff_exists_ne_one`, `bot_or_nontrivial` | covered | Ported as `subgne0`, `subg0or`. |
| `Subgroup.closure_induction`, `mem_closure_pair` | open | The second is about 50 steps. |
| `Subgroup.closure_toSubmonoid` | hard | No short route. |
| `Subgroup.map_comap_eq`, `map_le_range`, `map_top`, `map_inf_eq`, `map_le_iff_le_comap`, `MonoidHom.comap_ker` | exists | Generic `funimacnv`, `imassrn`, `imadmrn`, `imain`, `funimass3`, `imaco`. |
| `Subgroup.map_le_map_iff'`, `comap_sup_eq`, `QuotientGroup.image_coe_inj` | ported | `ghmimasslsm`, `ghmpreimamrcun`, `qusimaeq` (`agent_ghmlsm2.py`). `comap_le_comap_of_le_range` is the generic `sspreimab`. |
| `QuotientGroup.quotientKerEquivRange` | exists | `gicqusker` |
| `QuotientGroup.quotientInfEquivProdNormalQuotient`, `quotientQuotientEquivQuotient` | hard | Second and third isomorphism theorems: building the isomorphism is well over 60 steps. |
| `QuotientGroup.comapMk'OrderIso` | exists in a mathbox | `nsgqusf1o`, `nsgmgc` |

## Finite sums and products of complex numbers (`Mathlib.Algebra.BigOperators.*`, `Algebra.Order.BigOperators.*`)

Ported in `agent_fsum.py` (anchor `fsumabs`) and `agent_fprod.py` (anchor
`fprodle`, imports helpers from `agent_fsum.py`). Filters are written
`{ x e. A | ps }` with a hypothesis `( x = k -> ( ps <-> ch ) )`, because
`{ k e. A | ps }` clashes with the `$d k A` of `sumeq2dv`.

| Mathlib | Status | Note |
|---|---|---|
| `sum_add_distrib`, `sum_sub_distrib`, `mul_sum`, `sum_div`, `sum_comm`, `sum_mul_sum` | exists | `fsumadd`, `fsumsub`, `fsummulc2`, `fsumdivc`, `fsumcom`, `fsum2mul` |
| `sum_singleton`, `sum_pair`, `sum_union`, `sum_insert`, `sum_const`, `sum_subset` | exists | `sumsn`, `sumpr`, `fsumsplit`, `fsumsplitsn`, `fsumconst`, `fsumss` |
| `sum_range_succ`, `sum_range_reflect`, `sum_range_id_mul_two`, `sum_range_sub`, `geom_sum_eq` | exists | `fsump1`, `fsumrev`, `arisum`, `telfsum`, `geoser` |
| `sum_nonneg`, `sum_le_sum`, `sum_lt_sum_of_nonempty`, `single_le_sum`, `sum_eq_zero_iff_of_nonneg`, `abs_sum_le_sum_abs` | exists | `fsumge0`, `fsumle`, `fsumlt`, `fsumge1`, `fsum00`, `fsumabs` |
| `prod_mul_distrib`, `prod_div_distrib`, `prod_const`, `prod_pow`, `prod_union`, `prod_insert`, `prod_nonneg`, `prod_le_prod₀` | exists | `fprodmul`, `fproddiv`, `fprodconst`, `fprodexp`, `fprodsplit`, `fprodsplitsn`, `fprodge0`, `fprodle` |
| `sum_union_inter` | naming | Generated name with no literal use in Mathlib; the product form is `fprodunin`. |
| `sum_nonpos`, `exists_pos_of_sum_zero_of_exists_nonzero`, `sum_lt_sum_of_subset`, `sum_mul_self_eq_zero_iff` | ported | `agent_fsum2.py` (anchor `fsumsqeq0`). |
| `prod_filter`, `prod_ite`, `prod_filter_mul_prod_filter_not`, `prod_sdiff_eq_div`, `prod_le_prod_of_subset_of_one_le₀` | ported | `agent_fprod2.py` (anchor `fprodle1`). |
| `prod_lt_prod₀` | hard | Needs a witness taken out with class substitution and one factor split off, about 50 steps. |
| `prod_pow_eq_pow_sum`, `prod_range_div`, `prod_add`, `prod_one_add` | hard | Need induction over finite sets. |

## Intervals of extended reals (`Mathlib.Order.Interval.Set.Basic`, `LinearOrder`, `Disjoint`)

Ported in `agent_ivl.py` (anchor `difreicc`). The `ixxun`, `ixxin`, `ixxss12`
and `ixxdisj` lemmas make further interval-kind variants short.

| Mathlib | Status | Note |
|---|---|---|
| `Icc_eq_empty_iff`, `Ico_eq_empty_iff`, `Ioo_eq_empty_iff`, `nonempty_Ioo`, `Icc_self`, `Ioo_self` | exists | `icc0`, `ico0`, `ioo0`, `ioon0`, `iccid`, `iooid` |
| `left_notMem_Ioo`, `right_notMem_Ioo`, `left_notMem_Ioc`, `right_notMem_Ico` | exists | `lbioo`, `ubioo`, `lbioc`, `icoub` |
| `Ioo_subset_Icc_self`, `Ico_subset_Icc_self`, `Ioc_subset_Icc_self`, `Icc_subset_Icc` | exists | `ioossicc`, `icossicc`, `iocssicc`, `iccss` |
| `Ioo_subset_Ioo_iff` | exists in a mathbox | `ioossioobi` |
| `Icc_inter_Icc`, `Ioo_inter_Ioo`, `Ico_disjoint_Ico_same`, `Ico_union_Ico_eq_Ico`, `Ioc_union_Ico_eq_Ioo` | exists | `iccin`, `iooin`, `icodisj`, `icoun`, `iocunico` |
| `Icc_union_Icc_eq_Icc` | exists | `iccsplit` for reals; an extended real form is open. |
| `Ioo_insert_left`, `Ioo_union_right`, `Ico_insert_right`, `Ioo_union_both`, `Icc_sdiff_both` | exists | `snunioo`, `ioounsn`, `snunico`, `prunioo`, `iccdifprioo` |
| `Icc_union_Ico_eq_Ico`, `Ioc_union_Icc_eq_Ioc`, `Icc_union_Icc_eq_Icc`, `Ico_subset_Ico_iff`, `Ioc_subset_Ioc_iff`, `Ico_disjoint_Ico`, `Ioc_disjoint_Ioc`, `Icc_sdiff_left`, `Ico_sdiff_left`, `Ioc_sdiff_right`, `compl_Iic`, `compl_Iio`, `compl_Ioi` | ported | `agent_ivl2.py` (anchor `iocunioo`); ray complements are relative to `RR*`. `compl_Ici` is the mathbox `xrdifh`. |
| `Set.image_add_const_Icc`, `image_add_const_Ioo`, `image_add_const_Ico`, `image_const_add_Icc` | ported | `agent_ivl3.py` (anchor `icccntri`). Negation images have generated names with no literal use. |
| integer ranges `( M ... N )`, `( M ..^ N )` | open | Not looked at. |

## Complex numbers: real and imaginary parts, conjugate, absolute value (`Mathlib.Basic.Complex.Basic`, `Analysis.Complex.Norm`)

Ported in `agent_cxre.py` (anchor `crimd`) and `agent_cxabs.py` (anchor
`abs3lemd`). `Mathlib/Data/Complex/Basic.lean` is now a stub; the source is
`Mathlib.Basic.Complex.Basic`. `normSq z` is `( ( abs ` A ) ^ 2 )`.

| Mathlib | Status | Note |
|---|---|---|
| `re_add_im`, `conj_re`, `conj_im`, `conj_conj`, `conj_I`, `add_conj`, `re_eq_add_conj`, `im_eq_sub_conj`, `conj_eq_iff_real` | exists | `replim`, `recj`, `imcj`, `cjcj`, `cji`, `addcj`, `reval`, `imval2`, `cjreb` |
| `add_re`, `neg_re`, `sub_re`, `mul_re`, `mul_im`, `div_ofReal_re` and the like | exists | `readd`, `reneg`, `resub`, `remul`, `immul`, `rediv` |
| `I_mul_I`, `I_sq`, `I_pow_four`, `I_ne_zero`, `inv_I` | exists | `ixi`, `i2`, `i4`, `ine0`, `irec` |
| `normSq_apply`, `norm_def`, `norm_eq_sqrt_sq_add_sq`, `normSq_add`, `inv_def`, `norm_conj`, `norm_I`, `abs_re_le_norm`, `abs_im_le_norm`, `re_le_norm` | exists | `absvalsq2`, `absval`, `absval2`, `sqabsadd`, `recval`, `abscj`, `absi`, `absrele`, `absimle`, `releabs` |
| `I_mul_im`, `mul_I_re`, `mul_conj`, `normSq_eq_conj_mul_self` | covered / reverse | Commuted forms of `reim`, `reitimes`, `absvalsq`. |
| `normSq_eq_zero`, `normSq_pos`, `one_lt_normSq_iff`, `one_le_normSq_iff`, `ne_zero_of_one_lt_re`, `conj_neg_I`, `norm_sub_one_sq_eq_of_norm_eq_one`, `dist_conj_self`, `dist_of_re_eq`, `dist_of_im_eq` | ported | `agent_cxabs2.py` (anchor `imdivreim`); distances are written `( abs ` ( A - B ) )`. |
| `norm_le_sqrt_two_mul_max` | ported | `absmaxreim` (`agent_cxabs3.py`). |
| `Complex.ext_iff` | naming | Generated by `ext`; the deduction form is `cnreimeqd`. |
| `equivRealProd`, cast lemmas | blocked | No matching notion, or trivial since `RR C_ CC`. |

## Exponential, real logarithm, real powers (`Mathlib.Analysis.Complex.Exponential`, `SpecialFunctions.Log.Basic`, `Log.Base`, `Pow.Real`)

Ported in `agent_efle.py` (anchor `eflegeo`), `agent_logle.py` (anchor
`logno1`, uses `efge1p`) and `agent_cxple.py` (anchor `cxpgt0d`). set.mm had
the equalities and monotonicity iffs but almost no comparisons with 0 or 1 and
no `1 + x <_ exp x`. The log of 0 is undefined in set.mm, so ports use `RR+`.

| Mathlib | Status | Note |
|---|---|---|
| `Real.exp_zero`, `exp_add`, `exp_sub`, `exp_neg`, `exp_ne_zero`, `exp_pos`, `exp_lt_exp`, `exp_le_exp`, `exp_injective`, `exp_natCast_mul` | exists | `ef0`, `efadd`, `efsub`, `efneg`, `efne0`, `efgt0`, `eflt`, `efle`, `reef11`, `efexp` |
| `Real.one_le_exp`, `exp_nonneg`, `exp_le_exp_of_le` | reverse | Directions or weakenings. |
| `Real.add_one_lt_exp`, `one_sub_lt_exp_neg`, `log_lt_sub_one_of_pos` | hard | Shortest route found is about 50 steps (halve the argument, square). |
| `Real.two_mul_le_exp`, `le_inv_mul_exp`, `exp_abs_le` | ported | `2mulleef`, `leefdiv`, `efabsle` (`agent_efle2.py`). |
| `Real.log_one`, `log_exp`, `exp_log`, `log_mul`, `log_div`, `log_pow`, `log_sqrt`, `log_rpow` | exists | `log1`, `relogef`, `reeflog`, `relogmul`, `relogdiv`, `relogexp`, `logsqrt`, `logcxp` |
| `Real.log_le_log_iff`, `log_lt_log_iff`, `log_pos_iff`, `log_nonneg_iff`, `log_injOn_pos` | exists | `logleb`, `logltb`, `loggt0b`, `logge0b`, `rplog11d` |
| `Real.log_eq_zero`, `log_abs`, `log_neg_eq_log`, `log_zero` | blocked | Need a real log of zero or of a negative real. |
| `Real.le_log_one_add_of_nonneg`, `abs_log_mul_self_lt` | open | Derivative or convexity arguments. |
| `Real.logb_self_eq_one`, `logb_one`, `logb_mul`, `logb_div`, `logb_pow`, `rpow_logb`, `logb_rpow` | exists | `logbid1`, `logb1`, `relogbmul`, `relogbdiv`, `relogbzexp`, `cxplogb`, `relogbcxp` |
| `Real.logb_le_logb`, `logb_lt_logb_iff`, `logb_nonneg_iff`, `logb_inv` | ported | `relogbleb`, `relogbltb`, `relogbge0b`, `relogbrec` (`agent_logb.py`, anchor `logbgcd1irr`). |
| `Real.rpow_zero`, `rpow_one`, `one_rpow`, `rpow_add`, `rpow_sub`, `rpow_neg`, `rpow_mul`, `rpow_natCast`, `mul_rpow`, `div_rpow`, `sqrt_eq_rpow` | exists | `cxp0`, `cxp1`, `1cxp`, `cxpadd`, `cxpsub`, `cxpneg`, `cxpmul`, `cxpexp`, `mulcxp`, `divcxp`, `cxpsqrt` |
| `Real.rpow_le_rpow`, `rpow_lt_rpow_iff`, `rpow_le_rpow_left_iff`, `rpow_lt_rpow_left_iff`, base below one forms | exists | `cxple2a`, `cxplt2`, `cxple`, `cxplt`, `cxplt3`, `cxple3` |
| `Real.rpow_lt_one_of_one_lt_of_neg`, `rpow_le_one_of_one_le_of_nonpos`, `one_lt_rpow_of_pos_of_lt_one_of_neg`, `self_lt_rpow_of_one_lt`, `rpow_lt_self_of_one_lt`, `self_le_rpow_of_one_le`, `rpow_le_self_of_one_le`, `self_lt_rpow_of_lt_one`, `rpow_lt_self_of_lt_one` | ported | `agent_cxple2.py` (anchor `cxple1`). |
| `Real.one_le_rpow_of_pos_of_le_one_of_nonpos`, `self_le_rpow_of_le_one`, `rpow_le_self_of_le_one`, `rpow_lt_one_iff_of_pos`, `one_lt_rpow_iff_of_pos`, `rpow_le_rpow_of_exponent_ge` | ported | `agent_cxple3.py` (anchor `cxpltlog`). |
| `Real.le_rpow_iff_log_le`, `lt_rpow_iff_log_lt`, `rpow_le_iff_le_log`, `rpow_lt_iff_lt_log` | ported | `lecxplog`, `ltcxplog`, `cxplelog`, `cxpltlog`. |

## Extended reals and suprema (`Mathlib.Data.EReal.Operations`, `Order.CompleteLattice.*`, `Order.ConditionallyComplete*`)

Ported in `agent_xrops.py` (anchor `xnn0add4d`), `agent_xrsup.py` (anchor
`infxrss`) and `agent_xrivl.py` (anchor `icopnfsup`). Glauco Siliprandi's
mathbox has many `supxr` and `infxr` lemmas. In set.mm `( +oo +e -oo ) = 0`
where Lean has bottom, so several Lean lemmas change or fail.

| Mathlib | Status | Note |
|---|---|---|
| `EReal.add_lt_add`, `add_le_add`, `neg_le_neg_iff`, `neg_lt_neg_iff`, `neg_pos`, `neg_nonneg` | exists | `xlt2add`, `xle2add`, `xleneg`, `xltneg`, `xlt0neg1`, `xle0neg1` |
| `EReal.neg_le`, `EReal.le_neg` | exists in a mathbox | `xlenegcon1`, `xlenegcon2` |
| `EReal.top_add_of_ne_bot`, `add_top_of_ne_bot`, `neg_add`, `sub_self`, `sub_nonneg`, `sub_pos`, `add_sub_cancel_right`, `sub_le_iff_le_add` | exists | `xaddpnf2`, `xaddpnf1`, `xnegdi`, `xnegid`, `xsubge0`, `xposdif`, `xpncan`, `xlesubadd` |
| `mul_top_of_pos`, `mul_top_of_neg`, `mul_bot_of_pos`, `EReal.neg_mul`, `EReal.mul_nonneg`, `EReal.mul_pos` | exists | `xmulpnf1`, `xmulpnf1n`, `xmulmnf1`, `xmulneg1`, `xmulge0`, `xmulgt0` |
| `lt_sSup_iff`, `sSup_le_iff`, `le_sInf_iff`, `sSup_le_sSup`, `sSup_union`, `sSup_empty`, `sInf_empty`, `sInf_le_sInf` | exists | `supxrlub`, `supxrleub`, `infxrgelb`, `supxrss`, `supxrun`, `xrsup0`, `xrinf0`, `infxrss` |
| `sInf_lt_iff`, `sInf_le_sSup`, `sInf_eq_bot`, `Real.add_neg_lt_sSup` | exists in a mathbox | `infxrglb`, `infxrlesupxr`, `infxrunb2`, `suprltrp` |
| `sSup_singleton`, `sSup_pair`, `sInf_pair` | exists | `supsn`, `suppr`, `infpr` |
| `le_csSup`, `csSup_le_iff`, `lt_csSup_iff`, `csInf_le`, `le_csInf_iff` | exists | `suprub`, `suprleub`, `suprlub`, `infrelb`, `infregelb` |
| `EReal.add_eq_bot_iff`, `bot_lt_add_iff`, `sub_le_of_le_add`, `add_le_of_le_sub` | blocked | False or different in set.mm because `( +oo +e -oo ) = 0`. |
| `Real.sSup_le`, `Real.sSup_nonneg`, `Real.sSup_empty` | blocked | Rely on the supremum of an empty or unbounded set being zero. |
| `EReal.top_add_iff_ne_bot`, `lt_sub_iff_add_lt`, `sub_lt_iff`, `add_sub_cancel_left`, `top_mul_of_neg`, `bot_mul_of_neg` | ported | `agent_xrops2.py` (anchor `xmulmnf1n`); the subtraction forms need a real term. |
| `EReal.add_eq_top_iff`, `mul_eq_top`, `mul_eq_bot`, `mul_pos_iff`, `mul_nonneg_iff` | hard | Case analysis on infinities. |
| `sSup_lt_iff`, `lt_sInf_iff`, `sInf_le_iff_forall_lt` for `RR*`, `sSup_insert`, `sInf_insert`, `csInf_le_csSup`, `csSup_union`, `csSup_Ico`, `csInf_Ico` | ported | `agent_xrsup2.py` (anchor `infrltrp`), `agent_xrivl2.py` (anchor `infxrioo`). |
| `csInf_union`, `csInf_insert`, `csSup_Ioc`, `csInf_Ioc` | naming | Generated names never used literally in Mathlib. |
| `Real.le_sSup_iff`, `Real.sInf_le_iff` | ported | `lesupreps`, `infrleeps` (`agent_xrsup3.py`). |
| `csSup_insert` | open | About 60 steps. |
| `EReal.lt_iff_exists_rat_btwn`, `lt_iff_exists_real_btwn` | ported | `xrltqbtwn`, `xrltrebtwn` (`agent_r17xrb.py`); `exists_rat_btwn_of_lt` is `qbtwnxr`. |

## Factorials and binomial coefficients (`Mathlib.Data.Nat.Factorial.Basic`, `Choose.Basic`, `Choose.Central`, `Choose.Bounds`)

Ported in `agent_fac.py` (anchor `facubnd`), `agent_bc.py` (anchor `bccl2`),
`agent_fallfac.py` (anchor `fallfacval4`), `agent_bcdvd.py` (anchor `dvdsfac`)
and `agent_bcctr.py` (anchor `bclbnd`). Mathlib's `ascFactorial` and
`descFactorial` are `RiseFac` and `FallFac`. Many set.mm facts exist only in
division form or only for `K e. ( 0 ... N )`.

| Mathlib | Status | Note |
|---|---|---|
| `factorial_zero`, `factorial_succ`, `factorial_pos`, `factorial_le`, `dvd_factorial`, `factorial_mul_pow_le_factorial`, `factorial_le_pow` | exists | `fac0`, `facp1`, `faccl`, `facwordi`, `dvdsfac`, `faclbnd6`, `facubnd` |
| `factorial_dvd_factorial` | exists in a mathbox | `facnn0dvdsfac` |
| `add_factorial_succ_lt_factorial_add_succ`, `add_factorial_lt_factorial_add`, `factorial_two_mul_le` | open | Strict forms or need rising factorial bounds. |
| `ascFactorial_zero`, `ascFactorial_succ`, `descFactorial_zero`, `descFactorial_succ`, `descFactorial_self` | exists | `risefac0`, `risefacp1`, `fallfac0`, `fallfacp1`, `fallfacfac` |
| `descFactorial_pos`, `add_descFactorial_eq_ascFactorial`, `ascFactorial_eq_factorial_mul_choose`, `factorial_dvd_ascFactorial`, `choose_mul_succ_eq`, `choose_mul` | ported | `agent_fallfac2.py` (anchor `facdvdsfallfac`); `choose_mul` carries an extra `S <_ N`. |
| `descFactorial_le_pow`, `ascFactorial_le_pow_add`, `factorial_two_mul_le` | ported | `fallfacleexp`, `risefacleexp`, `fac2mulle` (`agent_o21fac.py`). |
| `pow_sub_le_descFactorial`, `pow_succ_le_ascFactorial`, `choose_lt_pow`, `pow_le_choose`, `add_factorial_lt_factorial_add` | hard | Induction or product bounds, truncated subtraction, strict case splits. |
| `choose_zero_right`, `choose_succ_succ`, `choose_self`, `choose_one_right`, `choose_two_right`, `choose_symm`, `choose_pos`, `choose_eq_zero_of_lt` | exists | `bcn0`, `bcpasc`, `bcnn`, `bcn1`, `bcn2`, `bccmpl`, `bccl2`, `bcval4` |
| `choose_le_centralBinom`, `choose_le_succ_of_lt_half_left`, `sum_range_choose`, `add_pow`, `four_pow_lt_mul_centralBinom` | exists | `bcmax`, `bcmono`, `binom11`, `binom`, `bclbnd` |
| `choose_le_succ`, `choose_le_choose`, `sum_Icc_choose` | exists in a mathbox | `bcled`, `bcle2d`, `bccolsum` |
| `choose_le_middle` | ported | `bcmaxfl` (`agent_bcctr3.py`). |
| `centralBinom_lt_four_pow`, `choose_lt_two_pow` | hard | Strict bounds need a second nonzero term split off `binom11`, about 60 steps. |
| `centralBinom_strictMono`, `choose_mul_add`, `descFactorial_le_pow` | ported | `bcctrlt` (`agent_bcctr2.py`), `bcmuladd`, `fallfacleexp` (`agent_fallfac3.py`). |
| `sum_range_choose_halfway` | open | Not done. |
| `choose_eq_one_iff` | hard | Needs strict lower bounds inside the row. |
| `choose_le_pow`, `choose_le_pow_div` | ported | `bcleexp`, `bcleexpfac` (`agent_bcctr3.py`). |
| `choose_lt_pow`, `pow_le_choose` | open | Need later lemmas or falling factorial bounds. |
| `multichoose_*` | blocked | No multichoose in set.mm. |

## Finite, countable and infinite sets (`Mathlib.Data.Set.Finite.*`, `Basic.Finite.Prod`, `Data.Set.Countable`, `Data.Fintype.Pigeonhole`)

Ported in `agent_finct.py` (anchor `unifi3`) and `agent_finct2.py` (anchor
`unictb`). Countable is `A ~<_ _om` and infinite is `-. A e. Fin`.

| Mathlib | Status | Note |
|---|---|---|
| `Finite.subset`, `Finite.union`, `finite_union`, `Finite.inter_of_left`, `Finite.diff`, `Finite.image`, `Finite.prod`, `Finite.sUnion`, `Finite.biUnion`, `Finite.powerset` | exists | `ssfi`, `unfi`, `unfib`, `infi`, `diffi`, `imafi`, `xpfi`, `unifi`, `iunfi`, `pwfi` |
| `Finite.of_diff` | exists in a mathbox | `diffib` |
| `Finite.insert`, `Finite.of_finite_image`, `Infinite.image`, `Countable.insert` | covered | Directions of the ported `unsnfib`, `f1imafib`, `unsnctb`. |
| `Infinite.mono`, `infinite_union`, `Infinite.of_injective`, `not_injective_infinite_finite` | reverse | Negated forms of `ssfi`, `unfib`, `f1fi`, `domfi`. |
| `Infinite.diff`, `Infinite.nonempty`, `Infinite.exists_subset_card_eq` | exists | `difinf`, `infn0`, `ishashinf` |
| `Countable.mono`, `Countable.union`, `Countable.prod`, `Countable.biUnion`, `Countable.sUnion`, `Finite.countable`, `Countable.image` | exists | `ssct`, `unctb`, `xpct`, `iunctb`, `unictb`, `fict`, `fimact` |
| `countable_iff_exists_injective`, `countable_iff_exists_surjective` | exists | `brdomg`, `fodomb` |
| `Function.Embedding.antisymm`, `cantor_surjective`, `Finite.injective_iff_surjective`, `Finite.of_injective`, `Finite.of_surjective` | exists | `sbth`, `canth`, `f1finf1o`, `f1fi`, `fofi` |
| `Countable.of_preimage_singleton` | ported | `fibctb` (`agent_finct3.py`). |

## Trigonometric functions (`Mathlib.Analysis.Complex.Trigonometric`, `SpecialFunctions.Trigonometric.Basic`, `Trigonometric.Bounds`)

Ported in `agent_trig.py` (anchor `demoivre`) and `agent_trigpi.py` (anchor
`tanord`). set.mm's `tan` is undefined where the cosine is zero, so tangent
ports carry `( cos ` A ) =/= 0`. Hyperbolic functions are defined only in a
mathbox.

| Mathlib | Status | Note |
|---|---|---|
| `sin_zero`, `sin_neg`, `sin_add`, `cos_add`, `sin_sub`, `tan_eq_sin_div_cos`, `sin_two_mul`, `cos_two_mul`, `sin_sq_add_cos_sq` | exists | `sin0`, `sinneg`, `sinadd`, `cosadd`, `sinsub`, `tanval`, `sin2t`, `cos2t`, `sincossq` |
| `sin_add_sin`, `sin_sub_sin`, `cos_add_cos`, `cos_sub_cos` | exists | `addsin`, `subsin`, `addcos`, `subcos` |
| `sin_three_mul`, `cos_three_mul`, `abs_sin_le_one`, `abs_cos_le_one`, `sin_pi_sub`, `cos_pi_sub`, `cos_eq_zero_iff`, hyperbolic identities | exists in a mathbox | `sin3t`, `cos3t`, `abssinbd`, `abscosbd`, `sinpim`, `cospim`, `coseq0`, `sinhpcosh`, `coshsinhsq` |
| `sin_le_one`, `neg_one_le_sin`, `cos_le_one` | exists | `sinbnd`, `cosbnd` |
| `sin_sq_le_one`, `cos_sq_le_one`, `sin_sq_eq_half_sub`, `sin_eq_sqrt_one_sub_cos_sq`, `cos_eq_sqrt_one_sub_sin_sq`, `cos_eq_zero_iff_sin_eq`, `sin_le`, `le_sin` | ported | `agent_trig2.py` (anchor `cosabs`), `agent_trigpi2.py` (anchor `coseq1b`). |
| `pi_pos`, `pi_gt_three`, `sin_pi`, `cos_pi`, `sin_pi_div_two`, `sin_add_pi`, `cos_add_pi`, `sin_pi_div_two_sub`, `sin_add_int_mul_two_pi`, `sin_int_mul_pi`, `abs_cos_int_mul_pi` | exists | `pipos`, `pigt3`, `sinpi`, `cospi`, `sinhalfpi`, `sinppi`, `cosppi`, `sinhalfpim`, `sinper`, `sinkpi`, `coskpi` |
| `sin_sub_int_mul_pi`, `cos_sub_int_mul_pi`, `tan_sub_pi`, `tan_pi_sub`, `tan_pi`, `tan_sub_int_mul_pi`, `cos_int_mul_two_pi_add_pi`, `tan_pi_div_six`, `exp_neg_pi_div_two_mul_I`, `exp_add_pi_mul_I`, `sin_nonpos_of_nonpos_of_neg_pi_le`, `cos_nonpos_of_pi_div_two_le_of_le` | ported | `agent_trigpi2.py`. |
| `tan_pi_div_four`, `sin_pi_div_four`, `sin_pi_div_six`, `sin_pi_div_three` | exists | `tan4thpi`, `sincos4thpi`, `sincos6thpi`, `sincos3rdpi` |
| `cos_pi_div_eight`, `sin_pi_div_eight` and the sixteenth and thirty-second forms | ported | `agent_trig3.py` (anchor `tan6thpi`), through half-angle helpers. |
| `tan_pi_div_two`, `tan_nonneg_of_nonneg_of_le_pi_div_two` | blocked | `tan` is undefined at half pi. |
| `sin_pos_of_pos_of_lt_pi`, `cos_pos_of_mem_Ioo`, `tan_pos_of_pos_of_lt_pi_div_two`, `sin_eq_zero_iff`, `cos_eq_one_iff`, `sin_lt`, `injOn_cos` | exists | `sinq12gt0`, `cosq14gt0`, `tanrpcl`, `sineq0`, `coseq1`, `sinltx`, `cos11` |
| `cos_one_le`, `sin_gt_sub_cube`, `mul_le_sin`, `abs_sin_sub_sin_le` | hard | Sharper series bounds, derivative or convexity arguments. |

## Limits of sequences (`Mathlib.Topology.Algebra.Monoid`, `Group.ContinuousDiv`, `Topology.Order.OrderClosed`, `MonotoneConvergence`, `Analysis.SpecificLimits.Basic`)

Ported in `agent_climseq.py` (anchor `climbdd`), in the hypothesis style of
`climadd`. Glauco Siliprandi's mathbox has many `clim` lemmas, which count as
existing. Division by a constant needs `C =/= 0` here.

| Mathlib | Status | Note |
|---|---|---|
| `Filter.Tendsto.add`, `mul`, `sub`, `const_mul`, `add_const`, `sub_const`, `const_sub`, `abs`, `re`, `im` | exists | `climadd`, `climmul`, `climsub`, `climmulc2`, `climaddc1`, `climsubc1`, `climsubc2`, `climabs`, `climre`, `climim` |
| `Filter.Tendsto.neg`, `inv₀`, `div`, `pow`, `le_of_tendsto'`, subsequences | exists in a mathbox | `climneg`, `climrec`, `climdivf`, `climexp`, `climlec3`, `climsuse` |
| `tendsto_nhds_unique`, `tendsto_const_nhds`, `le_of_tendsto_of_tendsto`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `Filter.Tendsto.congr'`, `Filter.tendsto_add_atTop_iff_nat` | exists | `climuni`, `climconst`, `climle`, `climsqz`, `climeq`, `climshft` |
| `Monotone.ge_of_tendsto`, `tendsto_atTop_ciSup`, `tendsto_atTop_ciInf`, `tendsto_zero_iff_norm_tendsto_zero` | exists | `climub`, `climsup`, `climinf`, `climabs0` |
| `tendsto_inverse_atTop_nhds_zero_nat`, `tendsto_pow_atTop_nhds_zero_of_lt_one` | exists | `divcnv`, `expcnv` |
| `Filter.Tendsto.eventually_const_le`, `eventually_le_const` | reverse | Weaker forms of the ported `climgtev`, `climltev`. |
| `Filter.Tendsto.min`, `bddAbove_range`, `bddBelow_range`, `tendsto_pow_atTop_nhds_zero_iff` | ported | `climmin`, `climbddub`, `climbddlb` (`agent_climseq2.py`), `expcnvb` (`agent_climseq3.py`, stated for complex numbers). |
| `Filter.tendsto_add_const_iff` | naming | Generated name with no literal use found. |
| `HasSum.add`, `HasSum.sub`, `HasSum.mul_right` in `seq M ( + , F ) ~~>` form | ported | See the infinite series section. |

## Words (`Mathlib.Data.List.Rotate`, `TakeDrop`, `Algebra.BigOperators.Group.List.*`)

Ported in `agent_cshw.py` (anchor `cshimadifsn0`) and `agent_gsumw.py` (anchor
`gsumconst`). Most basic `List` lemmas (`length_append`, `append_assoc`,
`reverse_reverse`, `prod_append`, `prod_cons`, `take_take`, `prefix_append`
and the like) are declared in Lean core, not Mathlib, so they do not count as
ports; most also exist in set.mm (`ccatlen`, `ccatass`, `revrev`, `gsumccat`).

| Mathlib | Status | Note |
|---|---|---|
| `rotate_zero`, `rotate_nil`, `rotate_mod`, `length_rotate`, `rotate_length`, `rotate_rotate`, `rotate_replicate`, `map_rotate` | exists | `cshw0`, `0csh0`, `cshwmodn`, `cshwlen`, `cshwn`, `2cshw`, `repswcshw`, `cshco` |
| `rotate_singleton` | exists in a mathbox | `1cshid` |
| `reverse_rotate`, `rotate_reverse`, `drop_take_append_drop` | ported | `revcshw`, `cshwrev`, `swrdpfxcct` (`agent_cshw2.py`). |
| `IsRotated.*`, `cyclicPermutations_*`, `Palindrome.*`, `dropLast_*`, `inits_*`, `tails_*` | blocked | No such notion for words in the main part. |
| `take_eq_self_iff` and relatives | blocked | A prefix past the length is empty in set.mm, so the statements differ. |
| `prod_hom`, `prod_induction`, `prod_map_mul`, `FreeMonoid.lift` | exists | `gsumwmhm`, `gsumwsubmcl`, `gsumadd`, `frmdup1` |
| `prod_reverse_noncomm`, `prod_drop_succ`, `eq_of_prod_take_eq` | ported | `gsumrevinv`, `gsumswrdp1`, `gsumpfxeqwrd` (`agent_gsumw2.py`). |
| `prod_set`, `prod_erase` | open | Not attempted. |

## Finite integer ranges (`Mathlib.Order.Interval.Finset.Basic`, `Data.Int.Interval`, `Data.Finset.Range`, `Order.Interval.Set.*`)

Ported in `agent_fzr.py` (anchor `f1resfz0f1d`) and `agent_fzrh.py` (anchor
`hashxplem`). Several useful range lemmas (`ssfz12`, `fzopred`, `fzdif2`,
`fzodif1`) are in mathboxes.

| Mathlib | Status | Note |
|---|---|---|
| `Icc_eq_empty_iff`, `Ico_eq_empty_iff`, `nonempty_Icc`, `nonempty_Ico`, `Icc_self`, `Ico_self` | exists | `fzn`, `fzon`, `fzn0`, `fzon0`, `fzsn`, `fzo0` |
| `left_mem_Ico`, `right_notMem_Ico`, `insert_right_Ico` | exists | `fzolb`, `fzonel`, `fzosplitsn` |
| `Ico_subset_Ico_iff`, `Icc_subset_Icc`, `Ico_subset_Icc_self` | exists | `ssfzo12bi`, `fzss1`, `fzss2`, `fzossfz` |
| `Icc_erase_left`, `Ico_union_Ico_eq_Ico`, `Ico_disjoint_Ico_consecutive`, `Ici_inter_Ici`, `Ico_union_Ici_eq_Ici` | exists | `fzdif1`, `fzosplit`, `fzodisj`, `uzin`, `fzouzsplit` |
| `Nat.Ico_succ_right`, `Nat.Ico_succ_singleton`, `range_zero`, `range_one`, `mem_range`, `range_mono` | exists | `fzval3`, `fzosn`, `fzo0`, `fzo01`, `elfzo0`, `fzoss2` |
| `Nat.card_Icc`, `Nat.card_Ico`, `Int.card_Icc_of_le`, `card_range` | exists | `hashfz`, `hashfzo`, `hashfzo0` |
| membership forms of translation and reflection | exists | `fzaddel`, `fzoaddel`, `fzsubel`, `fzrev`, `fzshftral`, `mptfzshft` |
| `Int.card_Ioc`, `Int.card_Ioo`, `card_Ioo_eq_card_Ico_sub_one`, `card_Ioo_eq_card_Icc_sub_two` | ported | `agent_fzrh2.py`; the last two need `M < N`. |
| `Set.Ico_disjoint_Ico`, `image_add_left_Icc`, `Nat.image_sub_const_Ico`, `Ico_filter_lt`, `Ico_filter_le` | ported | `fzoin0bi`, `fzimaaddl`, `fzoimasub`, `fzorablt`, `fzorable` (`agent_fzr2.py`). |
| `image_add_left_Ico` | ported | `fzoimaaddl` (`agent_fzr3.py`). |
| `Ico_union_Ico'`, `Ico_union_Ico`, `range_image_pred_top_sub` | open | Over 30 steps each. |
| `strictMono_range`, `range_nontrivial` | blocked | Need monotonicity or nontriviality notions. |

## Infinite series (`Mathlib.Topology.Algebra.InfiniteSum.*`, `Analysis.SpecificLimits.*`)

Ported in `agent_isum.py` (anchor `isumltss`) and `agent_isum2.py` (anchor
`geoisum1c`). `Summable` over the naturals is `seq M ( + , F ) e. dom ~~>`,
`HasSum` is `seq M ( + , F ) ~~> A`, `tsum` is `sum_ k e. Z A`. Mathlib's
`Summable` is unconditional and set.mm's is conditional, so some iff
statements change meaning.

| Mathlib | Status | Note |
|---|---|---|
| `HasSum.tsum_eq`, `Summable.hasSum`, `HasSum.unique`, `tsum_add`, `tsum_mul_left`, `tsum_mul_right`, `tsum_div_const`, `tsum_nonneg`, `tsum_le_tsum`, `sum_le_tsum` | exists | `isumclim`, `isumclim2`, `climuni`, `isumadd`, `isummulc2`, `isummulc1`, `isumdivc`, `isumge0`, `isumle`, `isumless` |
| `summable_nat_add_iff`, `Summable.sum_add_tsum_nat_add`, `tsum_eq_zero_add`, `Summable.tendsto_atTop_zero` | exists | `iserex`, `isumsplit`, `isum1p`, `serf0` |
| `Summable.of_nonneg_of_le`, `Summable.of_norm`, ratio test, Cauchy product, alternating series test, `tsum_geometric_of_lt_one` | exists | `cvgcmp`, `abscvgcvg`, `cvgrat`, `mertens`, `iseralt`, `geoisum` |
| `tsum_neg`, `summable_congr` | exists in a mathbox | `isumneg`, `climeldmeq` |
| `summable_mul_right_iff`, `summable_div_const_iff`, `Summable.mul_right`, `tsum_geometric_two'`, `summable_geometric_two`, `Summable.tsum_lt_tsum_of_nonneg` | ported | `agent_isum3.py` (anchor `isumgeohalf`). |
| `Summable.tsum_le_tsum_of_inj` | hard | Reindexing along an injection. |
| `Summable.le_tsum` | naming | Generated name with no literal use; ported in `HasSum` form as `iserfvle`. |
| `summable_abs_iff` | blocked | False for conditional convergence. |
| `Summable.comp_injective`, `tsum_comm`, `tsum_prod` | hard | Reordering and double series. |

## Continuous functions on the reals and complex numbers (`Mathlib.Topology.ContinuousOn`, `Topology.Order.IntermediateValue`, `Topology.Order.Compact`)

Ported in `agent_cncf.py` (anchor `cniccbdd`). `ContinuousOn f s` on subsets
of the complex numbers is `F e. ( A -cn-> B )`. Glauco Siliprandi's mathbox
has many `cncf` lemmas. `mincncf` is a helper: `Continuous.min` is a generated
name that appears in Mathlib only in a docstring.

| Mathlib | Status | Note |
|---|---|---|
| `Metric.continuousOn_iff`, `ContinuousOn.mono`, `ContinuousOn.comp`, `continuousOn_const`, `continuousOn_id`, `ContinuousOn.add`, `sub`, `mul`, `div` | exists | `elcncf`, `rescncf`, `cncfco`, `cncfmptc`, `cncfmptid`, `addcncf`, `subcncf`, `mulcncf`, `divcncf` |
| `ContinuousOn.neg`, `pow`, sums and products, `continuousOn_singleton` | exists in a mathbox | `negcncfg`, `expcnfg`, `fsumcncf`, `fprodcncf`, `cncfdmsn` |
| `intermediate_value_Icc`, `intermediate_value_Ioo`, `intermediate_value_uIcc`, `IsCompact.exists_isMaxOn`, `IsCompact.bddAbove_image`, `ContinuousOn.image_Icc` | exists | `ivthle`, `ivth`, `ivthicc`, `evth`, `cniccbdd`, `evthicc2` |
| `ContinuousOn.sInf_image_Icc_le`, `le_sSup_image_Icc`, `exists_mem_uIcc_isFixedPt` | ported | `cncficcinflb`, `cncficcsupub`, `ivthiccfp3` (`agent_cncf2.py`). |
| Heine-Cantor in epsilon-delta form | hard | `heicant` is in a mathbox, in uniform-structure form. |
| `intermediate_value_Ici`, `Continuous.surjective` | blocked | Need limits at infinity. |

## Simple graphs (`Mathlib.Combinatorics.SimpleGraph.Basic`, `Finite`, `DegreeSum`)

Ported in `agent_sgraph.py` (anchor `fusgrvtxdgonume`), for `G e. USGraph` or
`FinUSGraph`. Adjacency is `{ A , B } e. E`; common neighbors are the
intersection of two `NeighbVtx` sets.

| Mathlib | Status | Note |
|---|---|---|
| `adj_comm`, `ne_of_adj`, `mem_neighborSet`, `notMem_neighborSet_self`, `neighborSet_top`, `eq_top_iff_forall_ne_adj` | exists | `prcom`, `usgredgne`, `nbusgreledg`, `nbgrnself`, `nbcplgr`, `iscusgredg` |
| `card_neighborSet_eq_degree`, `degree_eq_card_sub_one`, `complete_graph_degree`, `sum_degrees_eq_twice_card_edges`, `even_card_odd_degree_vertices`, `card_edgeFinset_le_card_choose_two` | exists | `hashnbusgrvd`, `usgruvtxvdb`, `cusgrrusgr`, `finsumvtxdg2size`, `fusgrvtxdgonume`, `fusgrmaxsize` |
| `Adj.degree_pos_right`, `mem_incidenceSet`, `mk'_mem_incidenceSet_iff`, `incidenceSet_inter_incidenceSet_of_adj`, `adj_of_mem_incidenceSet`, `Adj.nontrivial`, `nontrivial_of_degree_ne_zero` | ported | `agent_sgraph2.py` (anchor `fusgrvtxdgoddex`); the incidence set is `{ e e. E | A e. e }`. |
| `iUnion_incidenceSet` | ported | `usgriunincset` (`agent_sgraph3.py`). |
| complement graph, `minDegree`, `maxDegree`, graph support | blocked | Not defined in set.mm. |

## Ordinals (`Mathlib.SetTheory.Ordinal.Arithmetic`, `Ordinal.Exponential`, `Order.SuccPred.Basic`)

Ported in `agent_onsuc.py` (anchor `onsucssi`) and `agent_onar.py` (anchor
`oelimcl`). Mathlib's `a < b` is `A e. B`, `a <= b` is `A C_ B`, the successor
is `suc A`. Very dense area; Richard Penner's mathbox has more.

| Mathlib | Status | Note |
|---|---|---|
| `add_le_add_iff_left`, `add_lt_add_iff_left`, `add_left_cancel_iff`, `le_add_right`, `add_eq_zero_iff`, `add_succ`, `one_add_omega0` | exists | `oaword`, `oaord`, `oacan`, `oaword1`, `oa00`, `oasuc`, `1oaomeqom` |
| `mul_le_mul_iff_left`, `mul_lt_mul_iff_left`, `mul_right_inj`, `mul_eq_zero_iff`, `mul_add`, `mul_assoc`, `div_add_mod` | exists | `omword`, `omord`, `omcan`, `om00`, `odi`, `omass`, `omeu` |
| `opow_zero`, `opow_succ`, `one_opow`, `opow_pos`, `opow_lt_opow_iff_right`, `opow_le_opow_iff_right`, `opow_add`, `opow_mul` | exists | `oe0`, `oesuc`, `oe1m`, `oen0`, `oeord`, `oeword`, `oeoa`, `oeoe` |
| `left_le_opow`, `right_le_opow`, `Order.le_succ_iff_eq_or_le` | exists in a mathbox | `oege1`, `oege2`, `ordsssucb` |
| `Order.lt_succ_iff`, `Order.succ_le_iff`, `Order.succ_lt_succ_iff`, `Order.succ_injective`, `le_max_iff`, `max_lt_iff` | exists | `onsssuc`, `ordelsuc`, `ordsucelsuc`, `suc11`, `ordssun`, `onunel` |
| `isSuccLimit_add_iff`, `lt_add_iff`, `add_le_iff` | ported | `oalimb`, `oaelrex`, `oassral` (`agent_onar2.py`). |
| `lt_mul_iff` | open | About 75 steps. |
| `add_mul_succ` | hard | Transfinite induction. |
| ordinal subtraction, division, logarithm, casts | not applicable | Not defined in set.mm. |

## Permutations and symmetric groups (`Mathlib.Algebra.Group.End`, `GroupTheory.Perm.Support`, `Perm.Sign`, `SpecificGroups.Alternating`)

Ported in `agent_perm.py` (anchor `pmtr3ncom`) and `agent_psgn.py` (anchor
`copsgndif`). `pmTrsp` is defined only on two-element sets, so Mathlib lemmas
about `swap x x` have no counterpart. Thierry Arnoux's mathbox has cycles and
more sign facts.

| Mathlib | Status | Note |
|---|---|---|
| `Equiv.swap_apply_left`, `swap_swap`, `swap_comm`, `isSwap_iff_exists_ne_eq_swap` | exists | `pmtrprfv`, `pmtrfinv`, `prcom`, `pmtrrn2` |
| `Equiv.swap_self`, `swap_eq_refl_iff`, `sign_swap'` | blocked | No transposition of a point with itself. |
| `supportFinset_inv`, `supportFinset_mul_subset`, `supportFinset_conj`, `supportFinset_swap`, `supportFinset_eq_empty_iff` | exists | `f1omvdcnv`, `mvdco`, `f1omvdconj`, `pmtrmvd`, `fnnfpeq0` |
| `Disjoint.commute`, `sign_one`, alternating group is normal, three-cycles are even | exists in a mathbox | `symgcom2`, `psgnid`, `altgnsg`, `cyc3evpm` |
| `sign_mul`, `sign_inv`, `sign_swap`, `sign_prod_list_swap`, `mem_alternatingGroup` | exists | `psgnco`, `psgninv`, `psgnpmtr`, `psgnvalii`, `psgnevpmb` |
| `supportFinset_pow_subset`, `isConj_swap` | hard | Induction over group powers, or building a permutation. |
| `card_supportFinset_conj`, `supportFinset_swap_mul_swap` | ported | `hashmvdconj`, `pmtrcomvd` (`agent_perm3.py`). |
| `eq_sign_of_surjective_hom`, `sign_sumCongr`, `sign_subtypePerm` | blocked | Need other index types or sum types. |

## Inner product spaces (`Mathlib.Analysis.InnerProductSpace.Basic`, `Orthogonal`, `Projection.Submodule`)

Ported in `agent_ip.py` (anchor `ip2eq`), `agent_ipocv.py` (anchor `ocvcss`)
and `agent_ipcph.py` (anchor `nmpar`), for `PreHil` and `CPreHil`. The
orthocomplement works on any subset. The old `~H` development is separate.

| Mathlib | Status | Note |
|---|---|---|
| `inner_conj_symm`, `inner_eq_zero_symm`, `inner_zero_left`, `inner_self_eq_zero`, `inner_add_left`, `inner_sub_left`, `inner_smul_left`, `inner_smul_right` | exists | `ipcj`, `iporthcom`, `ip0l`, `ipeq0`, `ipdir`, `ipsubdir`, `ipass`, `ipassr` and the `cph` forms |
| `inner_self_nonneg`, `inner_self_eq_norm_sq`, `norm_inner_le_norm`, `parallelogram_law_with_norm`, `norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero`, `inner_eq_sum_norm_sq_div_four`, `ext_inner_left` | exists | `ipge0`, `nmsq`, `ipcau`, `nmpar`, `cphpyth`, `cphipval`, `ip2eq` |
| `Submodule.mem_orthogonal'`, `inf_orthogonal_eq_bot`, `orthogonal_le`, `le_orthogonal_orthogonal`, `orthogonal_gc`, `top_orthogonal_eq_bot`, `inf_orthogonal`, `isClosed_orthogonal` | exists | `elocv`, `ocvin`, `ocv2ss`, `ocvocv`, `ocvsscon`, `ocv1`, `unocv`, `ocvcss` |
| `inner_add_add_self`, `inner_sub_sub_self`, `inner_self_conj` | covered | `cph2di`, `cph2subdi`, `ipcj` with equal arguments. |
| polarization identity for the real part (`re_inner_eq_norm_add_mul_self_sub_...`) | ported as a helper | `cphreipval`; the full Mathlib name does not fit on a comment line. |
| `inner_im_symm`, `norm_inner_symm`, `re_inner_self_nonpos`, `sub_mem_orthogonal_of_inner_left` | ported | `imipcom`, `absipcom`, `iple0` (`agent_ipre.py`), `ocvsub` (`agent_ipre2.py`). |
| Pythagoras iff forms (`norm_add_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero` and the `sub` form) | ported as helpers | `cphpythre`, `cphpyth2re`, complex forms with `Re`. |
| `IsOrtho.*`, `OrthogonalFamily.*`, `real_inner_*` | blocked | No such notions. |
| `orthogonal_eq_bot_iff`, `orthogonal_orthogonal_eq_closure` | exists | `pjth`, `cldcss`, with completeness. |

## Derivatives of real and complex functions (`Mathlib.Analysis.Calculus.Deriv.*`, `Calculus.MeanValue`, `SpecialFunctions.*Deriv`)

Ported in `agent_dvmpt.py` (anchor `dvsincos`), `agent_dvlog.py` (anchor
`dvcnsqrt`) and `agent_dvmono.py` (anchor `dvle`), in the maps-to style of
`dvmptadd`. Glauco Siliprandi's mathbox has many `dv` lemmas. The chain forms
for `log`, `sqrt` and real powers need a positive inner function.

| Mathlib | Status | Note |
|---|---|---|
| `deriv_add`, `deriv_sub`, `deriv_neg`, `deriv_mul`, `deriv_div`, `deriv_const_mul`, `deriv_comp`, `deriv_sum`, `deriv_const`, `deriv_id`, `deriv_inv`, `deriv_zpow` | exists | `dvmptadd`, `dvmptsub`, `dvmptneg`, `dvmptmul`, `dvmptdiv`, `dvmptcmul`, `dvmptco`, `dvmptfsum`, `dvmptc`, `dvmptid`, `dvrec`, `dvexp3` |
| `deriv_exp`, `deriv_sin`, `deriv_cos`, `Real.deriv_log`, `Real.deriv_sqrt`, `Real.deriv_rpow_const` | exists | `dvef`, `dvsin`, `dvcos`, `dvrelog`, `dvsqrt`, `dvcxp1` |
| `deriv_tan`, inverse trigonometric derivatives, finite products | exists in a mathbox | `dvtan`, `dvasin`, `dvacos`, `dvmptfprod` |
| `HasDerivAt.unique`, `DifferentiableAt.continuousAt`, `IsLocalMin.deriv_eq_zero`, `exists_deriv_eq_zero`, `exists_deriv_eq_slope`, `is_const_of_deriv_eq_zero`, `strictMonoOn_of_deriv_pos`, `monotoneOn_of_deriv_nonneg`, L'Hopital | exists | `perfdvf`, `dvcn`, `dvferm`, `rolle`, `mvth`, `dveq0`, `dvgt0`, `dvge0`, `lhop` |
| `deriv_comp_const_add`, `deriv_comp_add_const`, `deriv_comp_const_sub`, `deriv_comp_sub_const`, `deriv_comp_neg`, `deriv_comp_mul_left` | ported | `agent_dvcomp.py` (anchor `dvmptcxp`), for functions on all of `S`. |
| chain rule for the complex logarithm (`HasDerivAt.clog`) | ported | `dvmptlog`. |
| `deriv_sinh`, `deriv_cosh` | open | Hyperbolic functions are defined only in a mathbox. |
| mean value theorems on unbounded intervals | hard | Need limits at infinity. |

## Euler's totient, multiplicative order, p-adic valuation (`Mathlib.Data.Nat.Totient`, `GroupTheory.OrderOfElement`, `NumberTheory.Padics.PadicVal.*`)

Ported in `agent_ntphi.py` (anchor `odzphi`) and `agent_ntpc.py` (anchor
`pcprmpw`). Mathlib has renamed the `padicValNat` lemmas to `multiplicity`.
set.mm's `phi` is defined only on `NN`, and `pCnt` works on rationals, so the
quotient lemmas need no divisibility hypothesis.

| Mathlib | Status | Note |
|---|---|---|
| `Nat.totient_one`, `totient_prime`, `totient_prime_pow`, `totient_mul`, `sum_totient`, `ZMod.pow_totient`, `totient_pos` | exists | `phi1`, `phiprm`, `phiprmpw`, `phimul`, `phisum`, `eulerth`, `phicl` |
| `Nat.totient_zero`, `totient_eq_zero` | blocked | `phi` is not defined at zero. |
| `orderOf_dvd_iff_pow_eq_one`, `pow_orderOf_eq_one`, `orderOf_pos` | exists | `odzdvds`, `odzid`, `odzcl`, `odzphi` |
| `Nat.totient_two_mul_of_odd`, `totient_two_mul_of_even` | ported | `phimul2odd`, `phimul2even` (`agent_ntphi2.py`). |
| `Nat.totient_mul_of_dvd`, `totient_dvd_of_dvd`, `totient_super_multiplicative`, `totient_gcd_mul_totient_mul` | hard | Need factorization or a counting bijection; the prime case of the first is the helper `phimulprmdvds`. |
| `multiplicity_mul`, `multiplicity_pow`, `multiplicity_prime_pow`, `padicValRat.neg`, `padicValRat.div`, `min_le_padicValRat_add` | exists | `pcmul`, `pcexp`, `pcid`, `pcneg`, `pcqdiv`, `pcadd` |
| `multiplicity_eq_zero_of_not_dvd`, `multiplicity_dvd_iff_le`, `pow_multiplicity_dvd`, `multiplicity_factorial`, `multiplicity_choose` | exists | `pceq0`, `pcdvdsb`, `pcdvds`, `pcfac`, `pcbc` |
| `multiplicity_prime_prime_pow`, `multiplicity_mul_pow_left`, `multiplicity_mul_pow_right`, `multiplicity_base_mul` | ported | `agent_ntpc2.py` (anchor `pclcm`). |
| `multiplicity_le_nat_log`, `Nat.le_log_iff_pow_le`, `Nat.log_lt_iff_lt_pow` | ported | `pclefllogb`, `lefllogb`, `fllogblt` (`agent_ntpc3.py`); `Nat.log` is the floor of `logb`. |
| digit-sum formulas | blocked | No digit sums in set.mm. |
| `Nat.squarefree_mul`, `coprime_of_squarefree_mul`, `squarefree_mul_iff`, `squarefree_pow_iff` | ported | `agent_ntphi3.py` (anchor `mumul`). |
| `squarefree_one`, `Prime.squarefree` | ported | `sqf1`, `sqfprm` (`agent_ntphi4.py`). |

## Special ring elements: regular, nilpotent, idempotent, irreducible (`Mathlib.Algebra.Regular.Basic`, `GroupWithZero.NonZeroDivisors`, `RingTheory.Nilpotent.*`, `Ring.Idempotent`, `Group.Irreducible.*`, `Prime.Defs`)

Ported in `agent_rrg.py` (anchor `opprdvds`) and `agent_irred.py` (anchor
`irrednegb`). `RLReg` is Mathlib's left non-zero-divisors. Nilpotent and
idempotent statements carry explicit hypotheses `( N .^ X ) = .0.` and
`( X .x. X ) = X`. A worksheet hypothesis must not be named like a set.mm
label (`id` broke a build).

| Mathlib | Status | Note |
|---|---|---|
| `mem_nonZeroDivisorsLeft_iff`, `mul_left_mem_nonZeroDivisorsLeft_eq_zero_iff`, `IsUnit.isRegular`, `mem_nonZeroDivisors_of_ne_zero` | exists | `isrrg`, `rrgeq0`, `unitrrg`, `domnrrg` |
| `IsLeftRegular.mul`, `isRegular_one`, `zero_pow`, `pow_ne_zero` | exists in a mathbox | `rrgsubm`, `1rrg`, `ringexp0nn`, `domnexpgn0cl` |
| `IsRightRegular.*`, right non-zero-divisors | blocked | No right-regular set in set.mm. |
| `le_nonZeroDivisors_of_noZeroDivisors`, `map_mem_nonZeroDivisors` | ported | `domnrrgss`, `rhmrrg` (`agent_rrg2.py`). |
| `IsLeftRegular.isUnit_of_finite` | open | Needs injective implies surjective on finite sets. |
| `IsNilpotent.neg`, `IsNilpotent.map`, `Commute.isNilpotent_mul_right`, `Commute.isNilpotent_mul_left` | ported | `ringnilneg`, `rhmnil`, `ringnilmulr`, `ringnilmull`. |
| `IsNilpotent.isUnit_one_sub`, `Commute.isNilpotent_add` | hard | Geometric sums or binomial expansion. |
| `IsReduced`, `IsRadical`, `nilpotencyClass` | blocked | No such definitions. |
| `IsIdempotentElem.zero`, `one`, `iff_eq_zero_or_one` | exists | Instances of `ringrz`, `ringridm`, `domnmuleql`. |
| `IsIdempotentElem.mul_of_commute`, `add_sub_mul_of_commute`, `map` | ported | `ringidmmulcom`, `ringidmaddsub`, `rhmidm`. |
| `Irreducible.ne_zero`, `not_isUnit`, `ne_one`, `irreducible_iff` | exists | `irredn0`, `irrednu`, `irredn1`, `isirred2` |
| `Irreducible.isUnit_of_mul_self_dvd`, `not_irreducible_pow`, `isUnit_pow_iff` | ported | `irredsqdvds`, `irredexp`, `unitexpb` (`agent_irred2.py`), commutative rings. |
| `Irreducible.map` | open | Not attempted. |
| `Irreducible.associated_of_dvd`, `Prime` element lemmas | blocked | Associated elements and `RPrime` theorems are only in mathboxes. |

## Separation and countability axioms, compactness second pass (`Mathlib.Topology.Separation.Hausdorff`, `Separation.Regular`, `Topology.Bases`, `Topology.Sequences`)

Ported in `agent_sep.py` (anchor `cnrestcmp`), `agent_ctb.py` (anchor
`1stccn`) and `agent_heq.py` (anchor `hauseqlcld`). Mathlib states several of
these for R1 or Lindelof spaces; the ports use Hausdorff or compact.

| Mathlib | Status | Note |
|---|---|---|
| `t2_separation`, `IsCompact.isClosed`, `T2Space.of_injective_continuous`, `t2_iff_isClosed_diagonal`, `isClosed_eq`, `tendsto_nhds_unique`, `normal_separation`, `normal_exists_closure_subset` | exists | `hausnei`, `hauscmp`, `cnhaus`, `hausdiag`, `hauseqlcld`, `lmmo`, `nrmsep`, `nrmsep3` |
| `Continuous.ext_on`, `Continuous.isClosed_graph` | exists in a mathbox | `hauseqcn`, `hausgraph` |
| `SecondCountableTopology.to_firstCountableTopology`, `exists_countable_dense`, subspace and product inheritance, `mem_closure_iff_seq_limit`, `continuous_iff_seqContinuous` | exists | `2ndc1stc`, `2ndcsep`, `2ndcrest`, `tx2ndc`, `1stcelcls`, `1stccn` |
| `IsCompact.elim_finite_subcover`, Tychonoff for two spaces, compact-to-Hausdorff bijection | exists | `cmpcov`, `txcmp`, `cmphaushmeo` |
| `isOpen_iUnion_countable`, `SeparatedNhds.of_finite`, `of_singleton_finset` | ported | `2ndciunctb` (`agent_ctb2.py`), `hausfisep`, `hausfisepsn` (`agent_sep2.py`). |
| `image_closure_of_isCompact` with `ContinuousOn`, `isOpen_biUnion_countable` | open | Not done. |
| `Set.Finite.t2_separation`, nested compact sets | hard | Finite or directed families. |
| `Continuous.isClosedEmbedding`, `T25Space`, `regularSpace_tfae`, filter forms, `LindelofSpace` | blocked | No embedding, T2.5 or sequential-closure notion; Lindelof is mathbox-only. |

## Integrals (`Mathlib.MeasureTheory.Integral.Bochner.*`, `IntervalIntegral.Basic`, `Analysis.SpecialFunctions.Integrals.Basic`)

Ported in `agent_itg.py` (anchor `itgpowd`). The directed integral
`S_ [ A -> B ] C _d x` had only a handful of theorems, so its algebra was the
main gap; the ports use the hypothesis style of `ditgsplit`. Glauco
Siliprandi's and Brendan Leahy's mathboxes have more `itg` lemmas.

| Mathlib | Status | Note |
|---|---|---|
| `intervalIntegral.integral_symm`, `integral_same`, `integral_of_le`, `integral_of_ge`, `integral_add_adjacent_intervals` | exists | `ditgswap`, `ditg0`, `ditgpos`, `ditgneg`, `ditgsplit` |
| fundamental theorem of calculus, integration by parts, substitution | exists | `ftc1`, `ftc2`, `ftc2ditg`, `itgparts`, `itgsubst` |
| `MeasureTheory.integral_add`, `integral_sub`, `integral_neg`, `integral_const_mul`, `integral_mono`, `setIntegral_nonneg`, `norm_integral_le_integral_norm`, `setIntegral_union`, `setIntegral_const`, `integral_re`, `integral_finsetSum` | exists | `itgadd`, `itgsub`, `itgneg`, `itgmulc2`, `itgle`, `itgge0`, `itgabs`, `itgsplit`, `itgconst`, `itgre`, `itgfsum` |
| `Integrable.add`, `.sub`, `.neg`, `.const_mul`, `.abs`, `IntegrableOn.mono_set` | exists | `ibladd`, `iblsub`, `iblneg`, `iblmulc2`, `iblabs`, `iblss` |
| `intervalIntegral.integral_comp_add_right`, `IntegrableOn.union`, `integral_sin`, `integral_cos` | exists in a mathbox | `itgsbtaddcnst`, `iblsplit`, `itgsincmulx`, `itgcoscmulx` |
| `intervalIntegral.integral_mul_const`, `integral_div`, `integral_interval_add_interval_comm`, `integral_interval_sub_interval_comm`, `norm_integral_le_abs_integral_norm`, `norm_integral_le_of_norm_le_const`, `integral_const_on_unit_interval`, `intervalIntegral.integral_finsetSum` | ported | `agent_itg2.py` (anchor `ditgge0`). |
| `integral_comp_neg`, `integral_comp_mul_right`, `integral_exp`, `integral_inv` | open | Need `itgsubst` or `ftc2ditg` with continuity work; long. |
| `integral_pos`, `integral_eq_zero_iff_of_nonneg_ae`, `integral_log`, `integral_sin_sq` | hard | Almost-everywhere reasoning or long computations. |

## Lebesgue measure on the reals and measurable functions (`Mathlib.MeasureTheory.Measure.Lebesgue.Basic`, `OuterMeasure.Basic`, `MeasurableSpace.Defs`, `Constructions.BorelSpace.*`)

Ported in `agent_volleb.py` (anchor `mbfmulc2`). Outer measure is
`( vol* ` A )`, measurable sets are `dom vol`, measurable functions are
`F e. MblFn`. Glauco Siliprandi's mathbox has general measures (`Meas`,
`SAlg`, linked to `vol` by `volmea`, `dmvolsal`) and Thierry Arnoux's has
`measures`; general lemmas there were counted as existing for `vol`.

| Mathlib | Status | Note |
|---|---|---|
| `Real.volume_Ioo`, `measure_mono`, `measure_mono_null`, `measure_iUnion_le`, `measure_union` (disjoint), `measure_union_add_inter`, continuity from below | exists | `volioo`, `volss`, `ovolssnul`, `ovoliun`, `volun`, `volinun`, `volsup` |
| `Real.volume_Icc`, `volume_Ioc`, `volume_Ico`, `volume_singleton`, `measure_union_le`, `measure_sdiff`, `MeasurableSet.iInter`, `Measurable.abs` | exists in a mathbox | `volicc`, `volioc`, `volico`, `volsn`, `meaunle`, `meadif`, `saliincl`, `ftc1anclem1` |
| `MeasurableSet.compl`, `union`, `inter`, `diff`, `iUnion`, `IsOpen.measurableSet`, intervals | exists | `cmmbl`, `unmbl`, `inmbl`, `difmbl`, `iunmbl`, `opnmbl`, `ioombl`, `icombl`, `iccmbl` |
| `Measurable.add`, `sub`, `mul`, `neg`, `const_mul`, `max`, composition with continuous maps, limits, preimages of intervals and open sets | exists | `mbfadd`, `mbfsub`, `mbfmul`, `mbfneg`, `mbfmulc2`, `mbfmax`, `cncombf`, `mbflim`, `mbfima`, `mbfimaopn` |
| `IsCompact.measurableSet`, `measure_preimage_add_right`, `measure_preimage_add`, `measure_sdiff` | ported | `cmpmbl`, `volshft`, `volshft2`, `voldif` (`agent_volleb2.py`), with the helper `mbfimacld`. |
| `Measurable.const_add`, `add_const` | naming | Generated names used only in dot form. |
| `Monotone.measurable` | hard | Probably long. |

## Natural isomorphisms, functor categories, opposite categories (`Mathlib.CategoryTheory.NatIso`, `Functor.Category`, `Opposites`)

Ported in `agent_natiso.py` (anchor `fucpropd`). Zhi Wang's mathbox has much
opposite-category and functor-composition material.

| Mathlib | Status | Note |
|---|---|---|
| `NatTrans.vcomp_app`, `id_app`, `NatIso.isIso_of_isIso_app`, `NatTrans.isIso_iff_isIso_app`, `NatIso.ofComponents` | exists | `fuccoval`, `natidfv`, `fuciso`, `invfuc` |
| `NatTrans.ext`, initial and terminal objects in the opposite, `NatTrans.op`, horizontal composition | exists in a mathbox | `nateq`, `oppcinito`, `oppctermo`, `natoppf`, `fuco22` |
| `op_comp`, `op_id`, `isIso_op`, `op_inv`, `Functor.op`, `op_epi_of_mono`, split monos in the opposite | exists | `oppcco`, `oppcid`, `oppciso`, `oppcinv`, `funcoppc`, `oppcmon`, `oppcsect` |
| `NatIso.cancel_natIso_inv_left`, `inv_inv_app` | covered | The ported `fucisorcan`, `fucinvfv` applied to the inverse. |
| `NatIso.cancel_natIso_hom_right_assoc`, `NatIso.isIso_map_iff` | ported | `fucisolcan2`, `fucisomap` (`agent_natiso2.py`). |
| `isIso_prod_iff`, `Prod.fac`, `Prod.fac'` | ported | `xpciso`, `xpcfac`, `xpcfac2` (`agent_xpccat.py`, anchor `xpccat`), with helpers `xpcsect`, `xpcinv`. |
| `ObjectProperty.isIso_hom_iff`, `hom_inv`, `FullSubcategory.id_hom` | ported | `subcfulliso`, `subcfullinv`, `subcfullid` (`agent_subcat.py`, anchor `inclfusubc`), with helpers `subciso`, `subcmon`, `subcepi`. |
| `types_comp_apply`, `types_id_apply`, `Types.initial_iff_empty` | ported | `setccofv`, `setcidfv`, `setcinito` (`agent_setcat.py`, anchor `setciso`), with helpers `setctermo`, `setcfuncco`, `setcfuncid`; names made by the `elementwise` attribute are not counted as Mathlib names. |
| monos and epis componentwise in a product category, initial and terminal objects in a full subcategory | ported as helpers | `xpcmon`, `xpcepi` (`agent_xpccat2.py`), `subcfullinito`, `subcfulltermo` (`agent_subcat2.py`). |
| `isSplitEpi_iff_surjective`, `isSplitMono_iff_injective` in the category of sets | hard | Need choice or a constructed left inverse. |
| `Prod.swap` facts, thin categories from preorders | exists in a mathbox | `swapffunc`, `swapfiso`, `prstcthin` |

## Polynomials, second pass (`Mathlib.Algebra.Polynomial.Degree.*`, `Monic`, `Eval.Defs`, `Roots`)

Ported in `agent_mon1p.py` (anchor `idomrootle`) and `agent_dgrpow.py`
(anchor `fta1`). Mathboxes hold several polynomial facts (`deg1pow`,
`mon1psubm`, `ply1unit`, `r1pid2`).

| Mathlib | Status | Note |
|---|---|---|
| `degree_X_sub_C`, `monic_X_sub_C`, `degree_add_eq_left_of_degree_lt`, `degree_C_mul`, `degree_le_zero_iff`, `dvd_iff_isRoot`, `modByMonic_X_sub_C_eq_C_eval`, `degree_modByMonic_lt`, `card_roots'` | exists | `ply1remlem`, `deg1add`, `deg1mul3`, `deg1le0`, `facth1`, `ply1rem`, `r1pdeglt`, `fta1g` |
| `degree_pow`, `Monic.mul`, `Monic.pow`, `isUnit_iff_degree_eq_zero`, `modByMonic_eq_self_iff` | exists in a mathbox | `deg1pow`, `mon1psubm`, `ply1unit`, `r1pid2` |
| `Polynomial.isUnit_iff`, `divByMonic_eq_zero_iff`, `leadingCoeff_mul_monic`, `leadingCoeff_monic_mul`, `Monic.degree_mul_comm`, `C_mul`, `isUnit_C` | ported | `agent_mon1p2.py` (anchor `fta1geq0`). |
| `eq_of_infinite_eval_eq`, `funext` for abstract polynomials | open | Need infinite rings. |
| `leadingCoeff_mul`, `root_mul`, `card_roots'`, `eq_of_infinite_eval_eq` for complex `Poly` | exists | `coemulhi`, `ofmulrt`, `fta1`, `plyexmo` |
| `leadingCoeff_pow` | hard | Induction. |

## Quotient topology and connected components (`Mathlib.Topology.Order`, `Topology.Maps.Basic`, `Topology.Connected.Basic`, `Connected.Clopen`)

Ported in `agent_qtop.py` (anchor `qtopcmap`), `agent_ccmp.py` (anchor
`conncompclo`) and `agent_conntx.py` (anchor `txconn`). The component of `A`
is written as in `conncompid`; it is empty when `A` is not a point.

| Mathlib | Status | Note |
|---|---|---|
| `isOpen_coinduced`, `IsQuotientMap.isClosed_preimage`, `continuous_coinduced_rng`, `IsQuotientMap.continuous_iff`, `coinduced_id`, `IsOpenMap.isQuotientMap` | exists | `elqtop`, `qtopcld`, `qtopid`, `qtopcn`, `idqtop`, `qtopomap` |
| `IsQuotientMap.comp`, `IsQuotientMap.of_comp_iff` | covered | Immediate from the ported `qtopco`. |
| `coinduced_le_iff_le_induced`, `continuous_iff_le_induced` | blocked | No topology induced along a general function. |
| `coinduced_sup` | open | No clean form for the join of topologies. |
| `mem_connectedComponent`, `isPreconnected_connectedComponent`, `isClosed_connectedComponent`, `IsPreconnected.union`, `closure`, `subset_closure` | exists | `conncompid`, `conncompconn`, `conncompcld`, `unconn`, `clsconn`, `connsscls` |
| `isPreconnected_iff_subset_of_disjoint`, `connectedComponentIn_*` | open | Long, or no notation. |
| `connectedComponent_pi` | hard | Products of families. |
| path connectedness, `TotallyDisconnectedSpace` | blocked | Mathbox only or not defined. |

## Operator norm (`Mathlib.Analysis.Normed.Operator.Basic`)

Ported in `agent_nmo1.py` (anchor `nmhmplusg`), for `( S normOp T )`,
`NGHom` and `NMHom`. The old `normOpOLD` Hilbert-space development is
separate.

| Mathlib | Status | Note |
|---|---|---|
| `le_opNorm`, `opNorm_nonneg`, `opNorm_le_bound`, `ratio_le_opNorm`, `opNorm_zero`, `opNorm_zero_iff`, `opNorm_add_le`, `opNorm_comp_le`, `norm_id`, `dist_le_opNorm` | exists | `nmoi`, `nmoge0`, `nmolb`, `nmoi2`, `nmo0`, `nmoeq0`, `nmotri`, `nmoco`, `nmoid`, `nmods` |
| `opNorm_le_of_ball`, `opNorm_le_of_shell`, continuity of bounded maps | exists | `nmoleub2b`, `nmoleub2a`, `nghmcn`, `nmhmcn` |
| `homothety_norm`, `opNorm_subsingleton` | ported | `nmoeqmul`, `nmosn` (`agent_nmo2.py`). |
| norm of a restriction to a subgroup | open | No Mathlib theorem; would be a helper. |
| `antilipschitz` forms | blocked | Need completeness. |
| `norm_smul`, `dist_smul₀` | exists | `nmvs`, `nlmdsdi` |

## Limits of functions at a point and at infinity (`Mathlib.Topology.Algebra.Monoid`, `Topology.Order.OrderClosed`, `Analysis.Normed.Group.Continuity`, `Topology.NhdsWithin`)

Ported in `agent_rlimfn.py` (anchor `rlimno1`, for `~~>r`) and
`agent_limcfn.py` (anchor `limcco`, for `limCC`). Glauco Siliprandi's mathbox
has many `limCC` lemmas, which count as existing.

| Mathlib | Status | Note |
|---|---|---|
| `Filter.Tendsto.add`, `sub`, `mul`, `div`, `neg`, `norm`, `re`, `im`, composition, uniqueness, order of limits (for `~~>r`) | exists | `rlimadd`, `rlimsub`, `rlimmul`, `rlimdiv`, `rlimneg`, `rlimabs`, `rlimre`, `rlimim`, `rlimcn1`, `rlimuni`, `rlimle` |
| `Filter.Tendsto.add`, `sub`, `mul`, `div`, `neg`, constants, identity (for `limCC`) | exists in a mathbox | `addlimc`, `sublimc`, `mullimc`, `divlimc`, `neglimc`, `constlimc`, `idlimc` |
| `tendsto_nhds_unique`, composition, `ContinuousAt.tendsto`, restriction, epsilon-delta form (for `limCC`) | exists | `limcmo`, `limcco`, `cnplimc`, `limcres`, `ellimc3` |
| `Filter.Tendsto.sub_const`, `mul_const`, `const_add`, `eventually_ne`, `eventually_lt` (for `~~>r`), conjugate (for `limCC`) | ported | `agent_rlimfn2.py`, `limccj` (`agent_limcfn2.py`). |
| squeeze and order of limits for `limCC` | hard | Need a limit-point hypothesis and an epsilon-delta proof. |

## Sequences, Cauchy sequences, uniform and Lipschitz maps (`Mathlib.Topology.UniformSpace.*`, `Topology.MetricSpace.Cauchy`, `EMetricSpace.Lipschitz`)

Ported in `agent_lmev.py` (anchor `lmres`), `agent_ucnco.py` (anchor
`ucncn`), `agent_metlip.py` (anchor `metucn`) and `agent_caulm.py` (anchor
`lmcau`). Lipschitz maps are stated with an explicit bound and `R e. RR+`.

| Mathlib | Status | Note |
|---|---|---|
| `tendsto_const_nhds`, `tendsto_nhds_unique`, `Filter.Tendsto.prodMk_nhds`, `IsClosed.mem_of_tendsto`, `Metric.tendsto_atTop`, `Filter.Tendsto.cauchySeq`, `cauchySeq_tendsto_of_complete`, `isComplete_iff_isClosed` | exists | `lmconst`, `lmmo`, `txlm`, `lmcld`, `lmmbr2`, `lmcau`, `cmetcau`, `cmetss` |
| `uniformContinuous_id`, `uniformContinuous_const`, `Metric.uniformContinuous_iff` | exists | `iducn`, `cstucnd`, `metucn` |
| `tendsto_iff_dist_tendsto_zero`, `cauchySeq_shift`, Banach fixed point, Heine-Cantor | exists in a mathbox | `lmclim2`, `caushft`, `bfp`, `heicant` |
| subsequences of `~~>t` and Cauchy sequences, forward shift | ported as helpers | `monoiuz`, `lmsubseq`, `causubseq`, `lmshft` (`agent_ulm2.py`, anchor `caulip`). |
| `tendsto_nhds_of_cauchySeq_of_subseq`, reverse shift for `~~>t`, `StrictMono.comp` for index maps | open | Re-indexing by `k - K`; `smonoord` is mathbox only. |
| `LipschitzWith.comp`, `LipschitzWith.cauchySeq_comp` | ported | `metlipco`, `caulip` (`agent_caulm2.py`). |
| Lipschitz maps of bounded sets, `Isometry.*` | blocked | `Bnd` and `Ismty` are mathbox-only. |

## Quadratic residues, sums of squares, divisor functions (`Mathlib.NumberTheory.LegendreSymbol.*`, `ArithmeticFunction.Misc`)

Ported in `agent_lgs.py` (anchor `lgsqrmodndvds`), `agent_lgs2.py` (anchor
`2lgs`) and `agent_sgm.py` (anchor `sgmmul`). set.mm's `/L` is the Kronecker
symbol; it differs from Mathlib's symbols at 2 and 0, so Legendre facts are
ported for odd primes. "Square mod P" is `E. x e. ZZ P || ( ( x ^ 2 ) - A )`.

| Mathlib | Status | Note |
|---|---|---|
| `legendreSym.eq_pow`, `eq_zero_iff`, `at_one`, `mul`, `mod`, `eq_one_iff`, `quadratic_reciprocity`, the values at −1 and 2 in iff form | exists | `lgsvalmod`, `lgsprme0`, `1lgs`, `lgsdirprm`, `lgsmod`, `lgsqr`, `lgsquad`, `m1lgs`, `2lgs` |
| `jacobiSym.one_right`, `trichotomy`, `mul_left`, `mul_right`, `quadratic_reciprocity` | exists | `lgs1`, `lgscl1`, `lgsdir`, `lgsdi`, `lgsquad2` |
| `jacobiSym.zero_right`, `at_neg_one`, `at_two` as explicit values | blocked | The symbol at zero differs, and the characters `chi_4`, `chi_8` are not in set.mm. |
| `jacobiSym.mod_right`, `quadratic_reciprocity_if`, `legendreSym.card_sqrts` | hard | Factorization or counting. |
| `Nat.Prime.sq_add_sq`, `Nat.sum_four_squares`, products of sums of two squares | exists | `2sq`, `4sq`, `mul2sq` |
| the two-square identity | exists | `bhmafibid1cn` |
| `Nat.euler_four_squares` | hard | `mul4sq` only gives closure. |
| `sigma_zero_apply`, `sigma_apply_prime_pow`, `isMultiplicative_sigma` | exists | `0sgm`, `sgmppw`, `sgmmul` |
| `sigma_pos`, `sigma_eq_one_iff`, `sigma_mono`, `legendreSym.eq_one_of_sq_sub_mul_sq_eq_zero` | ported | `sgmpos`, `sgmeq1`, `sgmmono` (`agent_sgm2.py`), `lgsdvdsq1`, `lgsdvdsq1b` (`agent_lgs3.py`). |

## Finite order in monoids and abelian groups (`Mathlib.GroupTheory.OrderOfElement`, `Algebra.Group.Hom.Basic`)

Ported in `agent_abltor.py` (anchor `oddvdssubg`). Finite order is written
`( O ` A ) e. NN`; commuting is a hypothesis `( A .+ B ) = ( B .+ A )`.

| Mathlib | Status | Note |
|---|---|---|
| `isOfFinOrder_inv_iff`, `IsOfFinOrder.one`, `Subgroup.commute_of_normal_of_disjoint`, `Subgroup.mul_injective_of_disjoint` | exists | `odinv`, `od1`, `nsgcom`, `subgdisjb` |
| the torsion subgroup and the kernel of multiplication by `N` | exists | `torsubg`, `oddvdssubg` |
| `Commute.orderOf_mul_eq_mul_orderOf_of_coprime` | hard | Only the abelian `odadd` exists. |
| `IsOfFinOrder.of_pow` | ported | `odnnmulgr` (`agent_o21od.py`). |
| `MonoidHom.inv_comp`, `div_comp` | exists | `coass`, `ofco` (generic composition facts). |
| torsion-group closure facts | open | Not attempted. |
| torsion-free predicates | blocked | Not defined. |

## Order isomorphisms and strictly monotone maps (`Mathlib.Order.Hom.Basic`, `Order.Interval.Set.OrderIso`, `Order.Monotone.Basic`)

Ported in `agent_ordiso.py` (anchor `isoini2`) and `agent_ordmono.py`
(anchor `monoord2`), in the relational language `H Isom R , S ( A , B )`.
Structure-based monotone maps (`Monot`) are mathbox-only.

| Mathlib | Status | Note |
|---|---|---|
| `OrderIso.symm`, `trans`, `refl`, `lt_iff_lt`, `image_Iio`, `apply_symm_apply` | exists | `isocnv`, `isotr`, `isoid`, `isorel`, `isoini`, `f1ocnvfv2` |
| `OrderIso.image_Ioi`, `isMin_apply`, `map_top'` | naming | Generated duals with no literal use; covered through converse relations. |
| closed and half-open interval images | blocked | Need the reflexive closure of a strict relation. |
| `strictMono_nat_of_lt_succ`, `monotone_nat_of_le_succ`, `antitone_nat_of_succ_le`, `StrictMono.lt_iff_lt` for real functions | exists | `smonoord` (mathbox), `monoord`, `monoord2`, `ltord1` |
| uniqueness of isomorphisms between well-orders | exists | `weisoeq`, `wemoiso` |
| `Monotone.strictMono_of_injective` | blocked | No reflexive monotone predicate in the main part. |

## Ring isomorphisms, kernels, products of rings (`Mathlib.Algebra.Ring.Equiv`, `RingTheory.Ideal.Maps`, `Algebra.Ring.Prod`)

Ported in `agent_rim.py` (anchor `drnghmeq0`), `agent_rhmker.py` (anchor
`rhmpreimaprmidl`) and `agent_xpsrhm.py` (anchor `domnmuln0`). Projections
and pairing of a product of rings are helpers naming the Lean constructions.

| Mathlib | Status | Note |
|---|---|---|
| `RingHom.mem_ker`, `injective_iff_ker_eq_bot`, `Ideal.comap` is an ideal, `Ideal.comap_isPrime`, `RingEquiv.symm`, `trans`, `map_dvd`, `RingHom.isUnit_map` | exists | `fniniseg`, `rhmkerinj`, `rhmpreimaidl`, `rhmpreimaprmidl`, `rimcnv`, `rimco`, `rhmdvdsr`, `elrhmunit` |
| `Ideal.map` under a surjection, transfer of domain, field and commutativity along isomorphisms, `RingHom.injective` for fields | exists in a mathbox | `rhmimaidl`, `ricdomn`, `ricfld`, `riccrng`, `fldhmf1` |
| `RingHom.ker_isMaximal_of_surjective` | blocked | `MaxIdeal` exists only in a mathbox. |
| intersections and sums of two-sided ideals | open | No Mathlib name pinned. |
| Chinese remainder theorem for two ideals | hard | Building the isomorphism. |
| `Prod.mk_mul_mk`, `one_eq_mk`, product is a ring | exists | `xpsmul`, `xpsring1d`, `xpsringd` |

## Nonnegative extended reals and dense order (`Mathlib.Basic.ENNReal.*`, `Order.Basic`, `Algebra.Order.Monoid.Unbundled.*`)

Ported in `agent_ennr.py` (anchor `icoshftf1o`). The extended forms are
stated for all extended reals when the hypotheses allow it.

| Mathlib | Status | Note |
|---|---|---|
| `ENNReal.add_lt_add_iff_left`, `mul_lt_mul_left`, `mul_le_mul_iff_left`, `add_lt_add`, `le_of_forall_pos_le_add` | exists | `xltadd2`, `xltmul2`, `xlemul2`, `xlt2add`, `xralrple` |
| `ENNReal.mul_right_inj` | exists in a mathbox | `xmulcand` |
| `ENNReal.top_mul_top`, `add_le_add_iff_left` | ported | `xmulpnfpnf`, `xleadd2` (`agent_o21xr.py`). |
| `ENNReal.mul_lt_top_iff`, `exists_pos_mul_lt`, `le_of_forall_lt_one_mul_le` | hard | About 45 steps of case logic over `xrge0muleqpnf`. |
| halving, truncated subtraction, inverses at zero and infinity, extended powers, coercions | blocked | Not defined in set.mm. |

## Graph walks and reachability (`Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected`, `Paths`, `Subgraph`)

Ported in `agent_walks.py` (anchor `vdn0conngrumgrv2`). Reachable is written
`E. f E. p f ( A ( WalksOn ` G ) B ) p`.

| Mathlib | Status | Note |
|---|---|---|
| `Walk.length_reverse`, `reverse_reverse`, `length_support`, `Subgraph.neighborSet_subset_verts`, `edgeSet_subset`, `connected_top_iff`, `Connected.of_subsingleton`, `IsRegularOfDegree.degree_eq`, `bot_degree`, `neighborSet_bot`, `top_adj` | exists | `revlen`, `revrev`, `wlklenvp1`, `nbgrssvtx`, `subgrprop3`, `cusconngr`, `1conngr`, `rusgrprop0`, `vtxdg0e`, `nbgr0edg`, `iscusgredg` |
| `Reachable.trans` | blocked | set.mm has no concatenation of two walks. |
| `Walk.IsTrail.reverse`, `Walk.IsPath.reverse`, `Subgraph.degree_le` | hard | Injectivity of `reverse`, or degree comparison through `VtxDeg`. |
| `Preconnected.exists_isPath`, `Reachable.nonempty_neighborSet_left`, `degree_pos_left`, `not_reachable_of_left_degree_zero` | open | About 35 steps; needs positive length of a walk between different endpoints. |
| `compl_adj`, complement regularity | blocked | set.mm has no complement graph. |

## Linear maps and spans, second pass (`Mathlib.LinearAlgebra.Span.Basic`, `Span.Defs`, `Basis.Defs`, `Algebra.Module.Torsion.Free`)

Ported in `agent_lvec2.py` (anchor `lvecinvvs2`).

| Mathlib | Status | Note |
|---|---|---|
| `LinearMap.eqOn_span`, `ext_on_range`, `Submodule.notMem_span_of_apply_notMem_span_image` | covered | Forms of the ported `lmhmeqlsp`, `lmhmeqlsp2`, `lmhmlspel`. |
| `smul_right_inj`, `smul_left_inj`, `span_singleton_eq_span_singleton`, `disjoint_span_singleton` | exists | `lvecvscan`, `lvecvscan2`, `lspsneq`, `lspdisj`, `lspdisjb` |
| `linearIndepOn_insert` (one direction) | exists in a mathbox | `lindsadd` |
| `LinearMap.ext_on_codisjoint` | ported | `lmhmeqcodisj` (`agent_o23lm.py`). |
| `Submodule.span_neg` | open | About 30 steps. |
| `Submodule.linearMap_eq_zero_iff_of_span_eq_top` | blocked | No natural notation for the zero homomorphism. |

## Distance to a set and complete subsets (`Mathlib.Topology.MetricSpace.HausdorffDistance`, `Topology.UniformSpace.Cauchy`, `MetricSpace.Bounded`)

Ported in `agent_cmet.py` (anchor `metreg`) and `agent_cmet2.py` (anchor
`cmpcmet`). set.mm's `metds` function is the extended distance (`+oo` for the
empty set), so real `infDist` lemmas are stated for it.

| Mathlib | Status | Note |
|---|---|---|
| `infEDist_zero_of_mem`, `infEDist_le_edist_of_mem`, `infEDist_le_edist_add_infEDist`, `mem_closure_iff_infEDist_zero`, `continuous_infEDist`, `le_infEDist` | exists | `metds0`, `metdsle`, `metdstri`, `metdseq0`, `metdscn`, `metdsge` |
| `infEDist_union`, `infEDist_closure`, `lipschitz_infDist_pt` | open | Over 40 steps. |
| `IsComplete.isClosed`, `IsClosed.isComplete`, `cauchySeq_tendsto_of_complete`, `complete_of_cauchySeq_tendsto` | exists | `metsscmetcld`, `cmetss`, `cmetcau`, `iscmet3` |
| `IsComplete.union` without a complete ambient space | open | `cmetun` covers the complete ambient case. |
| `cauchySeq_tendsto_of_isComplete`, `isComplete_iUnion_separated` | hard | Moving Cauchy sequences between a metric and its restriction. |
| `Metric.isBounded_*`, `TotallyBounded.*` | blocked | `Bnd` and `TotBnd` are mathbox only (`ssbnd`, `blbnd`, `bndss` are there). |

## Cardinality by injections and well-founded relations (`Mathlib.SetTheory.Cardinal.Basic`, `Cardinal.Order`, `Order.WellFounded`)

Ported in `agent_card.py` (anchor `djuinf`), `agent_card2.py` (anchor
`mptct`, uses choice) and `agent_card3.py` (anchor `sess2`). Sums of
cardinals are written with the disjoint union.

| Mathlib | Status | Note |
|---|---|---|
| `mk_le_of_injective`, `mk_le_of_surjective`, `mk_congr`, `mk_image_le`, `mk_range_le`, `mk_union_le`, `mk_prod`, `mk_sum`, `cantor`, `mk_set`, `power_*`, `mk_iUnion_le`, `mk_lt_aleph0_iff` | exists | `f1dom`, `fodomg`, `f1oen`, `imadomg`, `fnrndomg`, `undjudom`, `xpen`, `djuen`, `canth2g`, `pw2en`, `mapdom1`, `mapdom2`, `mapxpen`, `iundom`, `isfinite` |
| `mk_eq_two_iff` | exists in a mathbox | `en2pr` |
| `WellFounded.has_min`, `min_mem`, `not_lt_min`, well-order on a subset | exists | `fri`, `frminex`, `wess`, `frss`, `weinxp` |
| `Cardinal.mk_image_eq_of_injOn` | ported | `fnresimaen` (`agent_o23card.py`). |
| `Cardinal.two_le_iff'` | ported | `2domne` (`agent_o26card.py`). |
| `mk_eq_two_iff'`, `WellFounded.not_rel_apply_succ` | open | 25 to 40 steps each. |
| `StrictMono.id_le` for well-orders, `Function.Injective.isWellOrder`, `mk_le_mk_mul_of_mk_preimage_le` | hard | Transfinite argument or sums over fibres. |

## Uniform convergence (`Mathlib.Topology.UniformSpace.UniformConvergence`)

Ported in `agent_ulm.py` (anchor `ulmdm`).

| Mathlib | Status | Note |
|---|---|---|
| `TendstoUniformlyOn.tendsto_at`, `mono`, uniqueness, `tendstoUniformlyOn_empty`, `uniformCauchySeqOn`, shifts and tails | exists | `ulmclm`, `ulmss`, `ulmuni`, `ulm0`, `ulmcau`, `ulmshft`, `ulmres` |
| `TendstoUniformlyOn.add` and differences | hard | Epsilon over two argument, about 60 steps. |
| `tendstoUniformlyOn_singleton_iff_tendsto` | open | The forward direction is `ulmclm`. |

## Subring spans and two-sided ideals (`Mathlib.Algebra.Ring.Subring.Basic`, `RingTheory.Ideal.Lattice`)

Ported in `agent_subrg4.py` (anchor `rhmimasubrgint`). The smallest subring
is `|^| ( SubRing ` R )`; the sup of two subrings is the span of the union.

| Mathlib | Status | Note |
|---|---|---|
| `Subring.closure_eq` | exists in a mathbox | `rgspnid` |
| `Subring.closure_iUnion`, `closure_sUnion`, `closure_induction`, `map_sup`, `map_iSup` | hard | Indexed suprema, induction over the closure, image of a span. |
| `Subring.map_le_iff_le_comap`, `map_map`, `comap_comap`, `map_inf`, `comap_inf` | exists | Generic image and preimage facts (`funimass3`, `imaco`, `imain`). |
| intersection and sum of two two-sided ideals | ported as helpers | `2idlin`, `2idllsm` |
| `Ideal.mul_le_inf`, `mul_sup`, `sup_mul` | blocked | The ideal product exists only in the `idlsrg` mathbox. |
| `Subfield.closure_*` | blocked | No subfield span in the main part (`fldgensdrg` is in a mathbox). |

## Functions restricted to sets (`Mathlib.Data.Set.Function`)

Ported in `agent_injon.py` (anchor `fcofo`). InjOn is `Fun `' ( F |` A )`,
MapsTo `( F " A ) C_ B`, SurjOn `B C_ ( F " A )`, BijOn
`( F |` A ) : A -1-1-onto-> B`, EqOn `( F |` A ) = ( G |` A )`, LeftInvOn
`( ( G o. F ) |` A ) = ( _I |` A )`.

| Mathlib | Status | Note |
|---|---|---|
| `injOn_of_injective`, `InjOn.image_eq_image_iff`, `LeftInverse.injective`, `RightInverse.surjective`, `mapsTo_preimage` | exists | `funres11`, `f1imaeq`, `fcof1`, `fcofo`, `funimacnvss` |
| `EqOn.symm`, `trans`, `*.congr`, `MapsTo.mono`, `union`, `inter`, `SurjOn.mono`, `union`, `RightInvOn.*` | covered | One or two steps of equality or subset lemmas, or the left-inverse forms with letters swapped. |
| `eqOn_singleton`, `InjOn.preimage_image_inter`, `InjOn.mem_image_iff`, `BijOn.inter`, `BijOn.union`, `BijOn.subset_right`, `LeftInvOn.comp` | ported | `agent_o23fn.py` (anchor `coresidf1o`). |
| `injOn_pair`, `BijOn.insert` | ported | `funcnvrespr`, `f1oresunsn` (`agent_o26fn.py`). |
| `LeftInvOn.image_inter` | open | Element chasing, over 40 steps. |
| `invFunOn` lemmas, `SurjOn.exists_bijOn_subset` | blocked | No inverse-on-a-set construction in the main part. |

## Words, third pass (`Mathlib.Data.List.Basic`, `Algebra.BigOperators.Group.List.Basic`)

Ported in `agent_wrd3.py` (anchor `gsumpfxeqwrd`). Lean's `set`, `insertIdx`
and `eraseIdx` are written as splices.

| Mathlib | Status | Note |
|---|---|---|
| `getLast_append_singleton`, `getLast_replicate_succ`, `replicate_add`, `singleton_injective`, `append_right_injective`, `append_left_injective`, `mem_rotate`, `prod_inv`, `prod_zpow` | exists | `lswccats1`, `repswlsw`, `repswccat`, `s111`, `ccatlcan`, `ccatrcan`, `cshwrnid`, `gsuminv`, `gsummulgz` |
| `List.prod_reverse` | naming | Declared in Lean core, not Mathlib. |
| `prod_set'`, `replicate_right_inj'` | open | About 40 steps, or a case split on `N = 0`. |
| `length_eq_four` | hard | Four-symbol word machinery. |
| `prod_erase`, `alternatingProd_*`, `takeI_*`, `idxOf_*` | blocked | No such notions for words. |

## Commutator elements, normal subgroups, index (`Mathlib.GroupTheory.Commutator.Basic`, `Algebra.Group.Subgroup.Basic`, `GroupTheory.Index`)

Ported in `agent_conj2.py` (anchor `lagghmrn`). The commutator element is
`( ( ( A .+ B ) .- A ) .- B )`; index theorems assume a finite quotient.

| Mathlib | Status | Note |
|---|---|---|
| `normalizer_eq_top_iff`, `le_normalizer`, `center_le_normalizer`, `Normal.map`, `Normal.comap`, `normal_of_comm`, `Normal.conj_mem` | exists | `isnsg4`, `ssnmz`, `cntrnmz`, `ghmnsgima`, `ghmnsgpreima`, `ablnsg`, `nsgconj` |
| `Subgroup.normalizer_empty`, `inf_normalizer_le_normalizer_inf`, `CommGroup.normalizer_eq_top` | ported | `nmz0`, `nmzin` (`agent_o23idx.py`), `ablnmz` (`agent_o23abl.py`). |
| `isConj_*`, `Subgroup.commutator` lemmas, `relIndex*` | blocked | No `IsConj`, commutator subgroup or relative index in set.mm. |
| `commutatorElement_mul_left_eq_conj_mul`, Hall-Witt identities, `index_eq_two_iff`, `index_inf_le`, `index_map*` | hard | Long rewriting or maps of quotients. |
| `Subgroup.index_strictAnti`, `Subgroup.index_ker` | ported | `lagidxlt`, `lagidxker` (`agent_o23idx.py`). |

## Geometric sums and sums over half-open ranges (`Mathlib.Algebra.Ring.GeomSum`, `Algebra.BigOperators.Intervals`)

Ported in `agent_geosum.py` (anchor `pwm1geoser`) and `agent_geosum2.py`
(anchor `oexpneg`).

| Mathlib | Status | Note |
|---|---|---|
| `sum_range_succ_comm`, `sum_Ico_succ_top`, `sum_range_reflect`, `eq_sum_range_sub`, `sum_range_id_mul_two`, `sum_Ico_eq_sum_range`, `geom_sum_eq`, `geom_sum_mul`, `Commute.geom_sum₂_mul` | exists | `fsump1`, `fzosump1`, `fsumrev`, `telfsumo`, `arisum2`, `fsumshft`, `geoser`, `pwm1geoser`, `pwdif` |
| `Finset.prod_Ico_consecutive`, `geom_sum_pos`, `dvd_pow_sub_one_of_dvd` | ported | `fzoprodsplit`, `geosumgt0`, `dvdspwm1dvds` (`agent_o23geo.py`); the integer form of `Nat.pow_sub_pow_dvd_pow_sub_pow` is the helper `dvdspwsubdvds`. |
| `zero_geom_sum`, `neg_one_geom_sum` | ported | `geosum0`, `geosumm1` (`agent_o26geo.py`). |
| two-variable `geom_sum₂` lemmas, `geom_sum_lt` | open | Reindexing or sign analysis; 30 steps and more. |
| `prod_Ico_eq_div`, `prod_range_succ_div_prod` | blocked | Division of products needs a commutative group. |

## Compactness, third pass (`Mathlib.Topology.Compactness.Compact`, `LocallyCompact`, `Topology.Order.Compact`)

Ported in `agent_cmp3.py` (anchor `txcmpb`) and `agent_cmp3r.py` (anchor
`evth2`).

| Mathlib | Status | Note |
|---|---|---|
| `local_compact_nhds`, `IsOpen.locallyCompactSpace`, `IsClosed.locallyCompactSpace`, `isCompact_iUnion`, `IsCompact.exists_isMinOn`, `exists_isMaxOn`, `isCompact_Icc` | exists | `nllyi`, `nllyrest`, `cldllycmp`, `fiuncmp`, `evth2`, `evth`, `icccmp` |
| `exists_compact_between`, `exists_compact_superset`, `Pi.locallyCompactSpace` | hard | Finite subcovers of neighborhoods, products of families. |
| `IsCompact.isBounded` in ball form, `Homeomorph` preserving local compactness | open | Over 40 steps, or not checked. |
| `IsCompact.exists_isGLB`, `exists_isLUB` | blocked | No `IsLUB` predicate; content is in `recmpsup`, `recmpinf`. |

## Group isomorphisms and images of cyclic subgroups (`Mathlib.Algebra.Group.Subgroup.Map`, `Subgroup.Ker`, `ZPowers.Basic`, `GroupTheory.Subgroup.Center`)

Ported in `agent_gim.py` (anchor `ghmcntr2`). `MonoidHom.ofInjective` and
`Subgroup.equivMapOfInjective` are helpers naming the constructions.

| Mathlib | Status | Note |
|---|---|---|
| `MonoidHom.isOfFinOrder`, `Monoid.exponent_*` under homs, `MulEquiv.orderOf_eq`, `orderOf_map_dvd`, `MulEquiv.symm`, `trans`, `ofBijective`, `map_eq_one_iff`, `MulEquiv.isCyclic` | exists | `odnnmhm`, `gexghmf1`, `gexghmfo`, `gexgim`, `odmhmf1`, `odmhmdvds`, `gimcnv`, `gimco`, `isgim2`, `gim0to0`, `giccyg` |
| `MulEquiv.apply_symm_apply` and relatives | exists | Generic `f1ocnvfv*` facts through `gimf1o`. |
| `Subgroup.comap_injective_isMulCommutative` | open | `gicabl` is only in a mathbox. |
| `Subgroup.map_equiv_normalizer_eq` | hard | Over 40 steps. |

## Indexed unions and intersections (`Mathlib.Data.Set.Lattice.*`)

Ported in `agent_iun2.py` (anchor `imauni`). Nearly everything in these
files exists already; see the worksheet for the twenty gaps found.

| Mathlib | Status | Note |
|---|---|---|
| `iUnion_subset_iff`, `subset_iInter_iff`, `iUnion_mono`, `inter_iUnion`, `union_iInter`, `iUnion_comm`, `biUnion_union`, `biUnion_singleton`, `image_iUnion`, `preimage_iUnion`, `preimage_iInter`, `prod_iUnion`, `sUnion_union`, `sInter_union`, `sUnion_subset_iff`, `PairwiseDisjoint.subset` | exists | `iunss`, `ssiin`, `ss2iun`, `iunin2`, `iinun2`, `iuncom`, `iunxun`, `iunxsn`, `imaiun`, `iunpreima`, `iinpreima`, `xpiundi`, `uniun`, `intun`, `unissb`, `disjss1` |
| `biUnion_insert`, `iUnion_eq_empty` | exists in a mathbox | `iunxunsn`, `iuneq0` |
| `Set.biUnion_mono`, `Set.biInter_mono` | ported | `iunss12`, `iinss12` (`agent_o25iun.py`). |
| `sUnion_inter_sUnion`, `iUnion_symmDiff_subset`, `iUnion_iUnion_eq_left` | open | Not attempted or would need `lean=None`. |

## Filters, limits and cluster points, second pass (`Mathlib.Order.Filter.Ultrafilter.Defs`, `Topology.ClusterPt`)

Ported in `agent_fil2.py` (anchor `cnfcf`). Mathlib's `f ≤ g` is `g C_ f`.

| Mathlib | Status | Note |
|---|---|---|
| `ClusterPt.of_le_nhds`, `ClusterPt.mono`, `Ultrafilter.clusterPt_iff`, `isCompact_iff_ultrafilter_le_nhds`, `Ultrafilter.map`, `le_nhds_iff` | exists | `flimfcls`, `fclsss2`, `uffclsflim`, `ufilcmp`, `fmufil`, `flimopn` |
| `tendsto_const_nhds`, `clusterPt_principal_iff`, `Ultrafilter.inf_neBot_iff`, `Filter.map_const` | ported | `flfconst`, `fclsfgnei`, `ufilfilssb`, `fmconst` (`agent_o26fil.py`). |
| `Ultrafilter.finite_sUnion_mem_iff` | hard | Induction over finite sets. |

## Polynomials, third pass (`Mathlib.Algebra.Polynomial.Degree.*`, `Div`, `Monic`, `Eval.Defs`)

Ported in `agent_ply3.py` (anchor `deg1moncom`).

| Mathlib | Status | Note |
|---|---|---|
| `coeff_C`, `coeff_C_mul_X_pow`, `degree_C_le`, `degree_X_pow_le`, `zero_modByMonic`, `modByMonic_eq_zero_iff_dvd`, `eval_X_pow` | exists | `coe1sclfv`, `coe1tm`, `deg1sclle`, `deg1pwle`, `r1p0`, `dvdsr1p`, `evl1varpwval` |
| `IsRoot` facts, `natDegree_*` | blocked | No root predicate or `natDegree` for `Poly1`. |

## Parity of integers (`Mathlib.Algebra.Ring.Int.Parity`, `Algebra.Group.Int.Even`, `Algebra.Ring.Parity`)

Ported in `agent_parity.py` (anchor `n2dvdsexpbd`). Even is `2 || N`, odd is
`-. 2 || N`.

| Mathlib | Status | Note |
|---|---|---|
| `Even.add`, `Odd.add_odd`, `Odd.sub_odd`, `Odd.mul`, `Odd.pow`, `Int.even_iff`, `Int.odd_iff`, `Int.natAbs_even`, `Int.eight_dvd_sq_sub_one_of_odd` | exists | `dvds2add`, `opoe`, `omoe`, `n2dvdsmulbd`, `n2dvdsexpbd`, `mod2eq0even`, `mod2eq1n2dvds`, `dvdsabsb`, `sqoddm1div8z` |
| `Int.two_mul_ediv_two_add_one_of_odd` | exists in a mathbox | `oddfl` |
| `Int.even_sign_iff`, `Int.sq_emod_four`, `Nat.add_one_lt_of_even`, `neg_one_pow_eq_pow_mod_two` | ported | `2dvdssgn`, `sqmod4`, `evenltp1d`, `m1expmod2` (`agent_o25par.py`). |
| `Int.four_dvd_add_or_sub_of_odd` | hard | Case split modulo 4, over 40 steps. |

## Symmetric matrices and matrix times vector (`Mathlib.LinearAlgebra.Matrix.Symmetric`, `Data.Matrix.Mul`)

Ported in `agent_mat4.py` (anchor `mattposf1`) and `agent_mat4b.py` (anchor
`mavmul0g`). Symmetric is `tpos M = M`; `mulVec` is the square case only.

| Mathlib | Status | Note |
|---|---|---|
| `Matrix.IsSymm.ext_iff`, `isSymm_zero`, `isSymm_one`, `isSymm_diagonal`, `one_mulVec`, `mulVec_mulVec`, `mul_add`, `smul_mul`, `det_fin_two` | exists | `tpossym`, `mattpos0`, `mattpos1`, `dmattpos`, `1mavmul`, `mavmulass`, `mamudi`, `mamuvs1`, `m2detleib` |
| `Matrix.mulVec_neg`, `neg_mulVec`, `mulVec_sub`, `sub_mulVec`, `mulVec_smul`, `smul_mulVec` | ported | `agent_o26mat.py` (anchor `mavmuldir`). |
| `Matrix.isSymm_smul_iff` | open | Needs an invertible scalar. |
| `Matrix.IsSymm.pow` | hard | Induction. |
| `IsSymm.map`, `submatrix`, `fromBlocks` | blocked | No matching constructions. |

## Normed rings and algebra maps (`Mathlib.Analysis.Normed.Ring.Basic`, `Normed.Module.Basic`)

Ported in `agent_nlm2.py` (anchor `nlmdsdir`), `agent_nlm2g.py` (anchor
`nmleadd`), `agent_nlm2c.py` (anchor `ncvs1`).

| Mathlib | Status | Note |
|---|---|---|
| `norm_add_le_of_le`, `norm_sub_le_of_le`, `norm_le_insert`, `norm_nsmul_le`, `norm_sub_eq_zero_iff`, `norm_sub_norm_le`, `norm_smul_of_nonneg`, `norm_smul_inv_norm` | exists | `nmtrile`, `nmmtrile`, `nmlesub2`, `nmmulgle`, `nmsubeq0`, `nmrtri`, `ncvsge0`, `ncvs1` |
| `norm_smul_le`, `norm_mul_le`, `norm_pow_le` | covered | Weaker than `nmvs`, `nmmul`, `nmexp`. |
| `norm_zsmul`, `norm_natCast` | exists in a mathbox | `nmmulg`, `zrhnm` |
| `norm_add_sub_norm_sub_le_two_mul_min` | open | Minimum written with `if`, over 40 steps. |
| `dist_inv_inv₀`, `norm_commutator_sub_one_le` | hard | About 65 steps. |

## Rational numbers and irrationals (`Mathlib.Data.Rat.Lemmas`, `Algebra.Order.Ring.Unbundled.Rat`, `NumberTheory.Real.Irrational`)

Ported in `agent_qnum.py` (anchor `posqsqznn`) and `agent_qirr.py` (anchor
`sqrt2irr`). Irrational is membership in `( RR \ QQ )`.

| Mathlib | Status | Note |
|---|---|---|
| `Rat.num_pos`, `num_div_den`, `mul_den_eq_num`, `den_eq_one_iff`, `mul_self_num`, `exists_rat_btwn`, `irrational_sqrt_two`, `Irrational.add_ratCast`, `mul_ratCast` | exists | `qnumgt0`, `qeqnumdivden`, `qmuldeneqnum`, `qden1elz`, `numsq`, `qbtwnre`, `sqrt2irr0`, `irradd`, `irrmul` |
| `Rat.num_neg_eq_neg_num`, `Rat.num_intCast` | exists in a mathbox | `numdenneg`, `znumd`, `zdend` |
| `Rat.num_eq_zero`, `num_nonneg`, `den_pos` | naming | Declared in Lean core, not Mathlib. |
| `Rat.num_ne_zero`, `num_lt_denom_iff`, `sub_den_dvd`, `add_intCast_den`, `inv_natCast_num_of_pos`, `den_inv_of_ne_zero`, `div_int_inj`, `Irrational.ne_int`, `irrational_neg_iff`, `irrational_inv_iff`, `div_cases`, `ratCast_div`, `of_zpow` | ported | `agent_o25q.py` (anchor `dendivcoprm`), `agent_o25ir.py` (anchor `irrbtwn`); inverse and division forms need a nonzero hypothesis. |

## Complex polynomials and more degree facts (`Mathlib.Algebra.Polynomial.Degree.*`, `Coeff`, `Monic`)

Ported in `agent_ply3c.py` (anchor `dgrsubl`, complex `Poly`) and
`agent_ply4.py` (anchor `deg1ltmulvr1`, `Poly1`).

| Mathlib | Status | Note |
|---|---|---|
| `natDegree_C`, `natDegree_X`, `natDegree_pow`, `natDegree_mul`, `natDegree_add_le`, `natDegree_comp`, `coeff_add`, `coeff_mul`, `leadingCoeff_mul`, `card_roots'`, `root_mul`, `dvd_iff_isRoot` (complex) | exists | `0dgr`, `dgrid`, `dgrpow`, `dgrmul`, `dgradd`, `dgrco`, `coeadd`, `coemul`, `coemulhi`, `fta1`, `ofmulrt`, `facth` |
| `eval_add`, `eval_mul`, `eval_sub`, `eval_neg`, `eval_pow`, `eval_smul` (`Poly1`) | exists | `evl1addfv`, `evl1mulfv`, `evl1subfv`, `evl1negfv`, `evl1expfv`, `evl1vsfv` |
| `Monic.mul`, `Monic.pow` | exists in a mathbox | `mon1psubm` |
| `degree_X_sub_C_le`, `monic_X_pow_sub_C`, `degree_X_pow_sub_C`, `leadingCoeff_X_pow_sub_C` | ported | `agent_o26ply.py` (anchor `deg1pwaddcldg`). |
| `leadingCoeff_X_sub_C` without `CRing`, derivative facts for complex polynomials | open | Not attempted. |

## Product topology, third pass (`Mathlib.Topology.Constructions.SumProd`)

Ported in `agent_tx3.py` (anchor `neitxex`).

| Mathlib | Status | Note |
|---|---|---|
| `continuous_fst`, `continuous_snd`, `Continuous.prodMk`, `continuous_swap`, `Continuous.comp₂`, `isClosed_diagonal`, `isClosed_eq`, `isOpen_ne_fun`, `Homeomorph.prodCongr` | exists | `tx1cn`, `tx2cn`, `cnmpt1t`, `txswaphmeo`, `cnmpt12`, `hausdiag`, `hauseqlcld`, `hausneopn`, `txhmeo` |
| `Continuous.ext_on`, `Continuous.isClosed_graph` | exists in a mathbox | `hauseqcn`, `hausgraph` |
| `ContinuousAt.fst`, `ContinuousAt.snd` | ported | `cnp1st`, `cnp2nd` (`agent_o25tx.py`). |
| `DenseRange.prodMap` | open | Closure of a product, about 30 steps. |
| `Homeomorph.prodAssoc`, T0 and regular products | hard | Converse of a nested mapping; over 40 steps. |
| `isOpenMap_fst`, `isOpenMap_snd`, `frontier_prod_eq`, `nhds_prod_eq` | blocked | No open map notion, no frontier. |

## Algebra spans and scalar injection (`Mathlib.Algebra.Algebra.Basic`, `Algebra.Subalgebra.Lattice`)

Ported in `agent_assa2.py` (anchor `asclgsummgp`). A subalgebra is a set that
is both a subring and a subspace. The injectivity facts are stated for a
division ring of scalars and a nonzero algebra.

| Mathlib | Status | Note |
|---|---|---|
| `Algebra.adjoin_mono`, `subset_adjoin`, `adjoin_eq`, `adjoin_eq_ring_closure` | exists | `aspss`, `aspssid`, `aspid`, `aspval2` |
| `Algebra.adjoin_union`, `adjoin_eq_span`, `adjoin_induction`, `AlgHom` lemmas | blocked | No sup of subalgebras, no induction principle, no algebra homomorphisms in the main part. |
| `Algebra.adjoin_insert_adjoin`, `adjoin_insert_algebraMap` | ported | `aspunsnasp`, `aspunsnascl` (`agent_o26assa.py`). |
| `Algebra.algebraMap_self` | open | Needs the unit of `ringLMod`. |

## Zero objects and isomorphic objects under functors (`Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects`, `Functor.FullyFaithful`)

Ported in `agent_cat5.py` (anchor `initoiso`).

| Mathlib | Status | Note |
|---|---|---|
| `IsZero.isInitial`, `isTerminal`, `isIso_of_mono_of_isSplitEpi`, `Functor.comp_map`, `Functor.assoc`, `prod_id`, `prod_comp` | exists | `iszeroi`, `monsect`, `cofu2`, `cofuass`, `xpcid`, `xpcco` |
| `IsZero.op` | exists in a mathbox | `oppczeroo` |
| `IsZero.of_iso`, `Iso.isZero_iff` | hard | `termoeu2` is only in a mathbox. |
| `IsZero.obj`, `Functor.isZero`, whiskering | blocked | Zero objects of functor categories; whiskering is mathbox only. |

## Derivatives, third pass (`Mathlib.Analysis.Calculus.Deriv.*`, `ContDiff.Deriv`, `IteratedDeriv.Defs`)

Ported in `agent_dv3.py` (anchor `dv11re`), `agent_dv3c.py` (anchor
`dvmptlog`), `agent_dv3n.py` (anchor `cpnres`).

| Mathlib | Status | Note |
|---|---|---|
| `Real.deriv_exp`, `Real.deriv_cos`, `iteratedDeriv_const` | exists in a mathbox | `dvsef`, `dvcosre`, `dvnmptconst` |
| `iteratedDeriv_zero`, `iteratedDeriv_succ`, `ContDiff.of_le`, `deriv_div_const`, `deriv_zpow`, `Convex.norm_image_sub_le_of_norm_deriv_le` | exists | `dvn0`, `dvnp1`, `cpnord`, `dvmptdivc`, `dvexp3`, `dvlip` |
| `Convex.image_sub_lt_mul_sub_of_deriv_lt` | open | Needs a strict form of `dvle`. |
| `ContDiff.iterate_deriv` at order infinity | blocked | `C^n` is indexed by `NN0` only. |

## Homotopies, paths and the unit interval (`Mathlib.Topology.Homotopy.Basic`, `Topology.Path`, `Topology.UnitInterval`)

Ported in `agent_pht.py` (anchor `pcophtb`) and `agent_pht2.py` (anchor
`iimulcn`). Joined is `E. f e. ( II Cn J ) ( ( f ` 0 ) = A /\ ( f ` 1 ) = B )`,
homotopic is `( F ( J Htpy K ) G ) =/= (/)`.

| Mathlib | Status | Note |
|---|---|---|
| `Path.Homotopic.refl`, `symm`, `trans`, `hcomp`, `map`, `reparam`, `Homotopy.refl`, `symm`, `trans`, `Path.trans_apply`, `Path.map_trans` | exists | `phtpcer`, `pcohtpy`, `phtpcco2`, `reparpht`, `htpyid`, `htpycom`, `htpycc`, `pcovalg`, `copco` |
| path connected and simply connected spaces | exists in a mathbox | `pconnconn`, `cnpconn`, `txpconn`, `sconnpconn`, `cvxsconn`; `PConn` and `SConn` are mathbox only. |
| `Path.trans_symm`, `Path.Homotopic.symm₂` | hard | Piecewise case splits at one half. |
| `Path.trans_range`, `unitInterval.mul_pos_mem_iff` | open | About 50 steps, or not attempted. |

## Sums of subgroups and subspaces (`Mathlib.Algebra.Group.Pointwise.Set.Basic`, `Subgroup.Lattice`, `Subgroup.Pointwise`, `Module.Submodule.Lattice`)

Ported in `agent_lsm3.py` (anchor `lsmhash`) and `agent_lsm3b.py` (anchor
`lsmcl`).

| Mathlib | Status | Note |
|---|---|---|
| modular law, `Subgroup.card_dvd_of_le`, `sup_comm`, `sup_assoc`, `sup_le`, `Submodule.mem_sup`, `Subgroup.mul_injective_of_disjoint` | exists | `lsmmod`, `lagsubgss`, `lsmcom`, `lsmass`, `lsmlub`, `lsmelval`, `subgdisjb` |
| `Submonoid.closure_mul_le`, `sup_eq_closure_mul`, `disjoint_def'`, `Set.inter_mul_union_subset_union`, `union_mul_inter_subset_union` | ported | `agent_o26lsm.py` (anchor `lsmnsg`). |
| `Submodule.sub_mem_sup` | exists | `lsmelvalmi` with `lsssubg`. |
| `Subgroup.normalizer_le_normalizer_sup_normal` | hard | Well over 40 steps. |
| `Subgroup.iSup_normal`, `IsComplement'` facts | blocked | Indexed suprema, no complement predicate. |

## Arithmetic functions (`Mathlib.NumberTheory.ArithmeticFunction.Moebius`, `VonMangoldt`, `NumberTheory.Chebyshev`, `PrimeCounting`)

Ported in `agent_arith.py` (anchor `chpub`). Squarefree is written
`( mmu ` A ) =/= 0`.

| Mathlib | Status | Note |
|---|---|---|
| `moebius_apply_of_squarefree`, `abs_moebius_le_one`, `isMultiplicative_moebius`, `coe_moebius_mul_coe_zeta`, `vonMangoldt_apply_prime`, `vonMangoldt_nonneg`, `vonMangoldt_sum`, `Chebyshev.psi_nonneg`, `theta_mono`, `theta_le_psi`, `monotone_primeCounting`, `sigma_one_apply_prime_pow`, `primorial_pos` | exists | `muval2`, `mule1`, `mumul`, `musum`, `vmaprm`, `vmage0`, `vmasum`, `chpge0`, `chtwordi`, `chtlepsi`, `ppiwordi`, `1sgmppw`, `prmocl` |
| `sum_moebius_mul_log_eq`, `theta_le_log4_mul_x`, `psi_eq_sum_theta`, `primorial_le_four_pow` | hard | Mobius inversion, case splits or induction. |
| `sigma_eq_zero`, `sigma_pos_iff` | blocked | `sigma` is only defined on `NN`. |
| `theta_eq_log_primorial`, `sigma_eq_sum_div` | open | Reindexing. |

## Infinite sums in topological groups (`Mathlib.Topology.Algebra.InfiniteSum.*`)

Ported in `agent_tsms.py` (anchor `tlmtgp`). Where the additive name is
never used literally, the declared multiplicative name is cited.

| Mathlib | Status | Note |
|---|---|---|
| `hasSum_zero`, `HasSum.add`, `HasSum.neg`, `HasSum.sub`, `HasSum.unique`, `HasSum.map`, `Equiv.hasSum_iff`, `HasSum.add_disjoint`, `HasSum.prod_fiberwise` | exists | `tsms0`, `tsmsadd`, `tsmsinv`, `tsmssub`, `haustsms`, `tsmsmhm`, `tsmsf1o`, `tsmssplit`, `tsmsxp` |
| `HasSum.smul_const` | hard | The needed homomorphism is only in a mathbox. |
| `HasSum.update`, `tsum_zero`, `tsum_add`, `Summable.hasSum` | blocked | No function update notation and no `tsum` operator. |

## Complex logarithm and argument (`Mathlib.Analysis.SpecialFunctions.Complex.Log`, `Complex.Arg`)

Ported in `agent_clog.py` (anchor `loggenegrec`). The argument is
`( Im ` ( log ` A ) )`.

| Mathlib | Status | Note |
|---|---|---|
| `Complex.log_re`, `log_one`, `log_neg_one`, `log_I`, `exp_log`, `neg_pi_lt_log_im`, `abs_arg_le_pi`, `cos_arg`, `exp_two_pi_mul_I`, `exp_pi_mul_I`, `norm_exp` | exists | `relog`, `log1`, `logm1`, `logi`, `eflog`, `logimcl`, `abslogimle`, `cosargd`, `ef2pi`, `efipi`, `absef` |
| `Complex.arg_conj`, `arg_inv`, `exp_eq_exp_iff_exists_int` | exists in a mathbox | `argcj`, `arginv`, `ef11d` |
| `Complex.arg_eq_pi_div_two_iff`, `arg_eq_neg_pi_div_two_iff`, `arg_lt_pi_iff`, `abs_arg_le_pi_div_two_iff`, `arg_of_re_nonneg`, `arg_of_im_neg` | ported | `agent_o28arg.py` (anchor `atantayl3`). |
| `Complex.log_conj` with arg not pi, `arg_le_pi_div_two_iff`, `arg_of_re_neg_of_im_nonneg` | open | Case split with `cosord`, about 45 steps. |
| `Complex.log_zero`, `arg_zero`, `arg_exp`, `Real.Angle` forms | blocked | Log of 0 is undefined; no `toIocMod`, no angles. |

## Integrals and measurable functions, another pass (`Mathlib.MeasureTheory.Integral.Bochner.Set`, `IntervalIntegral.Basic`)

Ported in `agent_itg4.py` (anchor `ditgsubcom2`) and `agent_itg4b.py`
(anchor `coscn`).

| Mathlib | Status | Note |
|---|---|---|
| `integral_Icc_eq_integral_Ioo`, `integral_zero`, `integrable_zero` | exists | `itgioo`, `itgz`, `ibl0` |
| `Measurable.re`, `Measurable.im`, `Integrable.re` | reverse | One direction of `ismbfcn`, `iblcn`. |
| `Measurable.clog` | hard | `log` is not continuous on `CC`. |
| `integrableOn_Icc_iff_integrableOn_Ioc` and relatives, `intervalIntegral.integral_mono_interval` | open | Same proof as `itgioc`; not attempted. |

## Sizes of finite sets, third pass (`Mathlib.Data.Finset.Card`, `Data.Fintype.Card`, `Combinatorics.Enumerative.DoubleCounting`, `Combinatorics.Pigeonhole`)

Ported in `agent_hash3.py` (anchor `hashinn0`) and `agent_hash3s.py` (anchor
`hashrabrex`).

| Mathlib | Status | Note |
|---|---|---|
| `Fintype.card_le_of_injective`, `Fintype.card_fun`, `Fintype.card_perm`, `card_powersetCard`, `card_product`, `card_powerset`, `card_biUnion` | exists | `hashf1dmcdm`, `hashmap`, `hashfac`, `hashbc`, `hashxp`, `hashpw`, `hashiun` |
| `Finset.card_eq_sum_ones`, `exists_ne_map_eq_of_card_lt_of_maps_to` | exists in a mathbox | `1enum`, `hashnexinj` |
| `Finset.card_biUnion_le`, `exists_card_fiber_lt_of_card_lt_mul` | hard | Induction, or about 60 steps. |
| `Set.ncard_exchange'`, `powersetCard_eq_empty`, `card_mul_eq_card_mul` | open | Not attempted. |

## Continuous function compositions (`Mathlib.Analysis.SpecialFunctions.Exp`, `Pow.Continuity`, `Analysis.RCLike.Basic`)

Ported in `agent_cncf3.py` (anchor `sqrtcn`): a standard function applied to
a continuous function, in `-cn->` form.

| Mathlib | Status | Note |
|---|---|---|
| `ContinuousOn.const_mul` | exists in a mathbox | `mulc1cncfg` |
| `ContinuousOn.comp`, `intermediate_value_Icc'`, `continuousOn_iff_continuous_restrict` | exists | `cncfcompt2`, `ivthle2`, `cncfcn` |
| `ContinuousOn.rpow_const` (positive base), real sine and cosine into `RR` | ported | `rpcxpcncf`, `resincncfg`, `recoscncfg` (`agent_o28cn.py`). |
| `ContinuousOn.strictMonoOn_of_injOn_Icc'` | hard | Not attempted. |

## Lattice disjointness and complements (`Mathlib.Order.Lattice`, `Order.Disjoint`)

Ported in `agent_lat3.py` (anchor `clatglbeq1sn`). Disjoint is
`( X ./\ Y ) = .0.`, codisjoint `( X .\/ Y ) = .1.`; bounded distributive
lattices are stated as `DLat` plus `CLat`. This replaces the older note that
these lemmas were blocked.

| Mathlib | Status | Note |
|---|---|---|
| `sup_congr_left`, `sup_eq_sup_iff_left`, `inf_eq_sup`, `inf_lt_sup`, `inf_le_sup`, `sup_left_idem`, `le_iff_exists_sup`, `sSup_insert`, `sSup_pair`, `sSup_empty`, `sInf_le_sSup`, `bot_sup_eq`, `sup_eq_bot_iff`, `le_bot_iff` | exists | `latjcongld`, `latjcongl`, `latmeqj`, `latmltj`, `latmlej`, `latjlidm`, `latleexj`, `clatlubins`, `clatlubpr`, `clatlub0`, `clatglblelub`, `clatj01`, `clatjeq0`, `clatle0` |
| `Disjoint.mono_left`, `Disjoint.sup_left`, `IsCompl.inf_right_eq_bot_iff` | covered | Commuted forms or instances of the ported ones; `Disjoint.inf_left`, `inf_right` are `clatdisjml`, `clatdisjmr` (`agent_o28lat.py`). |
| `codisjoint_inf_left`, `Codisjoint.mono`, `Codisjoint.ne` | naming | Generated by `to_dual`, never used literally. |
| `IsCompl.Antitone`, `IsCompl.sup_inf`, `sup_left_inj_of_disjoint` | open | 30 to 45 steps each. |
| monotone maps between posets | blocked | `Monot` is only in a mathbox. |

## Division identities and characteristic (`Mathlib.Algebra.Group.Basic`, `Algebra.CharP.Algebra`)

Ported in `agent_drng3.py` (anchor `dvrhalfsub`) and `agent_drng3c.py`
(anchor `domnchr`). The `dvr` theorems hold for units of any ring.

| Mathlib | Status | Note |
|---|---|---|
| `inv_mul_eq_div`, `mul_div_right_comm`, `div_mul_eq_div_div`, `mul_div_mul_comm`, `same_add_div` | reverse | Of `flddvinvmul`, `flddvmul`, `flddvdv1`, `fldmuldvdv`, `dvraddidl`. |
| `div_div_self`, `div_self_mul_self`, `one_div_ne_zero` | covered | Instances of `drngdvid`, `drngdvcan1`, `drngdvn0`. |
| `neg_div_neg_eq`, `inv_neg`, `mul_div_assoc`, `div_one`, `map_inv₀`, `map_div₀`, `RingHom.injective` for division rings, `Subfield.inv_mem` | exists | `dvr2neg`, `unitinvneg`, `dvrass`, `dvr1`, `rhmunitinv`, `rhmdvr`, `drnghmf1`, `sdrginvcl` |
| `mul_inv_rev` for division rings | exists in a mathbox | `drnginvmuld` |
| `Subfield.closure` lemmas | blocked | `fldGen` is only in a mathbox. |

## Inverse trigonometric functions and tangent (`Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse`, `Arctan`, `Complex`)

Ported in `agent_atan.py` (anchor `atancn`).

| Mathlib | Status | Note |
|---|---|---|
| `Real.sin_arcsin`, `arcsin_sin`, `cos_arcsin`, `sin_arccos`, `cos_arccos`, `arcsin_neg`, `arcsin_one`, `tan_arctan`, `arctan_tan`, `arctan_zero`, `arctan_one`, `arctan_neg`, `arctan_mem_Ioo`, `arctan_strictMono`, `cos_arctan` | exists | `sinasin`, `reasinsin`, `cosasin`, `sinacos`, `cosacos`, `asinneg`, `asin1`, `tanatan`, `atantan`, `atan0`, `atan1`, `atanneg`, `atanbnd`, `atanord`, `cosatan` |
| `arcsin_eq_pi_div_two`, `arccos_eq_zero`, `arccos_eq_pi`, `tan_int_mul_pi_div_two` | blocked | Depend on Mathlib's values outside the domain. |
| `arcsin_nonneg`, `arcsin_pos`, `arccos_pos`, `arccos_le_pi_div_two`, `sin_arctan_pos`, order of arcsine and arccosine | ported | `agent_o28atn.py` (anchor `tansub`). |
| `arcsin_eq_arctan`, `arctan_inv_of_pos`, `arctan_add`, `Complex.tan_conj` | hard | Need facts only in a mathbox, or conjugates of sine and cosine. |

## Cyclic groups and group exponent, second pass (`Mathlib.GroupTheory.Exponent`, `SpecificGroups.Cyclic.Subgroup`)

Ported in `agent_cyg2.py` (anchor `cygghmend`).

| Mathlib | Status | Note |
|---|---|---|
| `Monoid.exponent_dvd`, `IsCyclic.iff_exponent_eq_card`, `isCyclic_of_subsingleton`, `IsOfFinOrder.powers_eq_image_range_orderOf` | exists | `gexdvds2`, `cyggexb`, `0cyg`, `odf1o2` |
| `Monoid.exponent_eq_iSup_orderOf`, `IsCyclic.image_range_orderOf` | open | Unbounded supremum convention, or about 40 steps. |
| `IsCyclic.card_pow_eq_one_le`, `Subgroup.isCyclic`, `IsCyclic.card_orderOf_eq_totient`, `Monoid.exponent_prod` | hard | Over 40 steps. |

## Fixed points, orbits and faithful actions (`Mathlib.GroupTheory.GroupAction.FixedPoints`, `GroupAction.Basic`, `Algebra.Group.Action.Faithful`)

Ported in `agent_ga2.py` (anchor `gaorbima`) and `agent_ga2b.py` (anchor
`galactghm`). The fixed point set is written as in `sylow2a`; this replaces
the older note that fixed point lemmas were blocked.

| Mathlib | Status | Note |
|---|---|---|
| `MulAction.mem_fixedPoints`, `mem_fixedBy` | exists in a mathbox | `isfxp`, `fxpgaval` |
| `orbit_eq_univ`, `exists_smul_eq`, `pretransitive_iff_*`, coset action lemmas | blocked | No transitive action predicate and no general coset action. |
| `MulAction.smul_fixedBy`, kernel of `toPermHom` as an intersection of stabilizers | open | Over 40 steps, or not attempted. |
| `stabilizer_smul_eq_stabilizer_map_conj`, class equation, Burnside | hard | Conjugate subgroups, sums over orbits. |

## Topology of real intervals (`Mathlib.Topology.Order.DenselyOrdered`, `Order.OrderClosed`, `Order.IntermediateValue`)

Ported in `agent_retop.py` (anchor `iccconn`) and `agent_retop2.py` (anchor
`lptioo1`). The five closure theorems sit in Glauco Siliprandi's mathbox,
because they need `lptioo1` and `lptioo2` from there.

| Mathlib | Status | Note |
|---|---|---|
| `isOpen_Ioo`, `isClosed_Icc`, `isClosed_Ici`, `interior_Icc`, `isPreconnected_Icc`, `isCompact_Icc`, `Real.ball_eq_Ioo` | exists | `iooretop`, `icccld`, `icopnfcld`, `iccntr`, `iccconn`, `icccmp`, `bl2ioo` |
| `isPreconnected_Ioi`, `Ioi_mem_nhds`, `Ici_mem_nhds` | covered | The ported interval forms with an infinite endpoint. |
| `interior_Ici`, `interior_Iic`, `mem_nhds_iff_exists_Ioo_subset`, `closure_interior_Icc` | open | About 40 steps, or not attempted. |
| `Real.closedBall_eq_Icc`, `frontier_*`, `dense_irrational` | blocked | No closed ball operator, no frontier, no dense set notion in the main part. |

## Moved points and disjoint permutations (`Mathlib.GroupTheory.Perm.Support.*`, `Logic.Equiv.Basic`)

Ported in `agent_psgn2.py` (anchor `pmtrcomvd`). Moved points are
`dom ( F \ _I )`.

| Mathlib | Status | Note |
|---|---|---|
| `Equiv.swap_apply_right`, `Perm.mem_supportFinset_iff`, `Perm.sign_trans`, `IsSwap.sign_eq`, `sign_symm` | exists | `pmtrprfv3`, `fnelnfp`, `psgnco`, `psgnpmtr`, `psgninv` |
| `supportFinset_sdiff_subset_supportFinset_swap_mul`, `alternatingGroup_eq_sign_ker` | exists in a mathbox | `pmtrcnel2`, `evpmval` |
| `Equiv.swap_eq_one_iff`, `sign_permCongr`, `sign_extendDomain` | blocked | No transposition of a point with itself; no permutations between different index sets. |
| `Equiv.apply_swap_eq_self`, `swap_apply_def` | open | Three-way case split, about 40 steps. |
| `Disjoint.zpow_disjoint_zpow`, `card_supportFinset_swap_mul` | hard | Induction, or needs mathbox lemmas redone. |

## Squares, absolute values and the discriminant (`Mathlib.Algebra.Order.Ring.Abs`, `Algebra.QuadraticDiscriminant`)

Ported in `agent_ineq.py` (anchor `sqabsle1d`) and `agent_ineq2.py` (anchor
`quad`).

| Mathlib | Status | Note |
|---|---|---|
| `le_of_sq_le_sq`, `sq_abs`, `pow_abs`, `mul_self_add_mul_self_eq_zero`, `abs_sub_abs_le_abs_sub`, `abs_pos`, `discrim_le_zero`, `quadratic_eq_zero_iff` | exists | `lenegsq`, `absresq`, `absexp`, `sumsqeq0`, `abs2dif`, `absgt0`, `discr`, `quad2` |
| `Real.geom_mean_le_arith_mean2_weighted`, `Real.young_inequality_of_nonneg`, `discrim_eq_zero_iff` | exists in a mathbox | `amgmw2d`, `young2d`, `quad1` |
| `discrim_lt_zero` | open | About 60 steps. |
| `pow_add_pow_le`, `add_pow_le`, `Real.add_rpow_le_rpow_add` | hard | Induction on the exponent or convexity. |

## Infinite series, second pass (`Mathlib.Analysis.SpecificLimits.Basic`, `SpecificLimits.Normed`, `Analysis.Normed.Group.InfiniteSum`)

Ported in `agent_isum4.py` (anchor `mertens`).

| Mathlib | Status | Note |
|---|---|---|
| `hasSum_geometric_of_lt_one`, `tsum_geometric_of_norm_lt_one`, `tsum_geometric_inv_two`, `tendsto_const_div_atTop_nhds_zero_nat`, `tendsto_pow_atTop_nhds_zero_of_norm_lt_one`, `Real.not_summable_natCast_inv` | exists | `geolim`, `geoisum`, `isumgeohalf`, `divcnv`, `expcnv`, `harmonic` |
| `tendsto_pow_div_factorial_atTop` | exists in a mathbox | `expfac` |
| `tendsto_sum_nat_add`, `tendsto_natCast_div_add_atTop`, `geom_series_succ` | open | About 50 steps or reindexing. |
| `Summable.norm` | blocked | False for conditional convergence. |
| ratio test variants, `geom_lt`, `geom_le` | hard | Long proofs or induction. |

## Areas nobody has looked at yet

Basic set theory (`Mathlib.Data.Set.Basic`
against set.mm's own very large set theory, probably low yield), natural number
and integer arithmetic (the same), and whatever the next round finds.
