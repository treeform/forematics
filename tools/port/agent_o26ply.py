"""Univariate polynomials, fifth pass: the variable minus a constant and a
positive power of the variable minus a constant, from Mathlib."""
from agent_ply4 import (HD, HP, HX, HN, HE, HK, HA, HO, HM, UB, MP, eqid,
                        ldg, pwsteps)
AUTHOR = "opus"
DDEFS = "Mathlib.Algebra.Polynomial.Degree.Defs"
OPS = "Mathlib.Algebra.Polynomial.Degree.Operations"
MONIC = "Mathlib.Algebra.Polynomial.Monic"
HS = ("s", "|- .- = ( -g ` P )")
HB = ("b", "|- B = ( Base ` P )")

PS = "( R e. Ring /\\ C e. K )"
XS = "( X .- ( A ` C ) )"
DX = "( D ` X )"
DA = "( D ` ( A ` C ) )"
deg1xsubcle = dict(
    label="deg1xsubcle", lean="Polynomial.degree__X__sub__C__le",
    module=DDEFS,
    text="The variable minus a constant has degree at most one, over any "
    "ring.  Compare ~ deg1vr1le .",
    hyps=[HD, HP, HX, HK, HA, HS],
    concl=f"|- ( {PS} -> ( D ` {XS} ) <_ 1 )",
    steps=[
        eqid("be", UB),
        ("r", "simpl", "", f"|- ( {PS} -> R e. Ring )"),
        ("c", "simpr", "", f"|- ( {PS} -> C e. K )"),
        ("xbi", "vr1cl", "x p be", f"|- ( R e. Ring -> X e. {UB} )"),
        ("xb", "syl", "r xbi"),
        ("ab", "ply1sclcl", "p a k be",
         f"|- ( {PS} -> ( A ` C ) e. {UB} )"),
        ("su", "deg1suble", "p d r be s xb ab",
         f"|- ( {PS} -> ( D ` {XS} ) <_ "
         f"if ( {DX} <_ {DA} , {DA} , {DX} ) )"),
        ("xri", "deg1xrcl", "d p be", f"|- ( X e. {UB} -> {DX} e. RR* )"),
        ("xr", "syl", "xb xri"),
        ("ari", "deg1xrcl", "d p be",
         f"|- ( ( A ` C ) e. {UB} -> {DA} e. RR* )"),
        ("ar", "syl", "ab ari"),
        ("o", "1xr", ""),
        ("oa", "a1i", "o", f"|- ( {PS} -> 1 e. RR* )"),
        ("x1i", "deg1vr1le", "d p x", f"|- ( R e. Ring -> {DX} <_ 1 )"),
        ("x1", "syl", "r x1i"),
        ("a0", "deg1sclle", "d p k a", f"|- ( {PS} -> {DA} <_ 0 )"),
        ("z", "0xr", ""),
        ("za", "a1i", "z", f"|- ( {PS} -> 0 e. RR* )"),
        ("l1", "0le1", ""),
        ("l1a", "a1i", "l1", f"|- ( {PS} -> 0 <_ 1 )"),
        ("a1", "xrletrd", "ar za oa a0 l1a"),
        ("bo", "jca", "x1 a1", f"|- ( {PS} -> ( {DX} <_ 1 /\\ {DA} <_ 1 ) )"),
        ("mxi", "xrmaxle", "",
         f"|- ( ( {DX} e. RR* /\\ {DA} e. RR* /\\ 1 e. RR* ) -> "
         f"( if ( {DX} <_ {DA} , {DA} , {DX} ) <_ 1 <-> "
         f"( {DX} <_ 1 /\\ {DA} <_ 1 ) ) )"),
        ("mx", "syl3anc", "xr ar oa mxi"),
        ("ml", "mpbird", "bo mx"),
        ("dx", "deg1xrcl", "d p be",
         f"|- ( {XS} e. {UB} -> ( D ` {XS} ) e. RR* )"),
        ("gi", "ply1ring", "p", "|- ( R e. Ring -> P e. Ring )"),
        ("g0", "syl", "r gi"),
        ("gg", "ringgrp", "", "|- ( P e. Ring -> P e. Grp )"),
        ("g", "syl", "g0 gg"),
        ("sci", "grpsubcl", "be s",
         f"|- ( ( P e. Grp /\\ X e. {UB} /\\ ( A ` C ) e. {UB} ) -> "
         f"{XS} e. {UB} )"),
        ("sc", "syl3anc", "g xb ab sci"),
        ("dxr", "syl", "sc dx"),
        ("mxr", "ifcld", "ar xr",
         f"|- ( {PS} -> if ( {DX} <_ {DA} , {DA} , {DX} ) e. RR* )"),
        ("qed", "xrletrd", "dxr mxr oa su ml"),
    ],
)

PA = "( R e. NzRing /\\ F e. NN /\\ C e. K )"
FX = "( F .^ X )"
GS = f"( {FX} .- ( A ` C ) )"
PL = "( +g ` P )"
IR = "( invg ` R )"
SP = "( Scalar ` P )"
NC = f"( {IR} ` C )"
mon1ppwsubc = dict(
    label="mon1ppwsubc", lean="Polynomial.monic__X__pow__sub__C",
    module=MONIC,
    text="A positive power of the variable minus a constant is monic, over "
    "a nonzero ring.  Compare ~ mon1ppwaddc .",
    hyps=[HP, HX, HN, HE, HK, HA, HS, HM],
    concl=f"|- ( {PA} -> {GS} e. M )",
    steps=pwsteps() + [
        ("pbi", "mon1pcl", "p be mp", f"|- ( {FX} e. {MP} -> {FX} e. {UB} )"),
        ("pb", "syl", "mo pbi"),
        ("abi", "ply1sclcl", "p a k be",
         f"|- ( ( R e. Ring /\\ C e. K ) -> ( A ` C ) e. {UB} )"),
        ("ab", "syl2anc", "rr c abi"),
        eqid("pe", PL),
        eqid("ie", "( invg ` P )"),
        ("gsi", "grpsubval", "be pe ie s",
         f"|- ( ( {FX} e. {UB} /\\ ( A ` C ) e. {UB} ) -> {GS} = "
         f"( {FX} {PL} ( ( invg ` P ) ` ( A ` C ) ) ) )"),
        ("gs", "syl2anc", "pb ab gsi"),
        ("sci", "ply1sca", "p", f"|- ( R e. Ring -> R = {SP} )"),
        ("sc", "syl", "rr sci"),
        ("kb", "fveq2d", "sc",
         f"|- ( {PA} -> ( Base ` R ) = ( Base ` {SP} ) )"),
        ("ck", "eleqtrdi", "c k"),
        ("c2", "eleqtrd", "ck kb"),
        ("lmi", "ply1lmod", "p", "|- ( R e. Ring -> P e. LMod )"),
        ("lm", "syl", "rr lmi"),
        ("rgi", "ply1ring", "p", "|- ( R e. Ring -> P e. Ring )"),
        ("rg", "syl", "rr rgi"),
        eqid("se", SP),
        eqid("bse", f"( Base ` {SP} )"),
        eqid("ise", f"( invg ` {SP} )"),
        ("aii", "asclinvg", "a se bse ise ie",
         f"|- ( ( P e. LMod /\\ P e. Ring /\\ C e. ( Base ` {SP} ) ) -> "
         f"( ( invg ` P ) ` ( A ` C ) ) = "
         f"( A ` ( ( invg ` {SP} ) ` C ) ) )"),
        ("ai", "syl3anc", "lm rg c2 aii"),
        ("iv", "fveq2d", "sc", f"|- ( {PA} -> {IR} = ( invg ` {SP} ) )"),
        ("iv2", "fveq1d", "iv",
         f"|- ( {PA} -> {NC} = ( ( invg ` {SP} ) ` C ) )"),
        ("iv3", "fveq2d", "iv2",
         f"|- ( {PA} -> ( A ` {NC} ) = "
         f"( A ` ( ( invg ` {SP} ) ` C ) ) )"),
        ("ng", "eqtr4d", "ai iv3",
         f"|- ( {PA} -> ( ( invg ` P ) ` ( A ` C ) ) = ( A ` {NC} ) )"),
        ("o2", "oveq2d", "ng",
         f"|- ( {PA} -> ( {FX} {PL} ( ( invg ` P ) ` ( A ` C ) ) ) = "
         f"( {FX} {PL} ( A ` {NC} ) ) )"),
        ("e1", "eqtrd", "gs o2"),
        ("rgri", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("rgr", "syl", "rr rgri"),
        eqid("ire", IR),
        ("nci", "grpinvcl", "k ire",
         f"|- ( ( R e. Grp /\\ C e. K ) -> {NC} e. K )"),
        ("ncl", "syl2anc", "rgr c nci"),
        ("m2i", "mon1ppwaddc", "p x n e k a pe m",
         f"|- ( ( R e. NzRing /\\ F e. NN /\\ {NC} e. K ) -> "
         f"( {FX} {PL} ( A ` {NC} ) ) e. M )"),
        ("m2", "syl3anc", "nz fn ncl m2i"),
        ("qed", "eqeltrd", "e1 m2"),
    ],
)

deg1pwsubc = dict(
    label="deg1pwsubc", lean="Polynomial.degree__X__pow__sub__C", module=OPS,
    text="A positive power of the variable minus a constant has degree equal "
    "to the exponent, over a nonzero ring.  Compare ~ deg1pwaddc .",
    hyps=[HD, HP, HX, HN, HE, HK, HA, HS],
    concl=f"|- ( {PA} -> ( D ` {GS} ) = F )",
    steps=pwsteps() + [
        ("pbi", "mon1pcl", "p be mp", f"|- ( {FX} e. {MP} -> {FX} e. {UB} )"),
        ("pb", "syl", "mo pbi"),
        ("su", "deg1subc", "p de rr be s k a pb c gt2",
         f"|- ( {PA} -> ( ( deg1 ` R ) ` {GS} ) = ( ( deg1 ` R ) ` {FX} ) )"),
        ("e1", "eqtrd", "su pw"),
        ("dd", "fveq1i", "d", f"|- ( D ` {GS} ) = ( ( deg1 ` R ) ` {GS} )"),
        ("qed", "eqtrid", "dd e1"),
    ],
)

deg1pwsubcldg = dict(
    label="deg1pwsubcldg", lean="Polynomial.leadingCoeff__X__pow__sub__C",
    module=OPS,
    text="The leading coefficient of a positive power of the variable minus "
    "a constant is one, over a nonzero ring.  Compare ~ mon1ppwsubc .",
    hyps=[HD, HP, HX, HN, HE, HK, HA, HS, HO],
    concl=f"|- ( {PA} -> {ldg(GS)} = .1. )",
    steps=[
        eqid("me", MP),
        ("mi", "mon1ppwsubc", "p x n e k a s me",
         f"|- ( {PA} -> {GS} e. {MP} )"),
        ("li", "mon1pldg", "d o me",
         f"|- ( {GS} e. {MP} -> {ldg(GS)} = .1. )"),
        ("qed", "syl", "mi li"),
    ],
)

ALL = [deg1xsubcle, mon1ppwsubc, deg1pwsubc, deg1pwsubcldg]
