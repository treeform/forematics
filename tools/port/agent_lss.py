"""Membership cancellation laws for subspaces of a left module."""
AUTHOR = "opus"
SDEFS = "Mathlib.Algebra.Module.Submodule.Defs"
SBASIC = "Mathlib.Algebra.Module.Submodule.Basic"
HYPS = {
    "v": "|- V = ( Base ` W )",
    "p": "|- .+ = ( +g ` W )",
    "m": "|- .- = ( -g ` W )",
    "n": "|- N = ( invg ` W )",
    "t": "|- .x. = ( .s ` W )",
    "f": "|- F = ( Scalar ` W )",
    "k": "|- K = ( Base ` F )",
    "o": "|- .0. = ( 0g ` F )",
    "e": "|- E = ( Unit ` F )",
    "s": "|- S = ( LSubSp ` W )",
    "w": "|- ( ph -> W e. LMod )",
    "dr": "|- ( ph -> F e. DivRing )",
    "u": "|- ( ph -> U e. S )",
    "x": "|- ( ph -> X e. V )",
    "a": "|- ( ph -> A e. K )",
    "au": "|- ( ph -> A e. E )",
    "an": "|- ( ph -> A =/= .0. )",
}
WU = "( W e. LMod /\\ U e. S )"
SG = "U e. ( SubGrp ` W )"
GSTEP = ("g", "lsssubg", "s", f"|- ( {WU} -> {SG} )")


def hyps(names):
    """Returns the hypotheses with the given short names."""
    return [(h, HYPS[h]) for h in names.split()]


C3 = f"( {WU[2:-2]} /\\ X e. V )"
lssvnegclb = dict(
    label="lssvnegclb", lean="Submodule.neg__mem__iff", module=SDEFS,
    text="A vector is in a subspace iff its negative is.  Biconditional "
    "form of ~ lssvnegcl .",
    hyps=hyps("v s n"),
    concl=f"|- ( {C3} -> ( ( N ` X ) e. U <-> X e. U ) )",
    steps=[
        GSTEP,
        ("g3", "3adant3", "g", f"|- ( {C3} -> {SG} )"),
        ("x", "simp3", "", f"|- ( {C3} -> X e. V )"),
        ("ib", "subginvclb", "v n",
         f"|- ( ( {SG} /\\ X e. V ) -> ( ( N ` X ) e. U <-> X e. U ) )"),
        ("qed", "syl2anc", "g3 x ib"),
    ],
)


def addcl(label, lean, text, xin):
    """Packs a cancellation law for a sum with one summand in the subspace."""
    pre = "( X e. U /\\ Y e. V )" if xin else "( X e. V /\\ Y e. U )"
    c = f"( {WU} /\\ {pre} )"
    free = "Y" if xin else "X"
    return dict(
        label=label, lean=lean, module=SDEFS, text=text,
        hyps=hyps("v p s"),
        concl=f"|- ( {c} -> ( ( X .+ Y ) e. U <-> {free} e. U ) )",
        steps=[
            GSTEP,
            ("g2", "adantr", "g", f"|- ( {c} -> {SG} )"),
            ("x", "simprl", "", f"|- ( {c} -> X e. {'U' if xin else 'V'} )"),
            ("y", "simprr", "", f"|- ( {c} -> Y e. {'V' if xin else 'U'} )"),
            ("ab", "subgaddclb1" if xin else "subgaddclb2", "v p",
             f"|- ( ( {SG} /\\ {'X' if xin else 'Y'} e. U /\\ "
             f"{free} e. V ) -> ( ( X .+ Y ) e. U <-> {free} e. U ) )"),
            ("qed", "syl3anc", "g2 x y ab" if xin else "g2 y x ab"),
        ],
    )


lssvaddclbr = addcl(
    "lssvaddclbr", "Submodule.add__mem__iff__right",
    "If the first summand is in a subspace, the sum is in the subspace "
    "iff the second summand is.  Compare ~ lssvacl .",
    True,
)

lssvaddclbl = addcl(
    "lssvaddclbl", "Submodule.add__mem__iff__left",
    "If the second summand is in a subspace, the sum is in the subspace "
    "iff the first summand is.  Compare ~ lssvacl .",
    False,
)

CL = f"( {WU} /\\ ( X e. V /\\ Y e. U ) )"
DL = f"( {CL} /\\ ( X .- Y ) e. U )"
EL = f"( {CL} /\\ X e. U )"
lssvsubclbl = dict(
    label="lssvsubclbl", lean="Submodule.sub__mem__iff__left", module=SDEFS,
    text="If the subtrahend is in a subspace, the difference is in the "
    "subspace iff the minuend is.  Compare ~ lssvsubcl .",
    hyps=hyps("v p m s"),
    concl=f"|- ( {CL} -> ( ( X .- Y ) e. U <-> X e. U ) )",
    steps=[
        ("wu", "simpll", "", f"|- ( {DL} -> {WU} )"),
        ("d", "simpr", "", f"|- ( {DL} -> ( X .- Y ) e. U )"),
        ("y", "simplrr", "", f"|- ( {DL} -> Y e. U )"),
        ("dy", "jca", "d y", f"|- ( {DL} -> ( ( X .- Y ) e. U /\\ Y e. U ) )"),
        ("aci", "lssvacl", "p s",
         f"|- ( ( {WU} /\\ ( ( X .- Y ) e. U /\\ Y e. U ) ) -> "
         "( ( X .- Y ) .+ Y ) e. U )"),
        ("ac", "syl2anc", "wu dy aci"),
        ("w", "simplll", "", f"|- ( {DL} -> W e. LMod )"),
        ("gi", "lmodgrp", "", "|- ( W e. LMod -> W e. Grp )"),
        ("g", "syl", "w gi"),
        ("x", "simplrl", "", f"|- ( {DL} -> X e. V )"),
        ("u", "simpllr", "", f"|- ( {DL} -> U e. S )"),
        ("yvi", "lssel", "v s", "|- ( ( U e. S /\\ Y e. U ) -> Y e. V )"),
        ("yv", "syl2anc", "u y yvi"),
        ("npi", "grpnpcan", "v p m",
         "|- ( ( W e. Grp /\\ X e. V /\\ Y e. V ) -> "
         "( ( X .- Y ) .+ Y ) = X )"),
        ("np", "syl3anc", "g x yv npi"),
        ("d1", "eqeltrrd", "np ac"),
        ("wu2", "simpll", "", f"|- ( {EL} -> {WU} )"),
        ("x2", "simpr", "", f"|- ( {EL} -> X e. U )"),
        ("y2", "simplrr", "", f"|- ( {EL} -> Y e. U )"),
        ("xy", "jca", "x2 y2", f"|- ( {EL} -> ( X e. U /\\ Y e. U ) )"),
        ("sci", "lssvsubcl", "m s",
         f"|- ( ( {WU} /\\ ( X e. U /\\ Y e. U ) ) -> ( X .- Y ) e. U )"),
        ("d2", "syl2anc", "wu2 xy sci"),
        ("qed", "impbida", "d1 d2"),
    ],
)

CR = f"( {WU} /\\ ( X e. U /\\ Y e. V ) )"
DR = f"( {CR} /\\ ( X .- Y ) e. U )"
ER = f"( {CR} /\\ Y e. U )"
lssvsubclbr = dict(
    label="lssvsubclbr", lean="Submodule.sub__mem__iff__right", module=SDEFS,
    text="If the minuend is in a subspace, the difference is in the "
    "subspace iff the subtrahend is.  Compare ~ lssvsubcl .",
    hyps=hyps("v m s"),
    concl=f"|- ( {CR} -> ( ( X .- Y ) e. U <-> Y e. U ) )",
    steps=[
        ("wu", "simpll", "", f"|- ( {DR} -> {WU} )"),
        ("x", "simplrl", "", f"|- ( {DR} -> X e. U )"),
        ("d", "simpr", "", f"|- ( {DR} -> ( X .- Y ) e. U )"),
        ("xd", "jca", "x d", f"|- ( {DR} -> ( X e. U /\\ ( X .- Y ) e. U ) )"),
        ("sci", "lssvsubcl", "m s",
         f"|- ( ( {WU} /\\ ( X e. U /\\ ( X .- Y ) e. U ) ) -> "
         "( X .- ( X .- Y ) ) e. U )"),
        ("sc", "syl2anc", "wu xd sci"),
        ("w", "simplll", "", f"|- ( {DR} -> W e. LMod )"),
        ("ai", "lmodabl", "", "|- ( W e. LMod -> W e. Abel )"),
        ("ab", "syl", "w ai"),
        ("u", "simpllr", "", f"|- ( {DR} -> U e. S )"),
        ("xvi", "lssel", "v s", "|- ( ( U e. S /\\ X e. U ) -> X e. V )"),
        ("xv", "syl2anc", "u x xvi"),
        ("y", "simplrr", "", f"|- ( {DR} -> Y e. V )"),
        ("nn", "ablnncan", "v m ab xv y"),
        ("d1", "eqeltrrd", "nn sc"),
        ("wu2", "simpll", "", f"|- ( {ER} -> {WU} )"),
        ("x2", "simplrl", "", f"|- ( {ER} -> X e. U )"),
        ("y2", "simpr", "", f"|- ( {ER} -> Y e. U )"),
        ("xy", "jca", "x2 y2", f"|- ( {ER} -> ( X e. U /\\ Y e. U ) )"),
        ("sci2", "lssvsubcl", "m s",
         f"|- ( ( {WU} /\\ ( X e. U /\\ Y e. U ) ) -> ( X .- Y ) e. U )"),
        ("d2", "syl2anc", "wu2 xy sci2"),
        ("qed", "impbida", "d1 d2"),
    ],
)

IA = "( ( invr ` F ) ` A )"
MR = "( .r ` F )"
ONE = "( 1r ` F )"
P2 = "( ph /\\ ( A .x. X ) e. U )"
P3 = "( ph /\\ X e. U )"
lssvsclbu = dict(
    label="lssvsclbu", lean="Submodule.smul__mem__iff__of__isUnit",
    module=SDEFS,
    text="Multiplying by a unit of the scalar ring does not change "
    "membership in a subspace.  Compare ~ lssvscl and ~ lssvs0or .",
    hyps=hyps("v t f k e s w u x au"),
    concl="|- ( ph -> ( ( A .x. X ) e. U <-> X e. U ) )",
    steps=[
        ("i", "eqid", "", "|- ( invr ` F ) = ( invr ` F )"),
        ("r", "eqid", "", f"|- {MR} = {MR}"),
        ("one", "eqid", "", f"|- {ONE} = {ONE}"),
        ("fri", "lmodring", "f"),
        ("fr", "syl", "w fri"),
        ("us", "unitss", "k e"),
        ("ak", "sselid", "us au"),
        ("iei", "unitinvcl", "e i",
         f"|- ( ( F e. Ring /\\ A e. E ) -> {IA} e. E )"),
        ("ie", "syl2anc", "fr au iei"),
        ("ik", "sselid", "us ie"),
        ("asi", "lmodvsass", "v f t k r",
         f"|- ( ( W e. LMod /\\ ( {IA} e. K /\\ A e. K /\\ X e. V ) ) -> "
         f"( ( {IA} {MR} A ) .x. X ) = ( {IA} .x. ( A .x. X ) ) )"),
        ("as", "syl13anc", "w ik ak x asi"),
        ("lii", "unitlinv", "e i r one",
         f"|- ( ( F e. Ring /\\ A e. E ) -> ( {IA} {MR} A ) = {ONE} )"),
        ("li", "syl2anc", "fr au lii"),
        ("o1", "oveq1d", "li",
         f"|- ( ph -> ( ( {IA} {MR} A ) .x. X ) = ( {ONE} .x. X ) )"),
        ("v1i", "lmodvs1", "v f t one",
         f"|- ( ( W e. LMod /\\ X e. V ) -> ( {ONE} .x. X ) = X )"),
        ("v1", "syl2anc", "w x v1i"),
        ("eq", "3eqtr3d", "o1 as v1"),
        ("eq2", "adantr", "eq",
         f"|- ( {P2} -> ( {IA} .x. ( A .x. X ) ) = X )"),
        ("w2", "adantr", "w", f"|- ( {P2} -> W e. LMod )"),
        ("u2", "adantr", "u", f"|- ( {P2} -> U e. S )"),
        ("ik2", "adantr", "ik", f"|- ( {P2} -> {IA} e. K )"),
        ("ax2", "simpr", "", f"|- ( {P2} -> ( A .x. X ) e. U )"),
        ("c1", "lssvscl", "f t k s",
         f"|- ( ( {WU} /\\ ( {IA} e. K /\\ ( A .x. X ) e. U ) ) -> "
         f"( {IA} .x. ( A .x. X ) ) e. U )"),
        ("c2", "syl22anc", "w2 u2 ik2 ax2 c1"),
        ("d1", "eqeltrrd", "eq2 c2"),
        ("w3", "adantr", "w", f"|- ( {P3} -> W e. LMod )"),
        ("u3", "adantr", "u", f"|- ( {P3} -> U e. S )"),
        ("ak3", "adantr", "ak", f"|- ( {P3} -> A e. K )"),
        ("x3", "simpr", "", f"|- ( {P3} -> X e. U )"),
        ("c3", "lssvscl", "f t k s",
         f"|- ( ( {WU} /\\ ( A e. K /\\ X e. U ) ) -> ( A .x. X ) e. U )"),
        ("d2", "syl22anc", "w3 u3 ak3 x3 c3"),
        ("qed", "impbida", "d1 d2"),
    ],
)

UF = "( Unit ` F )"
lssvsclbn0 = dict(
    label="lssvsclbn0", lean="Submodule.smul__mem__iff", module=SBASIC,
    text="Multiplying by a nonzero scalar from a division ring does not "
    "change membership in a subspace.  Compare ~ lssvs0or .",
    hyps=hyps("v t f k o s w dr u x a an"),
    concl="|- ( ph -> ( ( A .x. X ) e. U <-> X e. U ) )",
    steps=[
        ("ue", "eqid", "", f"|- {UF} = {UF}"),
        ("dui", "drngunit", "k ue o",
         f"|- ( F e. DivRing -> ( A e. {UF} <-> "
         "( A e. K /\\ A =/= .0. ) ) )"),
        ("du", "syl", "dr dui"),
        ("aa", "jca", "a an"),
        ("ua", "mpbird", "aa du"),
        ("qed", "lssvsclbu", "v t f k ue s w u x ua"),
    ],
)

ALL = [
    lssvnegclb, lssvaddclbr, lssvaddclbl, lssvsubclbl, lssvsubclbr,
    lssvsclbu, lssvsclbn0,
]
