"""The first incompleteness theorem with simpler hypotheses:  closure facts
for Sigma-1 definable sets of numbers (as restricted identity relations in
` Sigma1Rel ` ), the Sigma-1 definability of the diagonal set from the
Sigma-1 definability of the provable set and the primitive recursiveness of
the diagonal map and of the set of sentences of level 1, and the resulting
form of ~ gincfirst .  A variant assumes that the provable set is the domain
of a partial recursive function."""
import re

from agent_glk import Pf
from agent_gr0p import LEM, conj
from agent_gs1p import C, lem
from agent_gd0c import subeq, spec1, ex

AUTHOR = "opus"
LIBRARY = "the Foundation library for Lean"
MOD = "Foundation.FirstOrder.Incompleteness.First"

ALL = []
S = "Sigma1Rel"
Z = "( NN0 X. { 0 } )"
S1 = "( SForm ` 1 )"
SETV = ["a", "c", "f", "g", "h", "m", "n", "p", "x"]
PS = "{ p | T |-n p }"
H1 = f"( _I |` {PS} ) e. {S}"
W = "( CCfld |`s NN0 )"
SND = ("A. a ( ( ( 0 Sigma1n a /\\ ( FSh ` a ) = a ) /\\ T |-n a ) -> "
       f"{W} |=n a )")
HT = f"( R0n C_ T /\\ T C_ ( SForm ` 0 ) /\\ {SND} )"
GOAL = "E. g e. Sentn ( -. T |-n g /\\ -. T |-n ( FNeg ` g ) )"


def SUB(v):
    return f"( 0 ( FSubst ` {v} ) ( Numn ` {v} ) )"


def RB(v):
    return f"( ( FSh ` {v} ) = {v} /\\ T |-n ( FNeg ` {SUB(v)} ) )"


def RAB(v="n"):
    return f"{{ {v} e. {S1} | {RB(v)} }}"


def Q(v):
    return f"( {v} e. {S1} /\\ ( FSh ` {v} ) = {v} )"


def BH(fn, v):
    return f"( {fn} ` {v} ) = ( FNeg ` {SUB(v)} )"


def BC(fn, v):
    return f"( {fn} ` {v} ) = if ( {Q(v)} , 1 , 0 )"


def AH(fn):
    return f"A. n e. {S1} {BH(fn, 'n')}"


def AC(fn):
    return f"A. n e. NN0 {BC(fn, 'n')}"


EH = f"E. h e. PrimRec {AH('h')}"
EC = f"E. c e. PrimRec {AC('c')}"
EF = f"E. f e. PartRec {PS} = dom f"


def dvs(t):
    words = set(t["concl"].split())
    for _, h in t["hyps"]:
        words.update(h.split())
    used = set(words)
    for st in t["steps"]:
        used.update(st[3].split())
    bv = [v for v in SETV if v in used]
    cv = sorted(v for v in words if re.fullmatch(r"[A-Z]", v))
    out = []
    if len(bv) > 1:
        out.append("$d " + " ".join(bv) + " $.")
    for b in bv:
        for v in cv:
            out.append(f"$d {b} {v} $.")
    return out


def thm(label, text, concl, steps, hyps=(), lean=None):
    assert label.startswith("gincr"), label
    t = dict(label=label, lean=lean, module=MOD if lean else None,
             text=text, hyps=list(hyps), concl=concl, steps=steps)
    t["dvlines"] = dvs(t)
    ALL.append(t)
    LEM[label] = concl[3:]
    return t


def start(parts):
    P = Pf()
    H = conj(parts)
    c = C(P, H, parts=parts)
    for p in parts:
        c.splitall(p)
    return P, H, c


# 1. Closure facts for restricted identities in Sigma1Rel.

def dm():
    P = Pf()
    X = f"( ( `' R o. R ) i^i ( _I |` NN0 ) )"
    ph = f"R e. {S}"
    s = P.s
    a1 = s("inss2", [], f"|- {X} C_ ( _I |` NN0 )")
    a2 = s("resss", [], "|- ( _I |` NN0 ) C_ _I")
    a3 = s("sstri", [a1, a2], f"|- {X} C_ _I")
    a4 = s("iss", [], f"|- ( {X} C_ _I <-> {X} = ( _I |` dom {X} ) )")
    a5 = s("mpbi", [a3, a4], f"|- {X} = ( _I |` dom {X} )")
    a6 = s("inss1", [], f"|- {X} C_ ( `' R o. R )")
    a7 = s("dmss", [], f"|- ( {X} C_ ( `' R o. R ) -> dom {X} C_ "
           "dom ( `' R o. R ) )")
    a7 = s("ax-mp", [a6, a7], f"|- dom {X} C_ dom ( `' R o. R )")
    a8 = s("dmcoss", [], "|- dom ( `' R o. R ) C_ dom R")
    a9 = s("sstri", [a7, a8], f"|- dom {X} C_ dom R")
    a10 = s("ssres2", [], f"|- ( dom {X} C_ dom R -> ( _I |` dom {X} ) "
            "C_ ( _I |` dom R ) )")
    a10 = s("ax-mp", [a9, a10], f"|- ( _I |` dom {X} ) C_ ( _I |` dom R )")
    a11 = s("eqsstri", [a5, a10], f"|- {X} C_ ( _I |` dom R )")
    b1 = s("sigma1relss", [], f"|- ( {ph} -> R C_ ( NN0 X. NN0 ) )")
    b2 = s("dmss", [], "|- ( R C_ ( NN0 X. NN0 ) -> dom R C_ "
           "dom ( NN0 X. NN0 ) )")
    b3 = s("syl", [b1, b2], f"|- ( {ph} -> dom R C_ dom ( NN0 X. NN0 ) )")
    b4 = s("dmxpss", [], "|- dom ( NN0 X. NN0 ) C_ NN0")
    b5 = s("sstrdi", [b3, b4], f"|- ( {ph} -> dom R C_ NN0 )")
    b6 = s("ssres2", [], "|- ( dom R C_ NN0 -> ( _I |` dom R ) C_ "
           "( _I |` NN0 ) )")
    b7 = s("syl", [b5, b6], f"|- ( {ph} -> ( _I |` dom R ) C_ "
           "( _I |` NN0 ) )")
    b8 = s("idresdmsscocnv1", [], "|- ( _I |` dom R ) C_ ( `' R o. R )")
    b9 = s("a1i", [b8], f"|- ( {ph} -> ( _I |` dom R ) C_ ( `' R o. R ) )")
    b10 = s("ssind", [b9, b7], f"|- ( {ph} -> ( _I |` dom R ) C_ {X} )")
    b11 = s("a1i", [a11], f"|- ( {ph} -> {X} C_ ( _I |` dom R ) )")
    b12 = s("eqssd", [b11, b10], f"|- ( {ph} -> {X} = ( _I |` dom R ) )")
    c1 = s("sigma1rcnv", [], f"|- ( {ph} -> `' R e. {S} )")
    c2 = s("id", [], f"|- ( {ph} -> {ph} )")
    c3 = s("sigma1rco", [], f"|- ( ( {ph} /\\ `' R e. {S} ) -> "
           f"( `' R o. R ) e. {S} )")
    c4 = s("syl2anc", [c2, c1, c3], f"|- ( {ph} -> ( `' R o. R ) e. {S} )")
    c5 = s("sigma1rid", [], f"|- ( _I |` NN0 ) e. {S}")
    c6 = s("a1i", [c5], f"|- ( {ph} -> ( _I |` NN0 ) e. {S} )")
    c7 = s("sigma1rin", [], f"|- ( ( ( `' R o. R ) e. {S} /\\ "
           f"( _I |` NN0 ) e. {S} ) -> {X} e. {S} )")
    c8 = s("syl2anc", [c4, c6, c7], f"|- ( {ph} -> {X} e. {S} )")
    s("eqeltrrd", [b12, c8], f"|- ( {ph} -> ( _I |` dom R ) e. {S} )")
    return thm(
        "gincrdm",
        "The domain of a Sigma-1 definable relation is a Sigma-1 definable "
        "set:  its restricted identity is the intersection of "
        "` ( ``' R o. R ) ` with the identity on ` NN0 ` , by ~ sigma1rco , "
        "~ sigma1rcnv , ~ sigma1rin and ~ sigma1rid .",
        f"|- ( {ph} -> ( _I |` dom R ) e. {S} )", P.steps)


def pre():
    P = Pf()
    s = P.s
    A1 = f"( _I |` A ) e. {S}"
    A2 = f"F e. {S}"
    A3 = "F : NN0 --> NN0"
    ph = f"( {A1} /\\ {A2} /\\ {A3} )"
    RX = "{ x e. NN0 | ( F ` x ) e. A }"
    CO = "( ( _I |` A ) o. F )"
    a1 = s("simp1", [], f"|- ( {ph} -> {A1} )")
    a2 = s("simp2", [], f"|- ( {ph} -> {A2} )")
    a3 = s("simp3", [], f"|- ( {ph} -> {A3} )")
    a4 = s("sigma1rco", [], f"|- ( ( {A2} /\\ {A1} ) -> {CO} e. {S} )")
    a5 = s("syl2anc", [a2, a1, a4], f"|- ( {ph} -> {CO} e. {S} )")
    a6 = s("gincrdm", [], f"|- ( {CO} e. {S} -> ( _I |` dom {CO} ) e. {S} )")
    a7 = s("syl", [a5, a6], f"|- ( {ph} -> ( _I |` dom {CO} ) e. {S} )")
    b1 = s("dmco", [], f"|- dom {CO} = ( `' F \" dom ( _I |` A ) )")
    b2 = s("dmresi", [], "|- dom ( _I |` A ) = A")
    b3 = s("imaeq2i", [b2], "|- ( `' F \" dom ( _I |` A ) ) = "
           "( `' F \" A )")
    b4 = s("eqtri", [b1, b3], f"|- dom {CO} = ( `' F \" A )")
    b5 = s("ffn", [], f"|- ( {A3} -> F Fn NN0 )")
    b6 = s("syl", [a3, b5], f"|- ( {ph} -> F Fn NN0 )")
    b7 = s("fncnvima2", [], f"|- ( F Fn NN0 -> ( `' F \" A ) = {RX} )")
    b8 = s("syl", [b6, b7], f"|- ( {ph} -> ( `' F \" A ) = {RX} )")
    b9 = s("eqtrid", [b4, b8], f"|- ( {ph} -> dom {CO} = {RX} )")
    b10 = s("reseq2d", [b9], f"|- ( {ph} -> ( _I |` dom {CO} ) = "
            f"( _I |` {RX} ) )")
    s("eqeltrrd", [b10, a7], f"|- ( {ph} -> ( _I |` {RX} ) e. {S} )")
    return thm(
        "gincrpre",
        "The preimage of a Sigma-1 definable set ` A ` under a Sigma-1 "
        "definable function ` F : NN0 --> NN0 ` is Sigma-1 definable:  it "
        "is the domain of ` ( ( _I |`` A ) o. F ) ` , by ~ gincrdm .",
        f"|- ( {ph} -> ( _I |` {RX} ) e. {S} )", P.steps)


def inter():
    P = Pf()
    s = P.s
    A1 = f"( _I |` A ) e. {S}"
    A2 = f"( _I |` B ) e. {S}"
    I = "( ( _I |` A ) i^i ( _I |` B ) )"
    a1 = s("sigma1rin", [], f"|- ( ( {A1} /\\ {A2} ) -> {I} e. {S} )")
    a2 = s("resindi", [], f"|- ( _I |` ( A i^i B ) ) = {I}")
    a3 = s("eleq1i", [a2], f"|- ( ( _I |` ( A i^i B ) ) e. {S} <-> "
           f"{I} e. {S} )")
    s("sylibr", [a1, a3], f"|- ( ( {A1} /\\ {A2} ) -> "
      f"( _I |` ( A i^i B ) ) e. {S} )")
    return thm(
        "gincrin",
        "The intersection of two Sigma-1 definable sets is Sigma-1 "
        "definable, by ~ sigma1rin and ~ resindi .",
        f"|- ( ( {A1} /\\ {A2} ) -> ( _I |` ( A i^i B ) ) e. {S} )",
        P.steps)


def sn1():
    P = Pf()
    s = P.s
    U = "( n e. NN0 |-> ( n + 1 ) )"
    UZ = f"( {U} o. {Z} )"
    X1 = "( NN0 X. { 1 } )"
    a1 = s("sigma1r0", [], f"|- {Z} e. {S}")
    a2 = s("sigma1rsuc", [], f"|- {U} e. {S}")
    a3 = s("sigma1rco", [], f"|- ( ( {Z} e. {S} /\\ {U} e. {S} ) -> "
           f"{UZ} e. {S} )")
    a4 = s("mp2an", [a1, a2, a3], f"|- {UZ} e. {S}")
    b1 = s("ovex", [], "|- ( n + 1 ) e. _V")
    b2 = s("eqid", [], f"|- {U} = {U}")
    b3 = s("fnmpti", [b1, b2], f"|- {U} Fn NN0")
    b4 = s("0nn0", [], "|- 0 e. NN0")
    b5 = s("fcoconst", [], f"|- ( ( {U} Fn NN0 /\\ 0 e. NN0 ) -> {UZ} = "
           f"( NN0 X. {{ ( {U} ` 0 ) }} ) )")
    b6 = s("mp2an", [b3, b4, b5], f"|- {UZ} = ( NN0 X. {{ ( {U} ` 0 ) }} )")
    b7 = s("oveq1", [], "|- ( n = 0 -> ( n + 1 ) = ( 0 + 1 ) )")
    b8 = s("ovex", [], "|- ( 0 + 1 ) e. _V")
    b9 = s("fvmpt", [b7, b2, b8], f"|- ( 0 e. NN0 -> ( {U} ` 0 ) = "
           "( 0 + 1 ) )")
    b10 = s("ax-mp", [b4, b9], f"|- ( {U} ` 0 ) = ( 0 + 1 )")
    b11 = s("0p1e1", [], "|- ( 0 + 1 ) = 1")
    b12 = s("eqtri", [b10, b11], f"|- ( {U} ` 0 ) = 1")
    b13 = s("sneqi", [b12], f"|- {{ ( {U} ` 0 ) }} = {{ 1 }}")
    b14 = s("xpeq2i", [b13], f"|- ( NN0 X. {{ ( {U} ` 0 ) }} ) = {X1}")
    b15 = s("eqtri", [b6, b14], f"|- {UZ} = {X1}")
    c1 = s("sigma1rcnv", [], f"|- ( {UZ} e. {S} -> `' {UZ} e. {S} )")
    c2 = s("ax-mp", [a4, c1], f"|- `' {UZ} e. {S}")
    c3 = s("gincrdm", [], f"|- ( `' {UZ} e. {S} -> ( _I |` dom `' {UZ} ) "
           f"e. {S} )")
    c4 = s("ax-mp", [c2, c3], f"|- ( _I |` dom `' {UZ} ) e. {S}")
    d1 = s("cnveqi", [b15], f"|- `' {UZ} = `' {X1}")
    d2 = s("cnvxp", [], f"|- `' {X1} = ( {{ 1 }} X. NN0 )")
    d3 = s("eqtri", [d1, d2], f"|- `' {UZ} = ( {{ 1 }} X. NN0 )")
    d4 = s("dmeqi", [d3], f"|- dom `' {UZ} = dom ( {{ 1 }} X. NN0 )")
    d5 = s("ne0i", [], "|- ( 0 e. NN0 -> NN0 =/= (/) )")
    d6 = s("ax-mp", [b4, d5], "|- NN0 =/= (/)")
    d7 = s("dmxp", [], "|- ( NN0 =/= (/) -> dom ( { 1 } X. NN0 ) = { 1 } )")
    d8 = s("ax-mp", [d6, d7], "|- dom ( { 1 } X. NN0 ) = { 1 }")
    d9 = s("eqtri", [d4, d8], f"|- dom `' {UZ} = {{ 1 }}")
    d10 = s("reseq2i", [d9], f"|- ( _I |` dom `' {UZ} ) = ( _I |` {{ 1 }} )")
    d11 = s("eleq1i", [d10], f"|- ( ( _I |` dom `' {UZ} ) e. {S} <-> "
            f"( _I |` {{ 1 }} ) e. {S} )")
    s("mpbi", [c4, d11], f"|- ( _I |` {{ 1 }} ) e. {S}")
    return thm(
        "gincrsn1",
        "The set ` { 1 } ` is Sigma-1 definable:  it is the domain of the "
        "converse of the constant function ` ( NN0 X. { 1 } ) ` , the "
        "composition of ~ sigma1r0 and ~ sigma1rsuc .",
        f"|- ( _I |` {{ 1 }} ) e. {S}", P.steps)


# 2. The diagonal set is Sigma-1 definable.

def specc(c, fn, v):
    """Instantiates ` A. n e. NN0 ( fn ` n ) = if ( ... ) ` at ` v ` ."""
    P = c.P
    s = P.s
    e = f"n = {v}"
    s1 = s("fveq2", [], f"|- ( {e} -> ( {fn} ` n ) = ( {fn} ` {v} ) )")
    s2 = s("eleq1", [], f"|- ( {e} -> ( n e. {S1} <-> {v} e. {S1} ) )")
    s3 = s("fveq2", [], f"|- ( {e} -> ( FSh ` n ) = ( FSh ` {v} ) )")
    s4 = s("id", [], f"|- ( {e} -> {e} )")
    s5 = s("eqeq12d", [s3, s4], f"|- ( {e} -> ( ( FSh ` n ) = n <-> "
           f"( FSh ` {v} ) = {v} ) )")
    s6 = s("anbi12d", [s2, s5], f"|- ( {e} -> ( {Q('n')} <-> {Q(v)} ) )")
    s7 = s("ifbid", [s6], f"|- ( {e} -> if ( {Q('n')} , 1 , 0 ) = "
           f"if ( {Q(v)} , 1 , 0 ) )")
    s8 = s("eqeq12d", [s1, s7], f"|- ( {e} -> ( {BC(fn, 'n')} <-> "
           f"{BC(fn, v)} ) )")
    st = s("rspcv", [s8], f"|- ( {v} e. NN0 -> ( {AC(fn)} -> "
           f"{BC(fn, v)} ) )")
    c.need(f"{v} e. NN0")
    c.add("sylc", [f"{v} e. NN0", AC(fn), st], BC(fn, v))
    return BC(fn, v)


def dl():
    XH = f"( H e. PrimRec /\\ {AH('H')} )"
    XC = f"( C e. PrimRec /\\ {AC('C')} )"
    P, H, c = start([H1, XH, XC])
    s = P.s
    pr = s("sigma1pprimrec", [], f"|- PrimRec C_ {S}")
    for fn in ("H", "C"):
        c.th("primrecf", F=fn)
        st = s("sseli", [pr], f"|- ( {fn} e. PrimRec -> {fn} e. {S} )")
        c.add("syl", [f"{fn} e. PrimRec", st], f"{fn} e. {S}")
    RH = f"{{ n e. NN0 | ( H ` n ) e. {PS} }}"
    RC = "{ n e. NN0 | ( C ` n ) e. { 1 } }"
    c.th("gincrpre", A=PS, F="H", x="n")
    c.cl("gincrsn1", f"( _I |` {{ 1 }} ) e. {S}")
    c.th("gincrpre", A="{ 1 }", F="C", x="n")
    c.th("gincrin", A=RC, B=RH)
    BN = f"( ( C ` n ) e. {{ 1 }} /\\ ( H ` n ) e. {PS} )"
    R2 = f"{{ n e. NN0 | {BN} }}"
    c.cl("inrab", f"( {RC} i^i {RH} ) = {R2}")
    # Elementwise comparison of the diagonal set with R2.
    RBx, h1 = subeq(P, RB("n"), "n", "x")
    L = f"( x e. {S1} /\\ {RBx} )"
    e1 = s("elrab", [h1], f"|- ( x e. {RAB()} <-> {L} )")
    BX, h2 = subeq(P, BN, "n", "x")
    R = f"( x e. NN0 /\\ {BX} )"
    e2 = s("elrab", [h2], f"|- ( x e. {R2} <-> {R} )")
    HX = "( H ` x )"
    b1 = s("breq2", [], f"|- ( p = {HX} -> ( T |-n p <-> T |-n {HX} ) )")
    b2 = s("elabg", [b1], f"|- ( {HX} e. _V -> ( {HX} e. {PS} <-> "
           f"T |-n {HX} ) )")
    b3 = s("fvex", [], f"|- {HX} e. _V")
    EL = s("ax-mp", [b3, b2], f"|- ( {HX} e. {PS} <-> T |-n {HX} )")
    one = s("1ex", [], "|- 1 e. _V")
    sn = s("snid", [one], "|- 1 e. { 1 }")
    NG = f"T |-n ( FNeg ` {SUB('x')} )"
    IF = f"if ( {Q('x')} , 1 , 0 )"
    # From the diagonal set to R2.
    ca = c.sub(L)
    ca.splitall(L)
    ca.need(Q("x"))
    ca.th("iftrue", ph=Q("x"), A="1", B="0")
    cx = specc(ca, "C", "x")
    ca.add("eqtrd", [cx, f"{IF} = 1"], "( C ` x ) = 1")
    ca.add("a1i", [sn], "1 e. { 1 }")
    ca.add("eqeltrd", ["( C ` x ) = 1", "1 e. { 1 }"], "( C ` x ) e. { 1 }")
    hx = spec1(ca, AH("H"), "x")
    ca.add("breqtrrd", [NG, hx], f"T |-n {HX}")
    ca.add("sylibr", [f"T |-n {HX}", EL], f"{HX} e. {PS}")
    ca.need(R)
    i1 = ex(c, ca, R)
    # From R2 to the diagonal set.
    cb = c.sub(R)
    cb.splitall(R)
    cb.th("elsni", A="( C ` x )", B="1")
    cx = specc(cb, "C", "x")
    cb.add("eqtr3d", [cx, "( C ` x ) = 1"], f"{IF} = 1")
    cb.add("sylib", [f"{IF} = 1", s("if10eq1", [], f"|- ( {IF} = 1 <-> "
                                     f"{Q('x')} ) ")], Q("x"))
    cb.splitall(Q("x"))
    cb.add("sylib", [f"{HX} e. {PS}", EL], f"T |-n {HX}")
    hx = spec1(cb, AH("H"), "x")
    cb.add("breqtrd", [f"T |-n {HX}", hx], NG)
    cb.need(L)
    i2 = ex(c, cb, L)
    c.add("impbid", [i1, i2], f"( {L} <-> {R} )")
    el = f"( x e. {RAB()} <-> x e. {R2} )"
    c.add("3bitr4g", [f"( {L} <-> {R} )", e1, e2], el)
    c.add("eqrdv", [el], f"{RAB()} = {R2}")
    I = f"( {RC} i^i {RH} )"
    c.add("eqtr4d", [f"{RAB()} = {R2}", f"{I} = {R2}"], f"{RAB()} = {I}")
    c.add("reseq2d", [f"{RAB()} = {I}"],
          f"( _I |` {RAB()} ) = ( _I |` {I} )")
    goal = f"( _I |` {RAB()} ) e. {S}"
    c.add("eqeltrd", [f"( _I |` {RAB()} ) = ( _I |` {I} )",
                      f"( _I |` {I} ) e. {S}"], goal)
    return thm(
        "gincrdl",
        "The diagonal set of ~ gincfirst is Sigma-1 definable if the "
        "provable set of ` T ` is, the diagonal map is given by a primitive "
        "recursive function ` H ` on formulas of level 1, and the "
        "characteristic function ` C ` of the formulas of level 1 without "
        "free variables is primitive recursive:  the diagonal set is the "
        "intersection of the preimages of ` { 1 } ` under ` C ` and of the "
        "provable set under ` H ` , by ~ gincrpre , ~ gincrsn1 and "
        "~ gincrin .",
        f"|- ( {H} -> {goal} )", P.steps)


def dx():
    P = Pf()
    s = P.s
    G = f"( _I |` {RAB()} ) e. {S}"
    XH = f"( h e. PrimRec /\\ {AH('h')} )"
    XC = f"( c e. PrimRec /\\ {AC('c')} )"
    t0 = s("gincrdl", [], f"|- ( ( {H1} /\\ {XH} /\\ {XC} ) -> {G} )")
    t1 = s("3exp", [t0], f"|- ( {H1} -> ( {XH} -> ( {XC} -> {G} ) ) )")
    a = f"( {H1} /\\ {XH} )"
    t2 = s("imp", [t1], f"|- ( {a} -> ( {XC} -> {G} ) )")
    t3 = s("expd", [t2], f"|- ( {a} -> ( c e. PrimRec -> ( {AC('c')} -> "
           f"{G} ) ) )")
    t4 = s("rexlimdv", [t3], f"|- ( {a} -> ( {EC} -> {G} ) )")
    t5 = s("ex", [t4], f"|- ( {H1} -> ( {XH} -> ( {EC} -> {G} ) ) )")
    t6 = s("com23", [t5], f"|- ( {H1} -> ( {EC} -> ( {XH} -> {G} ) ) )")
    b = f"( {H1} /\\ {EC} )"
    t7 = s("imp", [t6], f"|- ( {b} -> ( {XH} -> {G} ) )")
    t8 = s("expd", [t7], f"|- ( {b} -> ( h e. PrimRec -> ( {AH('h')} -> "
           f"{G} ) ) )")
    t9 = s("rexlimdv", [t8], f"|- ( {b} -> ( {EH} -> {G} ) )")
    t10 = s("ex", [t9], f"|- ( {H1} -> ( {EC} -> ( {EH} -> {G} ) ) )")
    t11 = s("com23", [t10], f"|- ( {H1} -> ( {EH} -> ( {EC} -> {G} ) ) )")
    s("3imp", [t11], f"|- ( ( {H1} /\\ {EH} /\\ {EC} ) -> {G} )")
    return thm(
        "gincrdx",
        "The diagonal set of ~ gincfirst is Sigma-1 definable if the "
        "provable set of ` T ` is Sigma-1 definable, the diagonal map is "
        "primitive recursive on formulas of level 1, and the set of "
        "formulas of level 1 without free variables is primitive recursive, "
        "by ~ gincrdl .",
        f"|- ( ( {H1} /\\ {EH} /\\ {EC} ) -> {G} )", P.steps)


# 3. The first incompleteness theorem with the simpler hypotheses.

HH = f"( {H1} /\\ {EH} /\\ {EC} )"


def first():
    P = Pf()
    s = P.s
    a1 = s("gincrdx", [], f"|- ( {HH} -> ( _I |` {RAB()} ) e. {S} )")
    _, h = subeq(P, RB("m"), "m", "n")
    a2 = s("cbvrabv", [h], f"|- {RAB('m')} = {RAB()}")
    a3 = s("reseq2i", [a2], f"|- ( _I |` {RAB('m')} ) = ( _I |` {RAB()} )")
    a4 = s("eleq1i", [a3], f"|- ( ( _I |` {RAB('m')} ) e. {S} <-> "
           f"( _I |` {RAB()} ) e. {S} )")
    a5 = s("sylibr", [a1, a4], f"|- ( {HH} -> ( _I |` {RAB('m')} ) e. {S} )")
    a6 = s("gincfirst", [a2], f"|- ( ( {HT} /\\ ( _I |` {RAB('m')} ) e. "
           f"{S} ) -> {GOAL} )")
    s("sylan2", [a5, a6], f"|- ( ( {HT} /\\ {HH} ) -> {GOAL} )")
    return thm(
        "gincrfirst",
        "Goedel's first incompleteness theorem:  a theory ` T ` with "
        "` R0n C_ T C_ ( SForm `` 0 ) ` that is sound for Sigma-1 "
        "sentences, whose set of provable formulas is Sigma-1 definable, "
        "has a sentence that it neither proves nor refutes, provided the "
        "diagonal map is primitive recursive on formulas of level 1 and "
        "the set of formulas of level 1 without free variables is "
        "primitive recursive.  This is ~ gincfirst with the definability of "
        "the diagonal set derived by ~ gincrdx .  In the Lean theorem, "
        "` T ` is Delta-1 definable and the computability of the syntactic "
        "operations is proved; here they are hypotheses.",
        f"|- ( ( {HT} /\\ {HH} ) -> {GOAL} )", P.steps, lean="incomplete")


# 4. Computable enumerability in place of Sigma-1 definability.

def pr():
    P = Pf()
    s = P.s
    a1 = s("sigma1ppartrec", [], f"|- PartRec C_ {S}")
    a2 = s("sseli", [a1], f"|- ( F e. PartRec -> F e. {S} )")
    a3 = s("gincrdm", [], f"|- ( F e. {S} -> ( _I |` dom F ) e. {S} )")
    s("syl", [a2, a3], f"|- ( F e. PartRec -> ( _I |` dom F ) e. {S} )")
    return thm(
        "gincrpr",
        "The domain of a partial recursive function is Sigma-1 definable, "
        "by ~ sigma1ppartrec and ~ gincrdm .",
        f"|- ( F e. PartRec -> ( _I |` dom F ) e. {S} )", P.steps)


def ce():
    P = Pf()
    s = P.s
    E = f"{PS} = dom f"
    a1 = s("gincrpr", [], f"|- ( f e. PartRec -> ( _I |` dom f ) e. {S} )")
    a2 = s("reseq2", [], f"|- ( {E} -> ( _I |` {PS} ) = ( _I |` dom f ) )")
    a3 = s("eleq1d", [a2], f"|- ( {E} -> ( {H1} <-> ( _I |` dom f ) e. "
           f"{S} ) )")
    a4 = s("syl5ibrcom", [a1, a3], f"|- ( f e. PartRec -> ( {E} -> {H1} ) )")
    s("rexlimiv", [a4], f"|- ( {EF} -> {H1} )")
    return thm(
        "gincrce",
        "If the set of formulas provable in ` T ` is the domain of a "
        "partial recursive function, it is Sigma-1 definable, by "
        "~ gincrpr .",
        f"|- ( {EF} -> {H1} )", P.steps)


def firstpr():
    P = Pf()
    s = P.s
    HF = f"( {EF} /\\ {EH} /\\ {EC} )"
    a1 = s("gincrce", [], f"|- ( {EF} -> {H1} )")
    a2 = s("3anim1i", [a1], f"|- ( {HF} -> {HH} )")
    a3 = s("gincrfirst", [], f"|- ( ( {HT} /\\ {HH} ) -> {GOAL} )")
    s("sylan2", [a2, a3], f"|- ( ( {HT} /\\ {HF} ) -> {GOAL} )")
    return thm(
        "gincrfirstpr",
        "Goedel's first incompleteness theorem for theories with a "
        "computably enumerable set of theorems:  ~ gincrfirst with the "
        "Sigma-1 definability of the provable set replaced by its being "
        "the domain of a partial recursive function, by ~ gincrce .  "
        "Compare incomplete__of__RE in the Foundation library for Lean "
        "(Foundation.FirstOrder.Incompleteness.First), where the axioms "
        "are computably enumerable and the syntactic operations are proved "
        "computable instead of being hypotheses.",
        f"|- ( ( {HT} /\\ {HF} ) -> {GOAL} )", P.steps)


for fn in (dm, pre, inter, sn1, dl, dx, first, pr, ce, firstpr):
    fn()
