"""Legendre symbol: the value one from a nontrivial solution of
x^2 - a y^2 = 0 modulo an odd prime, in integer form (Mathlib legendreSym)."""
AUTHOR = "opus"
MLB = "Mathlib.NumberTheory.LegendreSymbol.Basic"

X2 = "( X ^ 2 )"
AY = "( A x. ( Y ^ 2 ) )"
L = "( A /L P )"
XP = "( X /L P )"
YP = "( Y /L P )"
H5 = (f"( ( A e. ZZ /\\ P e. ( Prime \\ {{ 2 }} ) /\\ -. P || A ) /\\ "
      f"( X e. ZZ /\\ Y e. ZZ /\\ P || ( {X2} - {AY} ) ) )")
CY = f"( {H5} /\\ -. P || Y )"
CX = f"( {H5} /\\ -. P || X )"


def basics(c):
    """Steps extracting the hypotheses of ` H5 ` under the context ` c ` ."""
    return [
        ("a", "simpll1", "", f"|- ( {c} -> A e. ZZ )"),
        ("p", "simpll2", "", f"|- ( {c} -> P e. ( Prime \\ {{ 2 }} ) )"),
        ("na", "simpll3", "", f"|- ( {c} -> -. P || A )"),
        ("x", "simplr1", "", f"|- ( {c} -> X e. ZZ )"),
        ("y", "simplr2", "", f"|- ( {c} -> Y e. ZZ )"),
        ("d", "simplr3", "", f"|- ( {c} -> P || ( {X2} - {AY} ) )"),
        ("pp", "eldifi", "", "|- ( P e. ( Prime \\ { 2 } ) -> P e. Prime )"),
        ("pp1", "syl", "p pp"),
        ("pz", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pz1", "syl", "pp1 pz"),
        ("x2i", "zsqcl", "", f"|- ( X e. ZZ -> {X2} e. ZZ )"),
        ("x2", "syl", "x x2i"),
        ("y2i", "zsqcl", "", "|- ( Y e. ZZ -> ( Y ^ 2 ) e. ZZ )"),
        ("y2", "syl", "y y2i"),
        ("ay", "zmulcld", "a y2"),
    ]


lgsdvdsq1 = dict(
    label="lgsdvdsq1", lean="legendreSym.eq__one__of__sq__sub__mul__sq__eq__zero",
    module=MLB,
    text="If an odd prime ` P ` divides ` ( ( X ^ 2 ) - ( A x. ( Y ^ 2 ) ) ) ` "
    "but neither ` A ` nor ` Y ` , then the Legendre symbol of ` A ` over "
    "` P ` is ` 1 ` .  This is the integer form of the Mathlib statement in "
    "` ZZ / P ZZ ` .  Compare ~ lgsm1dvds .",
    hyps=[],
    concl=f"|- ( {CY} -> {L} = 1 )",
    steps=basics(CY) + [
        ("ny", "simpr", "", f"|- ( {CY} -> -. P || Y )"),
        ("pn", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn1", "syl", "pp1 pn"),
        ("pn0", "nnnn0d", "pn1"),
        ("od", "oddn2prm", "", "|- ( P e. ( Prime \\ { 2 } ) -> -. 2 || P )"),
        ("od1", "syl", "p od"),
        ("pj", "jca", "pn1 od1"),
        ("m", "moddvds", "", f"|- ( ( P e. NN /\\ {X2} e. ZZ /\\ "
         f"{AY} e. ZZ ) -> ( ( {X2} mod P ) = ( {AY} mod P ) <-> "
         f"P || ( {X2} - {AY} ) ) )"),
        ("m1", "syl3anc", "pn1 x2 ay m"),
        ("m2", "mpbird", "d m1"),
        ("q", "lgsmodeq", "", f"|- ( ( {X2} e. ZZ /\\ {AY} e. ZZ /\\ "
         f"( P e. NN /\\ -. 2 || P ) ) -> ( ( {X2} mod P ) = "
         f"( {AY} mod P ) -> ( {X2} /L P ) = ( {AY} /L P ) ) )"),
        ("q1", "syl3anc", "x2 ay pj q"),
        ("q2", "mpd", "m2 q1"),
        ("two", "2nn0", ""),
        ("two1", "a1i", "two", f"|- ( {CY} -> 2 e. NN0 )"),
        ("l", "lgsexpl", "", f"|- ( ( X e. ZZ /\\ P e. NN0 /\\ 2 e. NN0 ) "
         f"-> ( {X2} /L P ) = ( {XP} ^ 2 ) )"),
        ("l1", "syl3anc", "x pn0 two1 l"),
        ("r", "lgsdirprm", "", f"|- ( ( A e. ZZ /\\ ( Y ^ 2 ) e. ZZ /\\ "
         f"P e. Prime ) -> ( {AY} /L P ) = ( {L} x. ( ( Y ^ 2 ) /L P ) ) )"),
        ("r1", "syl3anc", "a y2 pp1 r"),
        ("rr", "lgsexpl", "", f"|- ( ( Y e. ZZ /\\ P e. NN0 /\\ 2 e. NN0 ) "
         f"-> ( ( Y ^ 2 ) /L P ) = ( {YP} ^ 2 ) )"),
        ("rr1", "syl3anc", "y pn0 two1 rr"),
        ("cg", "coprm", "", "|- ( ( P e. Prime /\\ Y e. ZZ ) -> "
         "( -. P || Y <-> ( P gcd Y ) = 1 ) )"),
        ("cg1", "syl2anc", "pp1 y cg"),
        ("cg2", "mpbid", "ny cg1"),
        ("cgc", "gcdcom", "", "|- ( ( P e. ZZ /\\ Y e. ZZ ) -> "
         "( P gcd Y ) = ( Y gcd P ) )"),
        ("cgc1", "syl2anc", "pz1 y cgc"),
        ("cg3", "eqtr3d", "cgc1 cg2"),
        ("cs", "lgssq1", "", "|- ( ( Y e. ZZ /\\ P e. ZZ /\\ "
         f"( Y gcd P ) = 1 ) -> ( {YP} ^ 2 ) = 1 )"),
        ("cs1", "syl3anc", "y pz1 cg3 cs"),
        ("e1", "eqtr3d", "l1 q2"),
        ("e2", "eqtrd", "e1 r1"),
        ("e3", "oveq2d", "rr1", f"|- ( {CY} -> ( {L} x. ( ( Y ^ 2 ) /L P ) ) "
         f"= ( {L} x. ( {YP} ^ 2 ) ) )"),
        ("e4", "oveq2d", "cs1", f"|- ( {CY} -> ( {L} x. ( {YP} ^ 2 ) ) = "
         f"( {L} x. 1 ) )"),
        ("e5", "3eqtrd", "e2 e3 e4"),
        ("lz", "lgscl", "", f"|- ( ( A e. ZZ /\\ P e. ZZ ) -> {L} e. ZZ )"),
        ("lz1", "syl2anc", "a pz1 lz"),
        ("lr", "zred", "lz1"),
        ("lc", "zcnd", "lz1"),
        ("e6", "mulridd", "lc"),
        ("e7", "eqtrd", "e5 e6"),
        ("xl", "lgscl", "", f"|- ( ( X e. ZZ /\\ P e. ZZ ) -> {XP} e. ZZ )"),
        ("xl1", "syl2anc", "x pz1 xl"),
        ("xr", "zred", "xl1"),
        ("ge", "sqge0d", "xr"),
        ("ge1", "breqtrd", "ge e7"),
        ("rm", "neg1rr", ""),
        ("rm1", "a1i", "rm", f"|- ( {CY} -> -u 1 e. RR )"),
        ("r0", "0red", "", f"|- ( {CY} -> 0 e. RR )"),
        ("lt", "neg1lt0", ""),
        ("lt1", "a1i", "lt", f"|- ( {CY} -> -u 1 < 0 )"),
        ("lt2", "ltletrd", "rm1 r0 lr lt1 ge1"),
        ("n1", "ltned", "rm1 lt2"),
        ("n2", "necomd", "n1"),
        ("n3", "neneqd", "n2"),
        ("o", "lgsprmpm1", "", f"|- ( ( A e. ZZ /\\ P e. Prime /\\ "
         f"-. P || A ) -> ( {L} = 1 \\/ {L} = -u 1 ) )"),
        ("o1", "syl3anc", "a pp1 na o"),
        ("oe", "orel2", "", f"|- ( -. {L} = -u 1 -> ( ( {L} = 1 \\/ "
         f"{L} = -u 1 ) -> {L} = 1 ) )"),
        ("qed", "sylc", "n3 o1 oe"),
    ],
)

lgsdvdsq1b = dict(
    label="lgsdvdsq1b",
    lean="legendreSym.eq__one__of__sq__sub__mul__sq__eq__zero'", module=MLB,
    text="If an odd prime ` P ` divides ` ( ( X ^ 2 ) - ( A x. ( Y ^ 2 ) ) ) ` "
    "but neither ` A ` nor ` X ` , then the Legendre symbol of ` A ` over "
    "` P ` is ` 1 ` .  Integer form; compare ~ lgsdvdsq1 .",
    hyps=[],
    concl=f"|- ( {CX} -> {L} = 1 )",
    steps=basics(CX) + [
        ("nx", "simpr", "", f"|- ( {CX} -> -. P || X )"),
        ("tn", "2nn", ""),
        ("tn1", "a1i", "tn", f"|- ( {CX} -> 2 e. NN )"),
        ("ey", "prmdvdsexp", "", "|- ( ( P e. Prime /\\ Y e. ZZ /\\ "
         "2 e. NN ) -> ( P || ( Y ^ 2 ) <-> P || Y ) )"),
        ("ey1", "syl3anc", "pp1 y tn1 ey"),
        ("ey2", "biimprd", "ey1"),
        ("ea", "dvdsmultr2", "", "|- ( ( P e. ZZ /\\ A e. ZZ /\\ "
         f"( Y ^ 2 ) e. ZZ ) -> ( P || ( Y ^ 2 ) -> P || {AY} ) )"),
        ("ea1", "syl3anc", "pz1 a y2 ea"),
        ("es", "dvdssub2", "", f"|- ( ( ( P e. ZZ /\\ {X2} e. ZZ /\\ "
         f"{AY} e. ZZ ) /\\ P || ( {X2} - {AY} ) ) -> ( P || {X2} <-> "
         f"P || {AY} ) )"),
        ("es1", "syl31anc", "pz1 x2 ay d es"),
        ("es2", "biimprd", "es1"),
        ("ex", "prmdvdsexp", "", "|- ( ( P e. Prime /\\ X e. ZZ /\\ "
         f"2 e. NN ) -> ( P || {X2} <-> P || X ) )"),
        ("ex1", "syl3anc", "pp1 x tn1 ex"),
        ("ex2", "biimpd", "ex1"),
        ("c1", "syld", "ey2 ea1"),
        ("c2", "syld", "c1 es2"),
        ("c3", "syld", "c2 ex2"),
        ("c4", "con3d", "c3"),
        ("ny", "mpd", "nx c4"),
        ("h", "simpl", "", f"|- ( {CX} -> {H5} )"),
        ("hy", "jca", "h ny"),
        ("t", "lgsdvdsq1", "", f"|- ( {CY} -> {L} = 1 )"),
        ("qed", "syl", "hy t"),
    ],
)

ALL = [lgsdvdsq1, lgsdvdsq1b]
