"""Legendre and Jacobi symbol: quadratic reciprocity modulo four, and
square roots of -1, 2 and primes modulo a prime (Mathlib legendreSym,
jacobiSym, ZMod)."""
AUTHOR = "opus"
MLB = "Mathlib.NumberTheory.LegendreSymbol.Basic"
MJS = "Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol"
MQR = "Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity"
P = "( A /L P )"


def thm(label, lean, module, text, concl, steps, dv=None):
    """Packs one closed theorem."""
    out = dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


def a1(name, ref, ctx, stmt):
    """Steps putting the closed fact ` ref ` under the antecedent ` ctx ` ."""
    return [(name + "0", ref, ""),
            (name, "a1i", name + "0", f"|- ( {ctx} -> {stmt} )")]


def modr(t, r):
    """Steps proving ` ( r mod 4 ) = r ` for r = 1, 2, 3, ending in ` t ` ."""
    if r == 1:
        return [
            (t + "a", "4re", ""), (t + "b", "1lt4", ""),
            (t + "c", "1mod", "", "|- ( ( 4 e. RR /\\ 1 < 4 ) -> "
             "( 1 mod 4 ) = 1 )"),
            (t, "mp2an", f"{t}a {t}b {t}c"),
        ]
    return [
        (t + "a", f"{r}re", ""), (t + "b1", "4re", ""), (t + "b2", "4pos", ""),
        (t + "b", "elrpii", f"{t}b1 {t}b2", "|- 4 e. RR+"),
        (t + "c", "0re", ""),
        (t + "d", f"{r}pos", ""),
        (t + "e", "ltleii", f"{t}c {t}a {t}d", f"|- 0 <_ {r}"),
        (t + "f", f"{r}lt4", ""),
        (t + "g", "modid", "", f"|- ( ( ( {r} e. RR /\\ 4 e. RR+ ) /\\ "
         f"( 0 <_ {r} /\\ {r} < 4 ) ) -> ( {r} mod 4 ) = {r} )"),
        (t, "mp4an", f"{t}a {t}b {t}e {t}f {t}g"),
    ]


def m4dvds(t, ctx, v, vz, r):
    """Steps for ` ( ctx -> ( ( v mod 4 ) = r <-> 4 || ( v - r ) ) ) ` ."""
    return modr(t + "r", r) + [
        (t + "q", "eqeq2i", t + "r", f"|- ( ( {v} mod 4 ) = ( {r} mod 4 ) "
         f"<-> ( {v} mod 4 ) = {r} )"),
    ] + a1(t + "n", "4nn", ctx, "4 e. NN") + a1(
        t + "z", f"{r}z", ctx, f"{r} e. ZZ") + [
        (t + "m", "moddvds", "", f"|- ( ( 4 e. NN /\\ {v} e. ZZ /\\ "
         f"{r} e. ZZ ) -> ( ( {v} mod 4 ) = ( {r} mod 4 ) <-> "
         f"4 || ( {v} - {r} ) ) )"),
        (t + "m1", "syl3anc", f"{t}n {vz} {t}z {t}m"),
        (t, "bitr3id", f"{t}q {t}m1"),
    ]


def oddv(t, ctx, v, vz, vd, r):
    """Steps for ` ( ctx -> -. 2 || v ) ` from ` vd ` , a step for
    ` ( ctx -> 4 || ( v - r ) ) ` with r odd."""
    vr = f"( {v} - {r} )"
    return (a1(t + "2", "2z", ctx, "2 e. ZZ") + a1(t + "4", "4z", ctx,
                                                    "4 e. ZZ")
            + a1(t + "z", f"{r}z", ctx, f"{r} e. ZZ") + [
        (t + "s", "zsubcld", f"{vz} {t}z"),
    ] + a1(t + "e", "z4even", ctx, "2 || 4") + [
        (t + "ti", "dvdstr", "", f"|- ( ( 2 e. ZZ /\\ 4 e. ZZ /\\ "
         f"{vr} e. ZZ ) -> ( ( 2 || 4 /\\ 4 || {vr} ) -> 2 || {vr} ) )"),
        (t + "t1", "syl3anc", f"{t}2 {t}4 {t}s {t}ti"),
        (t + "t", "mp2and", f"{t}e {vd} {t}t1"),
        (t + "bi", "dvdssub2", "", f"|- ( ( ( 2 e. ZZ /\\ {v} e. ZZ /\\ "
         f"{r} e. ZZ ) /\\ 2 || {vr} ) -> ( 2 || {v} <-> 2 || {r} ) )"),
        (t + "b", "syl31anc", f"{t}2 {vz} {t}z {t}t {t}bi"),
    ] + a1(t + "n", f"n2dvds{r}", ctx, f"-. 2 || {r}") + [
        (t, "mtbird", f"{t}n {t}b"),
    ])


def half(v):
    """Returns ` ( ( v - 1 ) / 2 ) ` ."""
    return f"( ( {v} - 1 ) / 2 )"


def hpar(t, ctx, v, vz, vo, m3=False):
    """Steps for ` ( ctx -> ( 2 || h <-> 4 || ( v - 1 ) ) ) ` (named ` t ` )
    and ` ( ctx -> h e. ZZ ) ` (named ` t h ` ) where h is ` half(v) ` , from
    ` vo ` for ` ( ctx -> -. 2 || v ) ` .  With ` m3 ` also
    ` ( ctx -> ( -. 2 || h <-> 4 || ( v - 3 ) ) ) ` (named ` t m3 ` )."""
    h = half(v)
    out = [
        (t + "hi", "oddm1d2", "", f"|- ( {v} e. ZZ -> ( -. 2 || {v} <-> "
         f"{h} e. ZZ ) )"),
        (t + "h0", "syl", f"{vz} {t}hi"),
        (t + "h", "mpbid", f"{vo} {t}h0"),
        (t + "2z", "2z", ""), (t + "2ne", "2ne0", ""),
        (t + "2k", "pm3.2i", f"{t}2z {t}2ne",
         "|- ( 2 e. ZZ /\\ 2 =/= 0 )"),
        (t + "k", "a1i", f"{t}2k", f"|- ( {ctx} -> ( 2 e. ZZ /\\ "
         "2 =/= 0 ) )"),
        (t + "2", "a1i", f"{t}2z", f"|- ( {ctx} -> 2 e. ZZ )"),
        (t + "ci", "dvdscmulr", "", f"|- ( ( 2 e. ZZ /\\ {h} e. ZZ /\\ "
         f"( 2 e. ZZ /\\ 2 =/= 0 ) ) -> ( ( 2 x. 2 ) || ( 2 x. {h} ) <-> "
         f"2 || {h} ) )"),
        (t + "c", "syl3anc", f"{t}2 {t}h {t}k {t}ci"),
        (t + "v1i", "peano2zm", "", f"|- ( {v} e. ZZ -> ( {v} - 1 ) e. ZZ )"),
        (t + "v1", "syl", f"{vz} {t}v1i"),
        (t + "v1c", "zcnd", f"{t}v1"),
        (t + "tc", "2cnd", "", f"|- ( {ctx} -> 2 e. CC )"),
        (t + "tn", "a1i", f"{t}2ne", f"|- ( {ctx} -> 2 =/= 0 )"),
        (t + "m", "divcan2d", f"{t}v1c {t}tc {t}tn",
         f"|- ( {ctx} -> ( 2 x. {h} ) = ( {v} - 1 ) )"),
    ] + a1(t + "f", "2t2e4", ctx, "( 2 x. 2 ) = 4") + [
        (t + "g", "breq12d", f"{t}f {t}m", f"|- ( {ctx} -> ( ( 2 x. 2 ) || "
         f"( 2 x. {h} ) <-> 4 || ( {v} - 1 ) ) )"),
        (t, "bitr3d", f"{t}c {t}g"),
    ]
    if not m3:
        return out
    hm = f"( {h} - 1 )"
    return out + [
        (t + "hmi", "peano2zm", "", f"|- ( {h} e. ZZ -> {hm} e. ZZ )"),
        (t + "hm", "syl", f"{t}h {t}hmi"),
        (t + "di", "dvdscmulr", "", f"|- ( ( 2 e. ZZ /\\ {hm} e. ZZ /\\ "
         f"( 2 e. ZZ /\\ 2 =/= 0 ) ) -> ( ( 2 x. 2 ) || ( 2 x. {hm} ) <-> "
         f"2 || {hm} ) )"),
        (t + "d", "syl3anc", f"{t}2 {t}hm {t}k {t}di"),
        (t + "hc", "zcnd", f"{t}h"),
        (t + "1c", "1cnd", "", f"|- ( {ctx} -> 1 e. CC )"),
        (t + "vc", "zcnd", vz),
        (t + "a1", "subdid", f"{t}tc {t}hc {t}1c", f"|- ( {ctx} -> "
         f"( 2 x. {hm} ) = ( ( 2 x. {h} ) - ( 2 x. 1 ) ) )"),
    ] + a1(t + "b", "2t1e2", ctx, "( 2 x. 1 ) = 2") + [
        (t + "a2", "oveq12d", f"{t}m {t}b", f"|- ( {ctx} -> "
         f"( ( 2 x. {h} ) - ( 2 x. 1 ) ) = ( ( {v} - 1 ) - 2 ) )"),
        (t + "a3", "subsub4d", f"{t}vc {t}1c {t}tc", f"|- ( {ctx} -> "
         f"( ( {v} - 1 ) - 2 ) = ( {v} - ( 1 + 2 ) ) )"),
        (t + "a4a", "1p2e3", ""),
        (t + "a4", "oveq2i", f"{t}a4a",
         f"|- ( {v} - ( 1 + 2 ) ) = ( {v} - 3 )"),
        (t + "a5", "3eqtrd", f"{t}a1 {t}a2 {t}a3"),
        (t + "a6", "eqtrdi", f"{t}a5 {t}a4"),
        (t + "g3", "breq12d", f"{t}f {t}a6", f"|- ( {ctx} -> ( ( 2 x. 2 ) "
         f"|| ( 2 x. {hm} ) <-> 4 || ( {v} - 3 ) ) )"),
        (t + "e3", "bitr3d", f"{t}d {t}g3"),
        (t + "oi", "oddm1even", "", f"|- ( {h} e. ZZ -> ( -. 2 || {h} <-> "
         f"2 || {hm} ) )"),
        (t + "o", "syl", f"{t}h {t}oi"),
        (t + "m3", "bitrd", f"{t}o {t}e3"),
    ]


H = half("M")
L = half("N")
HL = f"( {H} x. {L} )"
NM = "( N /L M )"
G1 = "( ( M e. NN /\\ ( M mod 4 ) = 1 ) /\\ ( N e. NN /\\ -. 2 || N ) )"
QR3 = (f"|- ( ( ( M e. NN /\\ -. 2 || M ) /\\ ( N e. NN /\\ -. 2 || N ) ) "
       f"-> ( M /L N ) = ( ( -u 1 ^ {HL} ) x. {NM} ) )")

lgsquad1mod4 = thm(
    "lgsquad1mod4", "jacobiSym.quadratic__reciprocity__one__mod__four", MJS,
    "Quadratic reciprocity when one argument is ` 1 ` modulo ` 4 ` : the "
    "Jacobi symbols ` ( M /L N ) ` and ` ( N /L M ) ` agree.  This covers "
    "legendreSym.quadratic__reciprocity__one__mod__four .  Compare "
    "~ lgsquad3 .",
    f"|- ( {G1} -> ( M /L N ) = {NM} )",
    [
        ("mn", "simpll", "", f"|- ( {G1} -> M e. NN )"),
        ("m4", "simplr", "", f"|- ( {G1} -> ( M mod 4 ) = 1 )"),
        ("nn", "simprl", "", f"|- ( {G1} -> N e. NN )"),
        ("no", "simprr", "", f"|- ( {G1} -> -. 2 || N )"),
        ("mz", "nnzd", "mn"),
        ("nz", "nnzd", "nn"),
    ] + m4dvds("a", G1, "M", "mz", 1) + [
        ("ad", "mpbid", "m4 a"),
    ] + oddv("o", G1, "M", "mz", "ad", 1) + hpar("h", G1, "M", "mz", "o") + [
        ("e", "mpbird", "ad h"),
        ("li", "oddm1d2", "", f"|- ( N e. ZZ -> ( -. 2 || N <-> "
         f"{L} e. ZZ ) )"),
        ("l0", "syl", "nz li"),
        ("l", "mpbid", "no l0"),
        ("t2", "a1i", "h2z", f"|- ( {G1} -> 2 e. ZZ )"),
        ("dmi", "dvdsmultr1", "", f"|- ( ( 2 e. ZZ /\\ {H} e. ZZ /\\ "
         f"{L} e. ZZ ) -> ( 2 || {H} -> 2 || {HL} ) )"),
        ("dm1", "syl3anc", "t2 hh l dmi"),
        ("dm", "mpd", "e dm1"),
        ("hl", "zmulcld", "hh l"),
        ("pi", "m1exp1", "", f"|- ( {HL} e. ZZ -> ( ( -u 1 ^ {HL} ) = 1 <-> "
         f"2 || {HL} ) )"),
        ("p0", "syl", "hl pi"),
        ("pw", "mpbird", "dm p0"),
        ("qi", "lgsquad3", "", QR3),
        ("q", "syl22anc", "mn o nn no qi"),
        ("q2", "oveq1d", "pw", f"|- ( {G1} -> ( ( -u 1 ^ {HL} ) x. {NM} ) "
         f"= ( 1 x. {NM} ) )"),
        ("ci", "lgscl", "", f"|- ( ( N e. ZZ /\\ M e. ZZ ) -> {NM} e. ZZ )"),
        ("c", "syl2anc", "nz mz ci"),
        ("cc", "zcnd", "c"),
        ("q3", "mullidd", "cc"),
        ("qed", "3eqtrd", "q q2 q3"),
    ],
)

G3M = "( ( M e. NN /\\ ( M mod 4 ) = 3 ) /\\ ( N e. NN /\\ ( N mod 4 ) = 3 ) )"

lgsquad3mod4 = thm(
    "lgsquad3mod4", "jacobiSym.quadratic__reciprocity__three__mod__four",
    MJS,
    "Quadratic reciprocity when both arguments are ` 3 ` modulo ` 4 ` : the "
    "Jacobi symbols ` ( M /L N ) ` and ` ( N /L M ) ` are opposite.  This "
    "covers legendreSym.quadratic__reciprocity__three__mod__four .  Compare "
    "~ lgsquad3 .",
    f"|- ( {G3M} -> ( M /L N ) = -u {NM} )",
    [
        ("mn", "simpll", "", f"|- ( {G3M} -> M e. NN )"),
        ("m4", "simplr", "", f"|- ( {G3M} -> ( M mod 4 ) = 3 )"),
        ("nn", "simprl", "", f"|- ( {G3M} -> N e. NN )"),
        ("n4", "simprr", "", f"|- ( {G3M} -> ( N mod 4 ) = 3 )"),
        ("mz", "nnzd", "mn"),
        ("nz", "nnzd", "nn"),
    ] + m4dvds("a", G3M, "M", "mz", 3) + [
        ("ad", "mpbid", "m4 a"),
    ] + oddv("o", G3M, "M", "mz", "ad", 3) + m4dvds("b", G3M, "N", "nz", 3)
    + [
        ("bd", "mpbid", "n4 b"),
    ] + oddv("p", G3M, "N", "nz", "bd", 3)
    + hpar("h", G3M, "M", "mz", "o", True)
    + hpar("k", G3M, "N", "nz", "p", True) + [
        ("hx", "mpbird", "ad hm3"),
        ("kx", "mpbird", "bd km3"),
        ("ni", "n2dvdsmulbd", "hh kh"),
        ("j", "jca", "hx kx"),
        ("nd", "mpbird", "j ni"),
        ("hl", "zmulcld", "hh kh"),
        ("pi", "m1expo", "", f"|- ( ( {HL} e. ZZ /\\ -. 2 || {HL} ) -> "
         f"( -u 1 ^ {HL} ) = -u 1 )"),
        ("pw", "syl2anc", "hl nd pi"),
        ("qi", "lgsquad3", "", QR3),
        ("q", "syl22anc", "mn o nn p qi"),
        ("q2", "oveq1d", "pw", f"|- ( {G3M} -> ( ( -u 1 ^ {HL} ) x. {NM} ) "
         f"= ( -u 1 x. {NM} ) )"),
        ("ci", "lgscl", "", f"|- ( ( N e. ZZ /\\ M e. ZZ ) -> {NM} e. ZZ )"),
        ("c", "syl2anc", "nz mz ci"),
        ("cc", "zcnd", "c"),
        ("q3", "mulm1d", "cc"),
        ("qed", "3eqtrd", "q q2 q3"),
    ],
)

G3 = "( A e. ZZ /\\ P e. ( Prime \\ { 2 } ) )"
E = "E. x e. ZZ P || ( ( x ^ 2 ) - A )"
D = "P || A"
F3 = f"( {G3} /\\ {P} = -u 1 )"
B3 = f"( {G3} /\\ -. {E} )"
T3 = f"( {P} = -u 1 \\/ {P} = 0 \\/ {P} = 1 )"
NE1 = [
    ("r1", "neg1rr", ""),
    ("r2", "0re", ""),
    ("r3", "1re", ""),
    ("l1", "neg1lt0", ""),
    ("l2", "0lt1", ""),
    ("l3", "lttri", "r1 r2 r3",
     "|- ( ( -u 1 < 0 /\\ 0 < 1 ) -> -u 1 < 1 )"),
    ("l4", "mp2an", "l1 l2 l3"),
    ("l5", "ltneii", "r1 l4", "|- -u 1 =/= 1"),
]

lgsm1nsq = thm(
    "lgsm1nsq", "legendreSym.eq__neg__one__iff", MLB,
    "The Legendre symbol of an integer over an odd prime is ` -u 1 ` if and "
    "only if the integer is not a square modulo the prime.  Mathlib also "
    "allows ` P = 2 ` , where the Kronecker symbol differs.  Compare ~ lgsqr .",
    f"|- ( {G3} -> ( {P} = -u 1 <-> -. {E} ) )",
    NE1 + [
        ("a", "simpl", "", f"|- ( {G3} -> A e. ZZ )"),
        ("p", "simpr", "", f"|- ( {G3} -> P e. ( Prime \\ {{ 2 }} ) )"),
        ("pp", "eldifi", "", "|- ( P e. ( Prime \\ { 2 } ) -> P e. Prime )"),
        ("pp1", "syl", "p pp"),
        ("pn", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn1", "syl", "pp1 pn"),
        ("pz", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pz1", "syl", "pp1 pz"),
        ("t", "lgscl1", "", "|- ( ( A e. ZZ /\\ P e. ZZ ) -> "
         f"{P} e. {{ -u 1 , 0 , 1 }} )"),
        ("t0", "syl2anc", "a pz1 t"),
        ("t1i", "eltpi", "", f"|- ( {P} e. {{ -u 1 , 0 , 1 }} -> {T3} )"),
        ("t1", "syl", "t0 t1i"),
        ("e0a", "lgsprme0", "", "|- ( ( A e. ZZ /\\ P e. Prime ) -> "
         f"( {P} = 0 <-> ( A mod P ) = 0 ) )"),
        ("e0b", "syl2anc", "a pp1 e0a"),
        ("e0c", "dvdsval3", "", "|- ( ( P e. NN /\\ A e. ZZ ) -> "
         f"( {D} <-> ( A mod P ) = 0 ) )"),
        ("e0d", "syl2anc", "pn1 a e0c"),
        ("e0", "bitr4d", "e0b e0d"),
        ("e1", "lgsqr", "", f"|- ( {G3} -> ( {P} = 1 <-> "
         f"( -. {D} /\\ {E} ) ) )"),
        ("w1", "sq0", ""),
        ("w2", "oveq1i", "w1", "|- ( ( 0 ^ 2 ) - A ) = ( 0 - A )"),
        ("w3", "df-neg", "", "|- -u A = ( 0 - A )"),
        ("w4", "eqtr4i", "w2 w3"),
        ("w5", "breq2i", "w4", "|- ( P || ( ( 0 ^ 2 ) - A ) <-> "
         "P || -u A )"),
        ("w6i", "dvdsnegb", "", "|- ( ( P e. ZZ /\\ A e. ZZ ) -> "
         f"( {D} <-> P || -u A ) )"),
        ("w6", "syl2anc", "pz1 a w6i"),
        ("w7", "bitr4di", "w6 w5"),
        ("w8", "biimpd", "w7"),
        ("v1", "oveq1", "", "|- ( x = 0 -> ( x ^ 2 ) = ( 0 ^ 2 ) )"),
        ("v2", "oveq1d", "v1", "|- ( x = 0 -> ( ( x ^ 2 ) - A ) = "
         "( ( 0 ^ 2 ) - A ) )"),
        ("v3", "breq2d", "v2", "|- ( x = 0 -> ( P || ( ( x ^ 2 ) - A ) <-> "
         "P || ( ( 0 ^ 2 ) - A ) ) )"),
        ("v4", "rspcev", "v3", "|- ( ( 0 e. ZZ /\\ "
         f"P || ( ( 0 ^ 2 ) - A ) ) -> {E} )"),
        ("z0", "0z", ""),
        ("v5", "mpan", "z0 v4"),
        ("de", "syl6", "w8 v5"),
        ("f1", "simpr", "", f"|- ( {F3} -> {P} = -u 1 )"),
        ("f2i", "neeq1", "", f"|- ( {P} = -u 1 -> ( {P} =/= 0 <-> "
         "-u 1 =/= 0 ) )"),
        ("n0", "neg1ne0", ""),
        ("f2j", "mpbiri", "n0 f2i"),
        ("f2k", "syl", "f1 f2j"),
        ("f2", "neneqd", "f2k"),
        ("f3i", "neeq1", "", f"|- ( {P} = -u 1 -> ( {P} =/= 1 <-> "
         "-u 1 =/= 1 ) )"),
        ("f3j", "mpbiri", "l5 f3i"),
        ("f3k", "syl", "f1 f3j"),
        ("f3", "neneqd", "f3k"),
        ("fe0", "adantr", "e0", f"|- ( {F3} -> ( {P} = 0 <-> {D} ) )"),
        ("fd", "mtbid", "f2 fe0"),
        ("fe1", "adantr", "e1", f"|- ( {F3} -> ( {P} = 1 <-> "
         f"( -. {D} /\\ {E} ) ) )"),
        ("fn", "mtbid", "f3 fe1"),
        ("im", "imnan", "", f"|- ( ( -. {D} -> -. {E} ) <-> "
         f"-. ( -. {D} /\\ {E} ) )"),
        ("fi", "sylibr", "fn im"),
        ("fw", "mpd", "fd fi"),
        ("b1", "simpr", "", f"|- ( {B3} -> -. {E} )"),
        ("bde", "adantr", "de", f"|- ( {B3} -> ( {D} -> {E} ) )"),
        ("b2", "mtod", "b1 bde"),
        ("be0", "adantr", "e0", f"|- ( {B3} -> ( {P} = 0 <-> {D} ) )"),
        ("b3", "mtbird", "b2 be0"),
        ("b4", "intnand", "b1", f"|- ( {B3} -> -. ( -. {D} /\\ {E} ) )"),
        ("be1", "adantr", "e1", f"|- ( {B3} -> ( {P} = 1 <-> "
         f"( -. {D} /\\ {E} ) ) )"),
        ("b5", "mtbird", "b4 be1"),
        ("bt", "adantr", "t1", f"|- ( {B3} -> {T3} )"),
        ("b6i", "3orel2", "", f"|- ( -. {P} = 0 -> ( {T3} -> "
         f"( {P} = -u 1 \\/ {P} = 1 ) ) )"),
        ("b6", "sylc", "b3 bt b6i"),
        ("b7i", "orel2", "", f"|- ( -. {P} = 1 -> ( ( {P} = -u 1 \\/ "
         f"{P} = 1 ) -> {P} = -u 1 ) )"),
        ("bw", "sylc", "b5 b6 b7i"),
        ("qed", "impbida", "fw bw"),
    ],
    ["$d x A $.", "$d x P $."],
)



EP = "E. x e. ZZ P || ( ( x ^ 2 ) + 1 )"
EM = "E. x e. ZZ P || ( ( x ^ 2 ) - -u 1 )"
E2P = "E. x e. ZZ 2 || ( ( x ^ 2 ) + 1 )"
O = "( P e. Prime /\\ P =/= 2 )"
OP = "P e. ( Prime \\ { 2 } )"
HP = half("P")

lgssqm1b = thm(
    "lgssqm1b", "ZMod.exists__sq__eq__neg__one__iff", MLB,
    "The number ` -u 1 ` is a square modulo a prime ` P ` if and only if "
    "` P ` is not ` 3 ` modulo ` 4 ` .  Compare ~ m1lgs and ~ 2sqb .",
    f"|- ( P e. Prime -> ( {EP} <-> ( P mod 4 ) =/= 3 ) )",
    [
        ("c1", "breq1", "", "|- ( P = 2 -> ( P || ( ( x ^ 2 ) + 1 ) <-> "
         "2 || ( ( x ^ 2 ) + 1 ) ) )"),
        ("c2", "rexbidv", "c1", f"|- ( P = 2 -> ( {EP} <-> {E2P} ) )"),
        ("c3", "oveq1", "", "|- ( P = 2 -> ( P mod 4 ) = ( 2 mod 4 ) )"),
        ("c4", "neeq1d", "c3", "|- ( P = 2 -> ( ( P mod 4 ) =/= 3 <-> "
         "( 2 mod 4 ) =/= 3 ) )"),
        ("c5", "bibi12d", "c2 c4"),
        ("w1", "sq1", ""),
        ("w2", "oveq1i", "w1", "|- ( ( 1 ^ 2 ) + 1 ) = ( 1 + 1 )"),
        ("w3", "1p1e2", ""),
        ("w4", "eqtri", "w2 w3"),
        ("w5", "2z", ""),
        ("w6", "iddvds", "", "|- ( 2 e. ZZ -> 2 || 2 )"),
        ("w7", "ax-mp", "w5 w6"),
        ("w8", "breqtrri", "w7 w4", "|- 2 || ( ( 1 ^ 2 ) + 1 )"),
        ("v1", "oveq1", "", "|- ( x = 1 -> ( x ^ 2 ) = ( 1 ^ 2 ) )"),
        ("v2", "oveq1d", "v1", "|- ( x = 1 -> ( ( x ^ 2 ) + 1 ) = "
         "( ( 1 ^ 2 ) + 1 ) )"),
        ("v3", "breq2d", "v2", "|- ( x = 1 -> ( 2 || ( ( x ^ 2 ) + 1 ) <-> "
         "2 || ( ( 1 ^ 2 ) + 1 ) ) )"),
        ("v4", "rspcev", "v3", "|- ( ( 1 e. ZZ /\\ "
         f"2 || ( ( 1 ^ 2 ) + 1 ) ) -> {E2P} )"),
        ("v1z", "1z", ""),
        ("v5", "mp2an", "v1z w8 v4"),
    ] + modr("u", 2) + [
        ("u1a", "2re", ""), ("u1b", "3re", ""), ("u1c", "2lt3", ""),
        ("u1", "ltneii", "u1a u1c", "|- 2 =/= 3"),
        ("u2", "neeq1i", "u", "|- ( ( 2 mod 4 ) =/= 3 <-> 2 =/= 3 )"),
        ("u3", "mpbir", "u1 u2"),
        ("ch", "2th", "v5 u3"),
        ("ch1", "a1i", "ch", f"|- ( P e. Prime -> ( {E2P} <-> "
         "( 2 mod 4 ) =/= 3 ) )"),
        ("o1", "id", "", f"|- ( {O} -> {O} )"),
        ("es", "eldifsn", "", f"|- ( {OP} <-> {O} )"),
        ("op", "sylibr", "o1 es"),
        ("pp", "simpl", "", f"|- ( {O} -> P e. Prime )"),
        ("pzi", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pz", "syl", "pp pzi"),
        ("odi", "oddn2prm", "", f"|- ( {OP} -> -. 2 || P )"),
        ("od", "syl", "op odi"),
        ("lq", "lgsqr", "", f"|- ( ( -u 1 e. ZZ /\\ {OP} ) -> "
         f"( ( -u 1 /L P ) = 1 <-> ( -. P || -u 1 /\\ {EM} ) ) )"),
    ] + a1("nz", "neg1z", O, "-u 1 e. ZZ") + [
        ("lq1", "syl2anc", "nz op lq"),
        ("r1", "zsqcl", "", "|- ( x e. ZZ -> ( x ^ 2 ) e. ZZ )"),
        ("r2", "zcnd", "r1"),
        ("r3", "ax-1cn", ""),
        ("r3a", "a1i", "r3", "|- ( x e. ZZ -> 1 e. CC )"),
        ("r4", "subneg", "", "|- ( ( ( x ^ 2 ) e. CC /\\ 1 e. CC ) -> "
         "( ( x ^ 2 ) - -u 1 ) = ( ( x ^ 2 ) + 1 ) )"),
        ("r5", "syl2anc", "r2 r3a r4"),
        ("r6", "breq2d", "r5", "|- ( x e. ZZ -> ( P || ( ( x ^ 2 ) - -u 1 ) "
         "<-> P || ( ( x ^ 2 ) + 1 ) ) )"),
        ("r7", "rexbiia", "r6"),
        ("r8", "anbi2i", "r7", f"|- ( ( -. P || -u 1 /\\ {EM} ) <-> "
         f"( -. P || -u 1 /\\ {EP} ) )"),
        ("lq2", "bitrdi", "lq1 r8"),
        ("n1i", "nprmdvds1", "", "|- ( P e. Prime -> -. P || 1 )"),
        ("n1", "syl", "pp n1i"),
    ] + a1("oz", "1z", O, "1 e. ZZ") + [
        ("ngi", "dvdsnegb", "", "|- ( ( P e. ZZ /\\ 1 e. ZZ ) -> "
         "( P || 1 <-> P || -u 1 ) )"),
        ("ng", "syl2anc", "pz oz ngi"),
        ("nd", "mtbid", "n1 ng"),
        ("ba", "biantrurd", "nd", f"|- ( {O} -> ( {EP} <-> "
         f"( -. P || -u 1 /\\ {EP} ) ) )"),
        ("e1", "bitr4d", "lq2 ba"),
        ("mli", "m1lgs", "", f"|- ( {OP} -> ( ( -u 1 /L P ) = 1 <-> "
         "( P mod 4 ) = 1 ) )"),
        ("ml", "syl", "op mli"),
        ("e2", "bitr3d", "e1 ml"),
    ] + m4dvds("a", O, "P", "pz", 1) + m4dvds("b", O, "P", "pz", 3)
    + hpar("h", O, "P", "pz", "od", True) + [
        ("f1", "bitr4d", "a h"),
        ("f2", "bitr4d", "hm3 b"),
        ("f3", "necon3bbid", "f2"),
        ("f4", "notnotb", "", f"|- ( 2 || {HP} <-> -. -. 2 || {HP} )"),
        ("f5", "bitrid", "f4 f3"),
        ("qo", "3bitrd", "e2 f1 f5"),
        ("qed", "pm2.61ne", "c5 qo ch1"),
    ],
    ["$d x P $."],
)

GX = "( P e. Prime /\\ X e. ZZ /\\ P || ( ( X ^ 2 ) + 1 ) )"

lgssqm1 = thm(
    "lgssqm1", "ZMod.mod__four__ne__three__of__sq__eq__neg__one", MLB,
    "A prime dividing ` ( ( X ^ 2 ) + 1 ) ` is not ` 3 ` modulo ` 4 ` .  "
    "Compare ~ lgssqm1b .",
    f"|- ( {GX} -> ( P mod 4 ) =/= 3 )",
    [
        ("p", "simp1", "", f"|- ( {GX} -> P e. Prime )"),
        ("x", "simp2", "", f"|- ( {GX} -> X e. ZZ )"),
        ("d", "simp3", "", f"|- ( {GX} -> P || ( ( X ^ 2 ) + 1 ) )"),
        ("v1", "oveq1", "", "|- ( x = X -> ( x ^ 2 ) = ( X ^ 2 ) )"),
        ("v2", "oveq1d", "v1", "|- ( x = X -> ( ( x ^ 2 ) + 1 ) = "
         "( ( X ^ 2 ) + 1 ) )"),
        ("v3", "breq2d", "v2", "|- ( x = X -> ( P || ( ( x ^ 2 ) + 1 ) <-> "
         "P || ( ( X ^ 2 ) + 1 ) ) )"),
        ("v4", "rspcev", "v3", "|- ( ( X e. ZZ /\\ "
         f"P || ( ( X ^ 2 ) + 1 ) ) -> {EP} )"),
        ("e", "syl2anc", "x d v4"),
        ("si", "lgssqm1b", "", f"|- ( P e. Prime -> ( {EP} <-> "
         "( P mod 4 ) =/= 3 ) )"),
        ("s", "syl", "p si"),
        ("qed", "mpbid", "e s"),
    ],
    ["$d x P $.", "$d x X $."],
)

E2 = "E. x e. ZZ P || ( ( x ^ 2 ) - 2 )"

lgssq2b = thm(
    "lgssq2b", "ZMod.exists__sq__eq__two__iff", MQR,
    "The number ` 2 ` is a square modulo an odd prime ` P ` if and only if "
    "` P ` is ` 1 ` or ` 7 ` modulo ` 8 ` .  Compare ~ 2lgs .",
    f"|- ( {OP} -> ( {E2} <-> ( P mod 8 ) e. {{ 1 , 7 }} ) )",
    [
        ("op", "id", "", f"|- ( {OP} -> {OP} )"),
        ("pp", "eldifi", "", f"|- ( {OP} -> P e. Prime )"),
        ("pn2", "eldifsni", "", f"|- ( {OP} -> P =/= 2 )"),
        ("uzi", "prmuz2", "", "|- ( P e. Prime -> P e. ( ZZ>= ` 2 ) )"),
        ("uz", "syl", "pp uzi"),
    ] + a1("tp", "2prm", OP, "2 e. Prime") + [
        ("dpi", "dvdsprm", "", "|- ( ( P e. ( ZZ>= ` 2 ) /\\ 2 e. Prime ) -> "
         "( P || 2 <-> P = 2 ) )"),
        ("dp", "syl2anc", "uz tp dpi"),
        ("ne", "neneqd", "pn2"),
        ("nd", "mtbird", "ne dp"),
        ("lq", "lgsqr", "", f"|- ( ( 2 e. ZZ /\\ {OP} ) -> "
         f"( ( 2 /L P ) = 1 <-> ( -. P || 2 /\\ {E2} ) ) )"),
    ] + a1("tz", "2z", OP, "2 e. ZZ") + [
        ("lq1", "syl2anc", "tz op lq"),
        ("ba", "biantrurd", "nd", f"|- ( {OP} -> ( {E2} <-> "
         f"( -. P || 2 /\\ {E2} ) ) )"),
        ("e1", "bitr4d", "lq1 ba"),
        ("tli", "2lgs", "", "|- ( P e. Prime -> ( ( 2 /L P ) = 1 <-> "
         "( P mod 8 ) e. { 1 , 7 } ) )"),
        ("tl", "syl", "pp tli"),
        ("qed", "bitr3d", "e1 tl"),
    ],
    ["$d x P $."],
)

E1 = "E. x e. ZZ P || ( ( x ^ 2 ) - Q )"
EQ = "E. x e. ZZ Q || ( ( x ^ 2 ) - P )"
OQ = "Q e. ( Prime \\ { 2 } )"


def sqr(t, ctx, a, p, az, pq, nd):
    """Steps for ` ( ctx -> ( ( a /L p ) = 1 <-> E. x e. ZZ p || .. ) ) ` from
    steps ` az ` for ` a e. ZZ ` , ` pq ` for ` p ` an odd prime and ` nd ` for
    ` -. p || a ` ."""
    e = f"E. x e. ZZ {p} || ( ( x ^ 2 ) - {a} )"
    return [
        (t + "i", "lgsqr", "", f"|- ( ( {a} e. ZZ /\\ {p} e. ( Prime \\ "
         f"{{ 2 }} ) ) -> ( ( {a} /L {p} ) = 1 <-> ( -. {p} || {a} /\\ "
         f"{e} ) ) )"),
        (t + "1", "syl2anc", f"{az} {pq} {t}i"),
        (t + "b", "biantrurd", nd, f"|- ( {ctx} -> ( {e} <-> "
         f"( -. {p} || {a} /\\ {e} ) ) )"),
        (t, "bitr4d", f"{t}1 {t}b"),
    ]


def ndp(t, ctx, p, q, pp, qp, ne):
    """Steps for ` ( ctx -> -. p || q ) ` for distinct primes."""
    return [
        (t + "ui", "prmuz2", "", f"|- ( {p} e. Prime -> "
         f"{p} e. ( ZZ>= ` 2 ) )"),
        (t + "u", "syl", f"{pp} {t}ui"),
        (t + "di", "dvdsprm", "", f"|- ( ( {p} e. ( ZZ>= ` 2 ) /\\ "
         f"{q} e. Prime ) -> ( {p} || {q} <-> {p} = {q} ) )"),
        (t + "d", "syl2anc", f"{t}u {qp} {t}di"),
        (t + "n", "neneqd", ne),
        (t, "mtbird", f"{t}n {t}d"),
    ]


def oddp(t, ctx, v, vp, vo):
    """Steps for ` ( ctx -> v e. ( Prime \\ { 2 } ) ) ` from ` vp ` for
    ` v e. Prime ` and ` vo ` for ` -. 2 || v ` ."""
    return [
        (t + "t", "iddvds", "", "|- ( 2 e. ZZ -> 2 || 2 )"),
        (t + "z", "2z", ""),
        (t + "tt", "ax-mp", f"{t}z {t}t"),
        (t + "b", "breq2", "", f"|- ( {v} = 2 -> ( 2 || {v} <-> "
         "2 || 2 ) )"),
        (t + "c", "mpbiri", f"{t}tt {t}b"),
        (t + "c1", "a1i", f"{t}c", f"|- ( {ctx} -> ( {v} = 2 -> "
         f"2 || {v} ) )"),
        (t + "n", "mtod", f"{vo} {t}c1"),
        (t + "ne", "neqned", f"{t}n"),
        (t + "j", "jca", f"{vp} {t}ne"),
        (t + "es", "eldifsn", "", f"|- ( {v} e. ( Prime \\ {{ 2 }} ) <-> "
         f"( {v} e. Prime /\\ {v} =/= 2 ) )"),
        (t, "sylibr", f"{t}j {t}es"),
    ]


G41 = f"( ( P e. Prime /\\ ( P mod 4 ) = 1 ) /\\ {OQ} )"
N41 = f"( {G41} /\\ P =/= Q )"

lgssqprm1 = thm(
    "lgssqprm1", "ZMod.exists__sq__eq__prime__iff__of__mod__four__eq__one",
    MQR,
    "If ` P ` is a prime that is ` 1 ` modulo ` 4 ` and ` Q ` is an odd "
    "prime, then ` Q ` is a square modulo ` P ` if and only if ` P ` is a "
    "square modulo ` Q ` .  Compare ~ lgsquad1mod4 .",
    f"|- ( {G41} -> ( {E1} <-> {EQ} ) )",
    [
        ("y1", "id", "", "|- ( P = Q -> P = Q )"),
        ("y2", "eqcomd", "y1"),
        ("y3", "oveq2d", "y2", "|- ( P = Q -> ( ( x ^ 2 ) - Q ) = "
         "( ( x ^ 2 ) - P ) )"),
        ("y4", "breq12d", "y1 y3", "|- ( P = Q -> ( P || ( ( x ^ 2 ) - Q ) "
         "<-> Q || ( ( x ^ 2 ) - P ) ) )"),
        ("y5", "rexbidv", "y4", f"|- ( P = Q -> ( {E1} <-> {EQ} ) )"),
        ("y6", "a1i", "y5", f"|- ( {G41} -> ( P = Q -> ( {E1} <-> "
         f"{EQ} ) ) )"),
        ("pp", "simplll", "", f"|- ( {N41} -> P e. Prime )"),
        ("p4", "simpllr", "", f"|- ( {N41} -> ( P mod 4 ) = 1 )"),
        ("q", "simplr", "", f"|- ( {N41} -> {OQ} )"),
        ("ne", "simpr", "", f"|- ( {N41} -> P =/= Q )"),
        ("qpi", "eldifi", "", f"|- ( {OQ} -> Q e. Prime )"),
        ("qp", "syl", "q qpi"),
        ("pzi", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pz", "syl", "pp pzi"),
        ("qzi", "prmz", "", "|- ( Q e. Prime -> Q e. ZZ )"),
        ("qz", "syl", "qp qzi"),
        ("pni", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "pp pni"),
        ("qni", "prmnn", "", "|- ( Q e. Prime -> Q e. NN )"),
        ("qn", "syl", "qp qni"),
        ("qoi", "oddn2prm", "", f"|- ( {OQ} -> -. 2 || Q )"),
        ("qo", "syl", "q qoi"),
    ] + m4dvds("a", N41, "P", "pz", 1) + [
        ("ad", "mpbid", "p4 a"),
    ] + oddv("o", N41, "P", "pz", "ad", 1) + oddp("op", N41, "P", "pp", "o")
    + ndp("npq", N41, "P", "Q", "pp", "qp", "ne") + [
        ("en", "necomd", "ne"),
    ] + ndp("nqp", N41, "Q", "P", "qp", "pp", "en")
    + sqr("e1", N41, "Q", "P", "qz", "op", "npq")
    + sqr("e2", N41, "P", "Q", "pz", "q", "nqp") + [
        ("rqi", "lgsquad1mod4", "", "|- ( ( ( P e. NN /\\ ( P mod 4 ) = 1 ) "
         "/\\ ( Q e. NN /\\ -. 2 || Q ) ) -> ( P /L Q ) = ( Q /L P ) )"),
        ("rq", "syl22anc", "pn p4 qn qo rqi"),
        ("e3", "eqeq1d", "rq", f"|- ( {N41} -> ( ( P /L Q ) = 1 <-> "
         "( Q /L P ) = 1 ) )"),
        ("nq", "3bitr3rd", "e3 e2 e1"),
        ("nq1", "ex", "nq"),
        ("qed", "pm2.61dne", "y6 nq1"),
    ],
    ["$d x P $.", "$d x Q $."],
)

G43 = ("( ( P e. Prime /\\ ( P mod 4 ) = 3 ) /\\ "
       "( Q e. Prime /\\ ( Q mod 4 ) = 3 ) /\\ P =/= Q )")
PQ = "( P /L Q )"

lgssqprm3 = thm(
    "lgssqprm3", "ZMod.exists__sq__eq__prime__iff__of__mod__four__eq__three",
    MQR,
    "If ` P ` and ` Q ` are distinct primes that are both ` 3 ` modulo "
    "` 4 ` , then ` Q ` is a square modulo ` P ` if and only if ` P ` is not "
    "a square modulo ` Q ` .  Compare ~ lgsquad3mod4 .",
    f"|- ( {G43} -> ( {E1} <-> -. {EQ} ) )",
    [
        ("pp", "simp1l", "", f"|- ( {G43} -> P e. Prime )"),
        ("p4", "simp1r", "", f"|- ( {G43} -> ( P mod 4 ) = 3 )"),
        ("qp", "simp2l", "", f"|- ( {G43} -> Q e. Prime )"),
        ("q4", "simp2r", "", f"|- ( {G43} -> ( Q mod 4 ) = 3 )"),
        ("ne", "simp3", "", f"|- ( {G43} -> P =/= Q )"),
        ("pzi", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pz", "syl", "pp pzi"),
        ("qzi", "prmz", "", "|- ( Q e. Prime -> Q e. ZZ )"),
        ("qz", "syl", "qp qzi"),
        ("pni", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "pp pni"),
        ("qni", "prmnn", "", "|- ( Q e. Prime -> Q e. NN )"),
        ("qn", "syl", "qp qni"),
    ] + m4dvds("a", G43, "P", "pz", 3) + [
        ("ad", "mpbid", "p4 a"),
    ] + oddv("o", G43, "P", "pz", "ad", 3) + oddp("op", G43, "P", "pp", "o")
    + m4dvds("b", G43, "Q", "qz", 3) + [
        ("bd", "mpbid", "q4 b"),
    ] + oddv("u", G43, "Q", "qz", "bd", 3) + oddp("oq", G43, "Q", "qp", "u")
    + ndp("npq", G43, "P", "Q", "pp", "qp", "ne")
    + sqr("e1", G43, "Q", "P", "qz", "op", "npq") + [
        ("e2i", "lgsm1nsq", "", f"|- ( ( P e. ZZ /\\ {OQ} ) -> "
         f"( {PQ} = -u 1 <-> -. {EQ} ) )"),
        ("e2", "syl2anc", "pz oq e2i"),
        ("rqi", "lgsquad3mod4", "", "|- ( ( ( Q e. NN /\\ ( Q mod 4 ) = 3 ) "
         "/\\ ( P e. NN /\\ ( P mod 4 ) = 3 ) ) -> ( Q /L P ) = "
         f"-u {PQ} )"),
        ("rq", "syl22anc", "qn q4 pn p4 rqi"),
        ("e3", "eqeq1d", "rq", f"|- ( {G43} -> ( ( Q /L P ) = 1 <-> "
         f"-u {PQ} = 1 ) )"),
        ("ci", "lgscl", "", f"|- ( ( P e. ZZ /\\ Q e. ZZ ) -> {PQ} e. ZZ )"),
        ("c", "syl2anc", "pz qz ci"),
        ("cc", "zcnd", "c"),
        ("oc", "1cnd", "", f"|- ( {G43} -> 1 e. CC )"),
        ("e4i", "negcon1", "", f"|- ( ( {PQ} e. CC /\\ 1 e. CC ) -> "
         f"( -u {PQ} = 1 <-> -u 1 = {PQ} ) )"),
        ("e4", "syl2anc", "cc oc e4i"),
        ("e5", "eqcom", "", f"|- ( -u 1 = {PQ} <-> {PQ} = -u 1 )"),
        ("c1", "bitrd", "e3 e4"),
        ("c2", "bitrdi", "c1 e5"),
        ("c3", "bitrd", "c2 e2"),
        ("qed", "bitr3d", "e1 c3"),
    ],
    ["$d x P $.", "$d x Q $."],
)

ALL = [lgsquad1mod4, lgsquad3mod4, lgsm1nsq, lgssqm1b, lgssqm1, lgssq2b,
       lgssqprm1, lgssqprm3]
