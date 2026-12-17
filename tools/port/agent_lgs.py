"""Legendre, Jacobi and Kronecker symbol: values, powers, nonsquares (Mathlib
legendreSym, jacobiSym)."""
AUTHOR = "opus"
MLB = "Mathlib.NumberTheory.LegendreSymbol.Basic"
MJS = "Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol"


def thm(label, lean, module, text, concl, steps, dv=None):
    """Packs one closed theorem."""
    out = dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


def render(t, v):
    """Renders a term tree, putting ` v ` for the induction variable."""
    if t == "#":
        return v
    if isinstance(t, str):
        return t
    return f"( {render(t[0], v)} {t[1]} {render(t[2], v)} )"


def has(t):
    """Tells whether a term tree contains the induction variable."""
    if t == "#":
        return True
    if isinstance(t, str):
        return False
    return has(t[0]) or has(t[2])


def eqsteps(tag, t, v):
    """Steps proving ` ( x = v -> t(x) = t(v) ) ` for a term with ` x ` ."""
    hyp = f"x = {v}"
    if t == "#":
        return [(tag, "id", "", f"|- ( {hyp} -> {hyp} )")]
    a, op, b = t
    if has(a) and has(b):
        steps = eqsteps(tag + "l", a, v) + eqsteps(tag + "r", b, v)
        return steps + [(tag, "oveq12d", f"{tag}l {tag}r", f"|- ( {hyp} -> "
                         f"{render(t, 'x')} = {render(t, v)} )")]
    if has(a):
        return eqsteps(tag + "l", a, v) + [
            (tag, "oveq1d", tag + "l", f"|- ( {hyp} -> "
             f"{render(t, 'x')} = {render(t, v)} )")]
    return eqsteps(tag + "r", b, v) + [
        (tag, "oveq2d", tag + "r", f"|- ( {hyp} -> "
         f"{render(t, 'x')} = {render(t, v)} )")]


def subst(tag, lhs, rhs, v):
    """Steps proving the substitution hypothesis of ` nn0indd ` ."""
    return eqsteps(tag + "a", lhs, v) + eqsteps(tag + "b", rhs, v) + [
        (tag, "eqeq12d", f"{tag}a {tag}b")]


def induct(lhs, rhs, var, base, step):
    """Steps of an induction on ` NN0 ` with ` nn0indd ` , ending in ` ind ` ."""
    return (
        subst("h0", lhs, rhs, "0") + subst("hy", lhs, rhs, "y")
        + subst("h1", lhs, rhs, "( y + 1 )") + subst("hn", lhs, rhs, var)
        + base + step
        + [("ind", "nn0indd", "h0 hy h1 hn base step")]
    )


def dvs(*names):
    """Distinct variable lines for the induction variables ` x ` and ` y ` ."""
    return [f"$d x y {n} $." for n in names]


X = "( A /L N )"
G1 = "( A e. ZZ /\\ N e. ZZ /\\ ( A gcd N ) = 1 )"

lgspm1 = thm(
    "lgspm1", "jacobiSym.eq__one__or__neg__one", MJS,
    "The Legendre symbol of coprime integers is ` 1 ` or ` -u 1 ` .  "
    "Compare ~ lgscl1 and ~ lgsne0 .",
    f"|- ( {G1} -> ( {X} = 1 \\/ {X} = -u 1 ) )",
    [
        ("a", "simp1", "", f"|- ( {G1} -> A e. ZZ )"),
        ("n", "simp2", "", f"|- ( {G1} -> N e. ZZ )"),
        ("g", "simp3", "", f"|- ( {G1} -> ( A gcd N ) = 1 )"),
        ("c", "lgscl1", "", f"|- ( ( A e. ZZ /\\ N e. ZZ ) -> "
         f"{X} e. {{ -u 1 , 0 , 1 }} )"),
        ("c1", "syl2anc", "a n c"),
        ("t", "eltpi", "", f"|- ( {X} e. {{ -u 1 , 0 , 1 }} -> "
         f"( {X} = -u 1 \\/ {X} = 0 \\/ {X} = 1 ) )"),
        ("t1", "syl", "c1 t"),
        ("e", "lgsne0", "", f"|- ( ( A e. ZZ /\\ N e. ZZ ) -> "
         f"( {X} =/= 0 <-> ( A gcd N ) = 1 ) )"),
        ("e1", "syl2anc", "a n e"),
        ("e2", "mpbird", "g e1"),
        ("e3", "neneqd", "e2"),
        ("o", "3orel2", "", f"|- ( -. {X} = 0 -> ( ( {X} = -u 1 \\/ "
         f"{X} = 0 \\/ {X} = 1 ) -> ( {X} = -u 1 \\/ {X} = 1 ) ) )"),
        ("o1", "sylc", "e3 t1 o"),
        ("qed", "orcomd", "o1"),
    ],
)

P = "( A /L P )"
G2 = "( A e. ZZ /\\ P e. Prime /\\ -. P || A )"
prm2 = [
    ("a", "simp1", "", f"|- ( {G2} -> A e. ZZ )"),
    ("p", "simp2", "", f"|- ( {G2} -> P e. Prime )"),
    ("d", "simp3", "", f"|- ( {G2} -> -. P || A )"),
    ("pz", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
    ("p1", "syl", "p pz"),
    ("cp", "coprm", "", "|- ( ( P e. Prime /\\ A e. ZZ ) -> "
     "( -. P || A <-> ( P gcd A ) = 1 ) )"),
    ("cp1", "syl2anc", "p a cp"),
    ("cp2", "mpbid", "d cp1"),
    ("gc", "gcdcom", "", "|- ( ( P e. ZZ /\\ A e. ZZ ) -> "
     "( P gcd A ) = ( A gcd P ) )"),
    ("gc1", "syl2anc", "p1 a gc"),
    ("gc2", "eqtr3d", "gc1 cp2"),
]

lgsprmpm1 = thm(
    "lgsprmpm1", "legendreSym.eq__one__or__neg__one", MLB,
    "The Legendre symbol of an integer not divisible by a prime is ` 1 ` or "
    "` -u 1 ` .  Compare ~ lgspm1 .",
    f"|- ( {G2} -> ( {P} = 1 \\/ {P} = -u 1 ) )",
    prm2 + [
        ("qi", "lgspm1", "", "|- ( ( A e. ZZ /\\ P e. ZZ /\\ "
         f"( A gcd P ) = 1 ) -> ( {P} = 1 \\/ {P} = -u 1 ) )"),
        ("qed", "syl3anc", "a p1 gc2 qi"),
    ],
)

lgsprmm1b = thm(
    "lgsprmm1b", "legendreSym.eq__neg__one__iff__not__one", MLB,
    "The Legendre symbol of an integer not divisible by a prime is ` -u 1 ` "
    "if and only if it is not ` 1 ` .  Compare ~ lgsprmpm1 .",
    f"|- ( {G2} -> ( {P} = -u 1 <-> {P} =/= 1 ) )",
    [
        ("o", "lgsprmpm1", "", f"|- ( {G2} -> ( {P} = 1 \\/ {P} = -u 1 ) )"),
        ("o1", "ord", "o", f"|- ( {G2} -> ( -. {P} = 1 -> {P} = -u 1 ) )"),
        ("nq", "df-ne", "", f"|- ( {P} =/= 1 <-> -. {P} = 1 )"),
        ("b", "biimtrid", "nq o1",
         f"|- ( {G2} -> ( {P} =/= 1 -> {P} = -u 1 ) )"),
        ("r1", "neg1rr", ""),
        ("r2", "0re", ""),
        ("r3", "1re", ""),
        ("l1", "neg1lt0", ""),
        ("l2", "0lt1", ""),
        ("l3", "lttri", "r1 r2 r3",
         "|- ( ( -u 1 < 0 /\\ 0 < 1 ) -> -u 1 < 1 )"),
        ("l4", "mp2an", "l1 l2 l3"),
        ("l5", "ltneii", "r1 l4", "|- -u 1 =/= 1"),
        ("f", "neeq1", "", f"|- ( {P} = -u 1 -> ( {P} =/= 1 <-> "
         "-u 1 =/= 1 ) )"),
        ("f1", "mpbiri", "l5 f"),
        ("f2", "a1i", "f1", f"|- ( {G2} -> ( {P} = -u 1 -> {P} =/= 1 ) )"),
        ("qed", "impbid", "f2 b"),
    ],
)

lgssq1 = thm(
    "lgssq1", "jacobiSym.sq__one", MJS,
    "The square of the Legendre symbol of coprime integers is ` 1 ` .  "
    "Compare ~ lgssq , which squares the upper argument instead.",
    f"|- ( {G1} -> ( {X} ^ 2 ) = 1 )",
    [
        ("a", "simp1", "", f"|- ( {G1} -> A e. ZZ )"),
        ("n", "simp2", "", f"|- ( {G1} -> N e. ZZ )"),
        ("g", "simp3", "", f"|- ( {G1} -> ( A gcd N ) = 1 )"),
        ("e", "lgsabs1", "", f"|- ( ( A e. ZZ /\\ N e. ZZ ) -> "
         f"( ( abs ` {X} ) = 1 <-> ( A gcd N ) = 1 ) )"),
        ("e1", "syl2anc", "a n e"),
        ("e2", "mpbird", "g e1"),
        ("e3", "oveq1d", "e2", f"|- ( {G1} -> ( ( abs ` {X} ) ^ 2 ) = "
         "( 1 ^ 2 ) )"),
        ("c", "lgscl", "", f"|- ( ( A e. ZZ /\\ N e. ZZ ) -> {X} e. ZZ )"),
        ("c1", "syl2anc", "a n c"),
        ("c2", "zred", "c1"),
        ("s", "absresq", "", f"|- ( {X} e. RR -> ( ( abs ` {X} ) ^ 2 ) = "
         f"( {X} ^ 2 ) )"),
        ("s1", "syl", "c2 s"),
        ("s2", "eqtr3d", "s1 e3"),
        ("one", "sq1", ""),
        ("qed", "eqtrdi", "s2 one"),
    ],
)

G0 = "( N e. ZZ /\\ 1 < N )"
Z = "( 0 /L N )"

lgs0lt = thm(
    "0lgs", "jacobiSym.zero__left", MJS,
    "The Legendre symbol of zero over an integer greater than one is zero.  "
    "Compare ~ lgs0 .",
    f"|- ( {G0} -> {Z} = 0 )",
    [
        ("n", "simpl", "", f"|- ( {G0} -> N e. ZZ )"),
        ("lt", "simpr", "", f"|- ( {G0} -> 1 < N )"),
        ("z0", "0z", ""),
        ("z1", "a1i", "z0", f"|- ( {G0} -> 0 e. ZZ )"),
        ("e", "lgsne0", "", f"|- ( ( 0 e. ZZ /\\ N e. ZZ ) -> "
         f"( {Z} =/= 0 <-> ( 0 gcd N ) = 1 ) )"),
        ("e1", "syl2anc", "z1 n e"),
        ("g", "gcd0id", "", "|- ( N e. ZZ -> ( 0 gcd N ) = ( abs ` N ) )"),
        ("g1", "syl", "n g"),
        ("nr", "zred", "n"),
        ("o", "1red", "", f"|- ( {G0} -> 1 e. RR )"),
        ("o1", "0red", "", f"|- ( {G0} -> 0 e. RR )"),
        ("le", "ltled", "o nr lt"),
        ("l0", "0le1", ""),
        ("l1", "a1i", "l0", f"|- ( {G0} -> 0 <_ 1 )"),
        ("l2", "letrd", "o1 o nr l1 le"),
        ("ab", "absidd", "nr l2"),
        ("g2", "eqtrd", "g1 ab"),
        ("g3", "eqeq1d", "g2", f"|- ( {G0} -> ( ( 0 gcd N ) = 1 <-> "
         "N = 1 ) )"),
        ("ne", "gtned", "o lt", f"|- ( {G0} -> N =/= 1 )"),
        ("ne1", "neneqd", "ne"),
        ("m1", "mtbird", "ne1 g3"),
        ("m2", "mtbird", "m1 e1"),
        ("nn", "nne", "", f"|- ( -. {Z} =/= 0 <-> {Z} = 0 )"),
        ("qed", "sylib", "m2 nn"),
    ],
)

lgs0prm = thm(
    "0lgsprm", "legendreSym.at__zero", MLB,
    "The Legendre symbol of zero over a prime is zero.  Compare ~ 0lgs .",
    "|- ( P e. Prime -> ( 0 /L P ) = 0 )",
    [
        ("z", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("g", "prmgt1", "", "|- ( P e. Prime -> 1 < P )"),
        ("i", "0lgs", "", "|- ( ( P e. ZZ /\\ 1 < P ) -> ( 0 /L P ) = 0 )"),
        ("qed", "syl2anc", "z g i"),
    ],
)

# Symbol of a power in the upper argument.
PL = "( A e. ZZ /\\ N e. NN0 )"
CL = f"( ( {PL} /\\ y e. NN0 ) /\\ ( ( A ^ y ) /L N ) = ( {X} ^ y ) )"
LL = (("A", "^", "#"), "/L", "N")
RL = (X, "^", "#")
lbase = [
    ("ba", "simpl", "", f"|- ( {PL} -> A e. ZZ )"),
    ("bn", "simpr", "", f"|- ( {PL} -> N e. NN0 )"),
    ("bnz", "nn0zd", "bn"),
    ("bac", "zcnd", "ba"),
    ("b1", "exp0d", "bac", f"|- ( {PL} -> ( A ^ 0 ) = 1 )"),
    ("b2", "oveq1d", "b1", f"|- ( {PL} -> ( ( A ^ 0 ) /L N ) = "
     "( 1 /L N ) )"),
    ("b3i", "1lgs", "", "|- ( N e. ZZ -> ( 1 /L N ) = 1 )"),
    ("b3", "syl", "bnz b3i"),
    ("bc", "lgscl", "", f"|- ( ( A e. ZZ /\\ N e. ZZ ) -> {X} e. ZZ )"),
    ("bc1", "syl2anc", "ba bnz bc"),
    ("bc2", "zcnd", "bc1"),
    ("b4", "exp0d", "bc2", f"|- ( {PL} -> ( {X} ^ 0 ) = 1 )"),
    ("b5", "eqtrd", "b2 b3"),
    ("base", "eqtr4d", "b5 b4"),
]
lstep = [
    ("sp", "simpll", "", f"|- ( {CL} -> {PL} )"),
    ("sa", "syl", "sp ba"),
    ("sn", "syl", "sp bn"),
    ("sac", "syl", "sp bac"),
    ("sc", "syl", "sp bc2"),
    ("sy", "simplr", "", f"|- ( {CL} -> y e. NN0 )"),
    ("st", "simpr", "", f"|- ( {CL} -> ( ( A ^ y ) /L N ) = "
     f"( {X} ^ y ) )"),
    ("s1", "expp1d", "sac sy", f"|- ( {CL} -> ( A ^ ( y + 1 ) ) = "
     "( ( A ^ y ) x. A ) )"),
    ("s2", "oveq1d", "s1", f"|- ( {CL} -> ( ( A ^ ( y + 1 ) ) /L N ) = "
     "( ( ( A ^ y ) x. A ) /L N ) )"),
    ("sz", "zexpcl", "", "|- ( ( A e. ZZ /\\ y e. NN0 ) -> "
     "( A ^ y ) e. ZZ )"),
    ("sz1", "syl2anc", "sa sy sz"),
    ("sd", "lgsdirnn0", "", "|- ( ( ( A ^ y ) e. ZZ /\\ A e. ZZ /\\ "
     "N e. NN0 ) -> ( ( ( A ^ y ) x. A ) /L N ) = "
     f"( ( ( A ^ y ) /L N ) x. {X} ) )"),
    ("sd1", "syl3anc", "sz1 sa sn sd"),
    ("s3", "oveq1d", "st", f"|- ( {CL} -> ( ( ( A ^ y ) /L N ) x. {X} ) = "
     f"( ( {X} ^ y ) x. {X} ) )"),
    ("s4", "expp1d", "sc sy", f"|- ( {CL} -> ( {X} ^ ( y + 1 ) ) = "
     f"( ( {X} ^ y ) x. {X} ) )"),
    ("s5", "3eqtrd", "s2 sd1 s3"),
    ("step", "eqtr4d", "s5 s4"),
]

lgsexpl = thm(
    "lgsexpl", "jacobiSym.pow__left", MJS,
    "The Legendre symbol of a power is the power of the Legendre symbol, for "
    "a nonnegative lower argument.  The proof is by induction, see "
    "~ nn0indd .  Compare ~ lgsdirnn0 .",
    f"|- ( ( A e. ZZ /\\ N e. NN0 /\\ K e. NN0 ) -> "
    f"( ( A ^ K ) /L N ) = ( {X} ^ K ) )",
    induct(LL, RL, "K", lbase, lstep) + [
        ("qed", "3impa", "ind"),
    ],
    dvs("A", "N", "K"),
)

# Symbol over a power in the lower argument.
PR = "( A e. ZZ /\\ N e. ZZ /\\ N =/= 0 )"
CR = f"( ( {PR} /\\ y e. NN0 ) /\\ ( A /L ( N ^ y ) ) = ( {X} ^ y ) )"
LR = ("A", "/L", ("N", "^", "#"))
rbase = [
    ("ba", "simp1", "", f"|- ( {PR} -> A e. ZZ )"),
    ("bn", "simp2", "", f"|- ( {PR} -> N e. ZZ )"),
    ("bn0", "simp3", "", f"|- ( {PR} -> N =/= 0 )"),
    ("bnc", "zcnd", "bn"),
    ("b1", "exp0d", "bnc", f"|- ( {PR} -> ( N ^ 0 ) = 1 )"),
    ("b2", "oveq2d", "b1", f"|- ( {PR} -> ( A /L ( N ^ 0 ) ) = "
     "( A /L 1 ) )"),
    ("b3i", "lgs1", "", "|- ( A e. ZZ -> ( A /L 1 ) = 1 )"),
    ("b3", "syl", "ba b3i"),
    ("bc", "lgscl", "", f"|- ( ( A e. ZZ /\\ N e. ZZ ) -> {X} e. ZZ )"),
    ("bc1", "syl2anc", "ba bn bc"),
    ("bc2", "zcnd", "bc1"),
    ("b4", "exp0d", "bc2", f"|- ( {PR} -> ( {X} ^ 0 ) = 1 )"),
    ("b5", "eqtrd", "b2 b3"),
    ("base", "eqtr4d", "b5 b4"),
]
rstep = [
    ("sp", "simpll", "", f"|- ( {CR} -> {PR} )"),
    ("sa", "syl", "sp ba"),
    ("sn", "syl", "sp bn"),
    ("sn0", "syl", "sp bn0"),
    ("snc", "syl", "sp bnc"),
    ("sc", "syl", "sp bc2"),
    ("sy", "simplr", "", f"|- ( {CR} -> y e. NN0 )"),
    ("st", "simpr", "", f"|- ( {CR} -> ( A /L ( N ^ y ) ) = "
     f"( {X} ^ y ) )"),
    ("s1", "expp1d", "snc sy", f"|- ( {CR} -> ( N ^ ( y + 1 ) ) = "
     "( ( N ^ y ) x. N ) )"),
    ("s2", "oveq2d", "s1", f"|- ( {CR} -> ( A /L ( N ^ ( y + 1 ) ) ) = "
     "( A /L ( ( N ^ y ) x. N ) ) )"),
    ("sz", "zexpcl", "", "|- ( ( N e. ZZ /\\ y e. NN0 ) -> "
     "( N ^ y ) e. ZZ )"),
    ("sz1", "syl2anc", "sn sy sz"),
    ("syz", "nn0zd", "sy"),
    ("se", "expne0d", "snc sn0 syz", f"|- ( {CR} -> ( N ^ y ) =/= 0 )"),
    ("sd", "lgsdi", "", "|- ( ( ( A e. ZZ /\\ ( N ^ y ) e. ZZ /\\ "
     "N e. ZZ ) /\\ ( ( N ^ y ) =/= 0 /\\ N =/= 0 ) ) -> "
     f"( A /L ( ( N ^ y ) x. N ) ) = ( ( A /L ( N ^ y ) ) x. {X} ) )"),
    ("sd1", "syl32anc", "sa sz1 sn se sn0 sd"),
    ("s3", "oveq1d", "st", f"|- ( {CR} -> ( ( A /L ( N ^ y ) ) x. {X} ) = "
     f"( ( {X} ^ y ) x. {X} ) )"),
    ("s4", "expp1d", "sc sy", f"|- ( {CR} -> ( {X} ^ ( y + 1 ) ) = "
     f"( ( {X} ^ y ) x. {X} ) )"),
    ("s5", "3eqtrd", "s2 sd1 s3"),
    ("step", "eqtr4d", "s5 s4"),
]

lgsexpr = thm(
    "lgsexpr", "jacobiSym.pow__right", MJS,
    "The Legendre symbol over a power is the power of the Legendre symbol, "
    "for a nonzero lower argument.  The proof is by induction, see "
    "~ nn0indd .  Compare ~ lgsdi .",
    f"|- ( ( {PR} /\\ K e. NN0 ) -> ( A /L ( N ^ K ) ) = ( {X} ^ K ) )",
    induct(LR, RL, "K", rbase, rstep),
    dvs("A", "N", "K"),
)

X2 = "( X ^ 2 )"
AY = "( A x. ( Y ^ 2 ) )"
XP = "( X /L P )"
YP = "( Y /L P )"
H4 = (f"( ( A e. ZZ /\\ P e. ( Prime \\ {{ 2 }} ) /\\ {P} = -u 1 ) /\\ "
      f"( X e. ZZ /\\ Y e. ZZ /\\ P || ( {X2} - {AY} ) ) )")
C4 = f"( {H4} /\\ -. P || Y )"

lgsm1dvds = thm(
    "lgsm1dvds", "legendreSym.prime__dvd__of__eq__neg__one", MLB,
    "If the Legendre symbol of ` A ` over an odd prime ` P ` is ` -u 1 ` and "
    "` P ` divides ` ( ( X ^ 2 ) - ( A x. ( Y ^ 2 ) ) ) ` , then ` P ` "
    "divides both ` X ` and ` Y ` .  Mathlib also allows ` P = 2 ` .",
    f"|- ( {H4} -> ( P || X /\\ P || Y ) )",
    [
        ("a", "simpl1", "", f"|- ( {H4} -> A e. ZZ )"),
        ("p", "simpl2", "", f"|- ( {H4} -> P e. ( Prime \\ {{ 2 }} ) )"),
        ("h", "simpl3", "", f"|- ( {H4} -> {P} = -u 1 )"),
        ("x", "simpr1", "", f"|- ( {H4} -> X e. ZZ )"),
        ("y", "simpr2", "", f"|- ( {H4} -> Y e. ZZ )"),
        ("d", "simpr3", "", f"|- ( {H4} -> P || ( {X2} - {AY} ) )"),
        ("pp", "eldifi", "", "|- ( P e. ( Prime \\ { 2 } ) -> P e. Prime )"),
        ("pp1", "syl", "p pp"),
        ("pn", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn1", "syl", "pp1 pn"),
        ("pn0", "nnnn0d", "pn1"),
        ("pz", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pz1", "syl", "pp1 pz"),
        ("od", "oddn2prm", "", "|- ( P e. ( Prime \\ { 2 } ) -> -. 2 || P )"),
        ("od1", "syl", "p od"),
        ("pj", "jca", "pn1 od1"),
        ("x2i", "zsqcl", "", f"|- ( X e. ZZ -> {X2} e. ZZ )"),
        ("x2", "syl", "x x2i"),
        ("y2i", "zsqcl", "", "|- ( Y e. ZZ -> ( Y ^ 2 ) e. ZZ )"),
        ("y2", "syl", "y y2i"),
        ("ay", "zmulcld", "a y2"),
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
        ("two1", "a1i", "two", f"|- ( {H4} -> 2 e. NN0 )"),
        ("l", "lgsexpl", "", f"|- ( ( X e. ZZ /\\ P e. NN0 /\\ 2 e. NN0 ) "
         f"-> ( {X2} /L P ) = ( {XP} ^ 2 ) )"),
        ("l1", "syl3anc", "x pn0 two1 l"),
        ("r", "lgsdirprm", "", f"|- ( ( A e. ZZ /\\ ( Y ^ 2 ) e. ZZ /\\ "
         f"P e. Prime ) -> ( {AY} /L P ) = ( {P} x. ( ( Y ^ 2 ) /L P ) ) )"),
        ("r1", "syl3anc", "a y2 pp1 r"),
        ("rr", "lgsexpl", "", f"|- ( ( Y e. ZZ /\\ P e. NN0 /\\ 2 e. NN0 ) "
         f"-> ( ( Y ^ 2 ) /L P ) = ( {YP} ^ 2 ) )"),
        ("rr1", "syl3anc", "y pn0 two1 rr"),
        ("e1", "eqtr3d", "l1 q2"),
        ("e2", "eqtrd", "e1 r1"),
        ("e3", "oveq2d", "rr1", f"|- ( {H4} -> ( {P} x. ( ( Y ^ 2 ) /L P ) ) "
         f"= ( {P} x. ( {YP} ^ 2 ) ) )"),
        ("e4", "oveq1d", "h", f"|- ( {H4} -> ( {P} x. ( {YP} ^ 2 ) ) = "
         f"( -u 1 x. ( {YP} ^ 2 ) ) )"),
        ("e5", "3eqtrd", "e2 e3 e4"),
        ("ce5", "adantr", "e5", f"|- ( {C4} -> ( {XP} ^ 2 ) = "
         f"( -u 1 x. ( {YP} ^ 2 ) ) )"),
        ("cn", "simpr", "", f"|- ( {C4} -> -. P || Y )"),
        ("cy", "adantr", "y", f"|- ( {C4} -> Y e. ZZ )"),
        ("cp", "adantr", "pp1", f"|- ( {C4} -> P e. Prime )"),
        ("cpz", "adantr", "pz1", f"|- ( {C4} -> P e. ZZ )"),
        ("cg", "coprm", "", "|- ( ( P e. Prime /\\ Y e. ZZ ) -> "
         "( -. P || Y <-> ( P gcd Y ) = 1 ) )"),
        ("cg1", "syl2anc", "cp cy cg"),
        ("cg2", "mpbid", "cn cg1"),
        ("cgc", "gcdcom", "", "|- ( ( P e. ZZ /\\ Y e. ZZ ) -> "
         "( P gcd Y ) = ( Y gcd P ) )"),
        ("cgc1", "syl2anc", "cpz cy cgc"),
        ("cg3", "eqtr3d", "cgc1 cg2"),
        ("cs", "lgssq1", "", "|- ( ( Y e. ZZ /\\ P e. ZZ /\\ "
         f"( Y gcd P ) = 1 ) -> ( {YP} ^ 2 ) = 1 )"),
        ("cs1", "syl3anc", "cy cpz cg3 cs"),
        ("cs2", "oveq2d", "cs1", f"|- ( {C4} -> ( -u 1 x. ( {YP} ^ 2 ) ) "
         "= ( -u 1 x. 1 ) )"),
        ("one", "ax-1cn", ""),
        ("mm", "mulm1", "", "|- ( 1 e. CC -> ( -u 1 x. 1 ) = -u 1 )"),
        ("mm1", "ax-mp", "one mm"),
        ("cs3", "eqtrd", "ce5 cs2"),
        ("cs4", "eqtrdi", "cs3 mm1"),
        ("cxz", "adantr", "x", f"|- ( {C4} -> X e. ZZ )"),
        ("cxl", "lgscl", "", f"|- ( ( X e. ZZ /\\ P e. ZZ ) -> {XP} e. ZZ )"),
        ("cxl1", "syl2anc", "cxz cpz cxl"),
        ("cxr", "zred", "cxl1"),
        ("cge", "sqge0d", "cxr"),
        ("cge1", "breqtrd", "cge cs4"),
        ("rm", "neg1rr", ""),
        ("r0", "0re", ""),
        ("lt", "neg1lt0", ""),
        ("nl", "ltnlei", "rm r0", "|- ( -u 1 < 0 <-> -. 0 <_ -u 1 )"),
        ("nl1", "mpbi", "lt nl"),
        ("nl2", "a1i", "nl1", f"|- ( {C4} -> -. 0 <_ -u 1 )"),
        ("pc", "pm2.65da", "cge1 nl2"),
        ("dy", "notnotrd", "pc"),
        ("tn", "2nn", ""),
        ("tn1", "a1i", "tn", f"|- ( {H4} -> 2 e. NN )"),
        ("ey", "prmdvdsexp", "", "|- ( ( P e. Prime /\\ Y e. ZZ /\\ "
         "2 e. NN ) -> ( P || ( Y ^ 2 ) <-> P || Y ) )"),
        ("ey1", "syl3anc", "pp1 y tn1 ey"),
        ("ey2", "mpbird", "dy ey1"),
        ("ea", "dvdsmultr2", "", "|- ( ( P e. ZZ /\\ A e. ZZ /\\ "
         f"( Y ^ 2 ) e. ZZ ) -> ( P || ( Y ^ 2 ) -> P || {AY} ) )"),
        ("ea1", "syl3anc", "pz1 a y2 ea"),
        ("ea2", "mpd", "ey2 ea1"),
        ("es", "dvdssub2", "", f"|- ( ( ( P e. ZZ /\\ {X2} e. ZZ /\\ "
         f"{AY} e. ZZ ) /\\ P || ( {X2} - {AY} ) ) -> ( P || {X2} <-> "
         f"P || {AY} ) )"),
        ("es1", "syl31anc", "pz1 x2 ay d es"),
        ("es2", "mpbird", "ea2 es1"),
        ("ex", "prmdvdsexp", "", "|- ( ( P e. Prime /\\ X e. ZZ /\\ "
         f"2 e. NN ) -> ( P || {X2} <-> P || X ) )"),
        ("ex1", "syl3anc", "pp1 x tn1 ex"),
        ("dx", "mpbid", "es2 ex1"),
        ("qed", "jca", "dx dy"),
    ],
)

ALL = [lgspm1, lgsprmpm1, lgsprmm1b, lgssq1, lgs0lt, lgs0prm, lgsexpl,
       lgsexpr, lgsm1dvds]
