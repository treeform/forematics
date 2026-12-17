"""Parity of integers (Mathlib Even and Odd), round 25.

Squares modulo four, the successor of an even number below another even
number, powers of minus one reduced modulo two, and evenness of the sign,
next to ~ sqoddmod4 and ~ nnevengt1 .  Even is ` 2 || N ` ."""
AUTHOR = "opus"
INTPAR = "Mathlib.Algebra.Ring.Int.Parity"
NATEVEN = "Mathlib.Algebra.Group.Nat.Even"
COMM = "Mathlib.Algebra.Ring.Commute"

Z = "N e. ZZ"
UE = f"( {Z} /\\ 2 || N )"
UO = f"( {Z} /\\ -. 2 || N )"


def thm(label, lean, module, text, hyps, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )


def mod2(u, even):
    """Steps ` m ` giving ` ( N mod 2 ) ` as 0 or 1 under ` u ` ."""
    if even:
        return [
            ("z", "simpl", "", f"|- ( {u} -> {Z} )"),
            ("d", "simpr", "", f"|- ( {u} -> 2 || N )"),
            ("m0", "mod2eq0even", "",
             "|- ( N e. ZZ -> ( ( N mod 2 ) = 0 <-> 2 || N ) )"),
            ("mi", "syl", "z m0"),
            ("m", "mpbird", "d mi"),
        ]
    return [
        ("z", "simpl", "", f"|- ( {u} -> {Z} )"),
        ("d", "simpr", "", f"|- ( {u} -> -. 2 || N )"),
        ("m0", "mod2eq1n2dvds", "",
         "|- ( N e. ZZ -> ( ( N mod 2 ) = 1 <-> -. 2 || N ) )"),
        ("mi", "syl", "z m0"),
        ("m", "mpbird", "d mi"),
    ]


def even_sq():
    """The even case of ~ sqmod4 ."""
    return mod2(UE, True) + [
        ("s0", "dvdssq", "",
         "|- ( ( 2 e. ZZ /\\ N e. ZZ ) -> "
         "( 2 || N <-> ( 2 ^ 2 ) || ( N ^ 2 ) ) )"),
        ("two", "2z", "", "|- 2 e. ZZ"),
        ("twou", "a1i", "two", f"|- ( {UE} -> 2 e. ZZ )"),
        ("si", "syl2anc", "twou z s0"),
        ("s1", "mpbid", "d si"),
        ("sq", "sq2", "", "|- ( 2 ^ 2 ) = 4"),
        ("s2", "breq1i", "sq",
         "|- ( ( 2 ^ 2 ) || ( N ^ 2 ) <-> 4 || ( N ^ 2 ) )"),
        ("s3", "sylib", "s1 s2"),
        ("sz0", "zsqcl", "", "|- ( N e. ZZ -> ( N ^ 2 ) e. ZZ )"),
        ("sz", "syl", "z sz0"),
        ("f", "4nn", "", "|- 4 e. NN"),
        ("fu", "a1i", "f", f"|- ( {UE} -> 4 e. NN )"),
        ("v0", "dvdsval3", "",
         "|- ( ( 4 e. NN /\\ ( N ^ 2 ) e. ZZ ) -> "
         "( 4 || ( N ^ 2 ) <-> ( ( N ^ 2 ) mod 4 ) = 0 ) )"),
        ("vi", "syl2anc", "fu sz v0"),
        ("v", "mpbid", "s3 vi"),
        ("g", "eqtr4d", "v m"),
    ]


def odd_sq():
    """The odd case of ~ sqmod4 ."""
    return mod2(UO, False) + [
        ("v", "sqoddmod4", "", f"|- ( {UO} -> ( ( N ^ 2 ) mod 4 ) = 1 )"),
        ("k", "eqtr4d", "v m"),
    ]


def rename(steps, suffix):
    """Appends ` suffix ` to every step name and to their references."""
    names = {s[0] for s in steps}
    out = []
    for s in steps:
        refs = " ".join(r + suffix if r in names else r for r in s[2].split())
        out.append((s[0] + suffix, s[1], refs) + tuple(s[3:]))
    return out


sqmod4 = thm(
    "sqmod4", "Int.sq__emod__four", INTPAR,
    "The square of an integer modulo four is the integer modulo two.  "
    "Compare ~ sqoddmod4 and ~ sqmod2 .",
    [], f"|- ( {Z} -> ( ( N ^ 2 ) mod 4 ) = ( N mod 2 ) )",
    rename(even_sq(), "e") + rename(odd_sq(), "o") + [
        ("qed", "pm2.61dan", "ge ko"),
    ],
)


def m1(u, even):
    """One case of ~ m1expmod2 ."""
    if even:
        val, ref, base, last = "1", "m1expe", "0", "exp0d"
        e1 = ("e1", "m1expe", "", "|- ( 2 || N -> ( -u 1 ^ N ) = 1 )")
        e = [e1, ("e", "syl", "d e1")]
    else:
        val, ref, base, last = "-u 1", "m1expo", "1", "exp1d"
        e = [("e", "m1expo", "", f"|- ( {u} -> ( -u 1 ^ N ) = -u 1 )")]
    return mod2(u, even) + e + [
        ("o", "oveq2d", "m",
         f"|- ( {u} -> ( -u 1 ^ ( N mod 2 ) ) = ( -u 1 ^ {base} ) )"),
        ("c", "neg1cn", "", "|- -u 1 e. CC"),
        ("cu", "a1i", "c", f"|- ( {u} -> -u 1 e. CC )"),
        ("x", last, "cu"),
        ("k", "eqtrd", "o x"),
        ("g", "eqtr4d", "e k"),
    ]


m1expmod2 = thm(
    "m1expmod2", "neg__one__pow__eq__pow__mod__two", COMM,
    "A power of minus one only depends on the exponent modulo two.  Compare "
    "~ m1expe and ~ m1expo .",
    [], f"|- ( {Z} -> ( -u 1 ^ N ) = ( -u 1 ^ ( N mod 2 ) ) )",
    rename(m1(UE, True), "e") + rename(m1(UO, False), "o") + [
        ("qed", "pm2.61dan", "ge go"),
    ],
)

evenltp1d = thm(
    "evenltp1d", "Nat.add__one__lt__of__even", NATEVEN,
    "If an even integer is less than another even integer, then so is its "
    "successor.  Compare ~ zltp1le and ~ n2dvdsp1 .",
    [
        ("m", "|- ( ph -> M e. ZZ )"),
        ("n", "|- ( ph -> N e. ZZ )"),
        ("dm", "|- ( ph -> 2 || M )"),
        ("dn", "|- ( ph -> 2 || N )"),
        ("lt", "|- ( ph -> M < N )"),
    ],
    "|- ( ph -> ( M + 1 ) < N )",
    [
        ("l0", "zltp1le", "",
         "|- ( ( M e. ZZ /\\ N e. ZZ ) -> ( M < N <-> ( M + 1 ) <_ N ) )"),
        ("li", "syl2anc", "m n l0"),
        ("le", "mpbid", "lt li"),
        ("p0", "n2dvdsp1", "",
         "|- ( M e. ZZ -> ( -. 2 || ( M + 1 ) <-> 2 || M ) )"),
        ("pi", "syl", "m p0"),
        ("p", "mpbird", "dm pi"),
        ("q0", "nbrne1", "",
         "|- ( ( 2 || N /\\ -. 2 || ( M + 1 ) ) -> N =/= ( M + 1 ) )"),
        ("q", "syl2anc", "dn p q0"),
        ("mp", "peano2zd", "m"),
        ("mr", "zred", "mp"),
        ("nr", "zred", "n"),
        ("r0", "ltlen", "",
         "|- ( ( ( M + 1 ) e. RR /\\ N e. RR ) -> ( ( M + 1 ) < N <-> "
         "( ( M + 1 ) <_ N /\\ N =/= ( M + 1 ) ) ) )"),
        ("r", "syl2anc", "mr nr r0"),
        ("qed", "mpbir2and", "le q r"),
    ],
)

SG = "( sgn ` N )"
PS = f"( 2 || {SG} <-> N = 0 )"


def sgncase(val, name):
    """The hypothesis of ~ sgn3da for ` ( sgn ` N ) = val ` ."""
    return [
        (f"h{name}", "breq2", "",
         f"|- ( {SG} = {val} -> ( 2 || {SG} <-> 2 || {val} ) )"),
        (f"s{name}", "bibi1d", f"h{name}",
         f"|- ( {SG} = {val} -> ( {PS} <-> ( 2 || {val} <-> N = 0 ) ) )"),
    ]


U0 = f"( {Z} /\\ N = 0 )"
UP = f"( {Z} /\\ 0 < N )"
UN = f"( {Z} /\\ N < 0 )"

dvds2sgn = thm(
    "2dvdssgn", "Int.even__sign__iff", INTPAR,
    "The sign of an integer is even iff the integer is zero.  Compare "
    "~ sgn0bi .",
    [], f"|- ( {Z} -> {PS} )",
    [
        ("nr", "zre", "", "|- ( N e. ZZ -> N e. RR )"),
        ("nx", "rexrd", "nr"),
    ] + sgncase("0", "0") + sgncase("1", "1") + sgncase("-u 1", "2") + [
        ("t", "2z", "", "|- 2 e. ZZ"),
        ("d00", "dvds0", "", "|- ( 2 e. ZZ -> 2 || 0 )"),
        ("d0", "ax-mp", "t d00"),
        ("d0u", "a1i", "d0", f"|- ( {U0} -> 2 || 0 )"),
        ("z0", "simpr", "", f"|- ( {U0} -> N = 0 )"),
        ("c0", "2thd", "d0u z0"),
        ("n1", "n2dvds1", "", "|- -. 2 || 1"),
        ("n1u", "a1i", "n1", f"|- ( {UP} -> -. 2 || 1 )"),
        ("p1", "simpr", "", f"|- ( {UP} -> 0 < N )"),
        ("p2", "gt0ne0d", "p1"),
        ("p3", "neneqd", "p2"),
        ("c1", "2falsed", "n1u p3"),
        ("n2", "n2dvdsm1", "", "|- -. 2 || -u 1"),
        ("n2u", "a1i", "n2", f"|- ( {UN} -> -. 2 || -u 1 )"),
        ("q1", "simpr", "", f"|- ( {UN} -> N < 0 )"),
        ("q2", "lt0ne0d", "q1"),
        ("q3", "neneqd", "q2"),
        ("c2", "2falsed", "n2u q3"),
        ("qed", "sgn3da", "nx s0 s1 s2 c0 c1 c2"),
    ],
)

ALL = [sqmod4, m1expmod2, evenltp1d, dvds2sgn]
