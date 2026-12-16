"""Reordered squares of sums and powers of minus one in rings, from Mathlib.

Powers in a ring are group multiples in its multiplicative monoid,
` .^ = ( .g ` ( mulGrp ` R ) ) ` , so ` ( 2 .^ X ) ` is Lean's ` a ^ 2 ` .
The ring numeral two is ` ( .1. .+ .1. ) ` , as in ~ crngsqadd .  Lean's
` Even n ` is ` 2 || K ` .
"""
AUTHOR = "opus"
RDEFS = "Mathlib.Algebra.Ring.Defs"
RCOMM = "Mathlib.Algebra.Ring.Commute"
RPAR = "Mathlib.Algebra.Ring.Parity"
MG = "( mulGrp ` R )"
HYPS = {
    "b": "|- B = ( Base ` R )",
    "t": "|- .x. = ( .r ` R )",
    "p": "|- .+ = ( +g ` R )",
    "m": "|- .- = ( -g ` R )",
    "o": "|- .1. = ( 1r ` R )",
    "n": "|- N = ( invg ` R )",
    "e": f"|- .^ = ( .g ` {MG} )",
    "r": "|- ( ph -> R e. Ring )",
    "c": "|- ( ph -> R e. CRing )",
    "x": "|- ( ph -> X e. B )",
    "y": "|- ( ph -> Y e. B )",
    "k": "|- ( ph -> K e. NN0 )",
    "mk": "|- ( ph -> M e. NN0 )",
    "pk": "|- ( ph -> ( 2 || M <-> 2 || K ) )",
    "ne": "|- ( ph -> ( N ` .1. ) =/= .1. )",
}

# Internal stand-ins for symbols that do not occur in a statement.
BS = "( Base ` R )"
T = "( .r ` R )"
N1 = "( N ` .1. )"
D = "( .1. .+ .1. )"
DXY = f"( ( {D} .x. X ) .x. Y )"
IF = f"if ( 2 || K , .1. , {N1} )"


def thm(label, lean, module, text, hyps, concl, steps):
    """Packs one theorem in deduction form."""
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(h, HYPS[h]) for h in hyps.split()],
        concl=f"|- ( ph -> {concl} )", steps=steps,
    )


def eqid(name, cls):
    """Supplies a definition hypothesis by reflexivity."""
    return [(name, "eqid", "", f"|- {cls} = {cls}")]


def mgp():
    """Base set and operation of the multiplicative monoid."""
    return eqid("mg", MG) + [
        ("mb", "mgpbas", "mg b"),
        ("mp", "mgpplusg", "mg t"),
    ]


def pieces():
    """Closure facts for ` ( 2 .^ X ) ` , ` ( 2 .^ Y ) ` and the middle term,
    starting from ` c : ( ph -> R e. CRing ) ` ."""
    return mgp() + [
        ("r", "crngringd", "c"),
        ("g", "ringgrpd", "r"),
        ("ab", "ringabld", "r"),
        ("mn0", "ringmgp", "mg", f"|- ( R e. Ring -> {MG} e. Mnd )"),
        ("mn", "syl", "r mn0"),
        ("two0", "2nn0", ""),
        ("two", "a1i", "two0", "|- ( ph -> 2 e. NN0 )"),
        ("px0", "mulgnn0cl", "mb e",
         f"|- ( ( {MG} e. Mnd /\\ 2 e. NN0 /\\ X e. B ) -> "
         "( 2 .^ X ) e. B )"),
        ("px", "syl3anc", "mn two x px0"),
        ("py0", "mulgnn0cl", "mb e",
         f"|- ( ( {MG} e. Mnd /\\ 2 e. NN0 /\\ Y e. B ) -> "
         "( 2 .^ Y ) e. B )"),
        ("py", "syl3anc", "mn two y py0"),
        ("one", "ringidcld", "b o r"),
        ("dd", "grpcld", "b p g one one"),
        ("dx", "ringcld", "b t r dd x"),
        ("dxy", "ringcld", "b t r dx y"),
    ]


crngsqadd2 = thm(
    "crngsqadd2", "add__sq'", RDEFS,
    "The square of a sum of two elements of a commutative ring, with the "
    "middle term last.  Compare ~ crngsqadd .",
    "b p t o e c x y",
    f"( 2 .^ ( X .+ Y ) ) = ( ( ( 2 .^ X ) .+ ( 2 .^ Y ) ) .+ {DXY} )",
    pieces() + [
        ("a", "crngsqadd", "b p t o e c x y"),
        ("s", "abl32", "b p ab px dxy py"),
        ("qed", "eqtrd", "a s"),
    ],
)

crngsubsq2 = thm(
    "crngsubsq2", "sub__sq'", RCOMM,
    "The square of a difference of two elements of a commutative ring, "
    "with the middle term last.  Compare ~ crngsubsq .",
    "b p t m o e c x y",
    f"( 2 .^ ( X .- Y ) ) = ( ( ( 2 .^ X ) .+ ( 2 .^ Y ) ) .- {DXY} )",
    pieces() + [
        ("a", "crngsubsq", "b p t m o e c x y"),
        ("s0", "abladdsub", "b p m",
         f"|- ( ( R e. Abel /\\ ( ( 2 .^ X ) e. B /\\ ( 2 .^ Y ) e. B /\\ "
         f"{DXY} e. B ) ) -> ( ( ( 2 .^ X ) .+ ( 2 .^ Y ) ) .- {DXY} ) = "
         f"( ( ( 2 .^ X ) .- {DXY} ) .+ ( 2 .^ Y ) ) )"),
        ("s", "syl13anc", "ab px py dxy s0"),
        ("qed", "eqtr4d", "a s"),
    ],
)


def sq(n, v, hv):
    """Proves ` ( 2 .^ v ) = ( v .x. v ) ` as step ` n ` ."""
    return [
        (n + "0", "mulg2", "mb e mp",
         f"|- ( {v} e. B -> ( 2 .^ {v} ) = ( {v} .x. {v} ) )"),
        (n, "syl", f"{hv} {n}0"),
    ]


XY = "( X .+ Y )"


def nopow(steps):
    """Writes the power class in full where ` .^ ` is not in the statement."""
    out = []
    for st in steps:
        if len(st) == 4:
            st = st[:3] + (st[3].replace(" .^ ", f" ( .g ` {MG} ) "),)
        out.append(st)
    return out
crngmuladdself = thm(
    "crngmuladdself", "add__mul__self__eq", RDEFS,
    "The product of a sum of two elements of a commutative ring with "
    "itself.  Compare ~ crngsqadd .",
    "b p t o c x y",
    f"( {XY} .x. {XY} ) = ( ( ( X .x. X ) .+ {DXY} ) .+ ( Y .x. Y ) )",
    nopow(eqid("e", f"( .g ` {MG} )") + pieces() + [
        ("a", "crngsqadd", "b p t o e c x y"),
        ("s", "grpcld", "b p g x y"),
    ] + sq("sxy", XY, "s") + sq("sx", "X", "x") + sq("sy", "Y", "y") + [
        ("f1", "oveq1d", "sx",
         f"|- ( ph -> ( ( 2 .^ X ) .+ {DXY} ) = "
         f"( ( X .x. X ) .+ {DXY} ) )"),
        ("f2", "oveq12d", "f1 sy",
         f"|- ( ph -> ( ( ( 2 .^ X ) .+ {DXY} ) .+ ( 2 .^ Y ) ) = "
         f"( ( ( X .x. X ) .+ {DXY} ) .+ ( Y .x. Y ) ) )"),
        ("c1", "eqtr3d", "sxy a"),
        ("qed", "eqtrd", "c1 f2"),
    ]),
)


def cases(ev, od):
    """Context steps for ` ( ph /\\ 2 || K ) ` (suffix 1) and
    ` ( ph /\\ -. 2 || K ) ` (suffix 2), with the value of the power."""
    c1, c2 = "( ph /\\ 2 || K )", "( ph /\\ -. 2 || K )"
    out = []
    if ev:
        out += [
            ("r1", "adantr", "r", f"|- ( {c1} -> R e. Ring )"),
            ("k1", "adantr", "k", f"|- ( {c1} -> K e. NN0 )"),
            ("e1", "simpr", "", f"|- ( {c1} -> 2 || K )"),
            ("v1", "ringneg1expev", "o n e r1 k1 e1"),
        ]
    if od:
        out += [
            ("r2", "adantr", "r", f"|- ( {c2} -> R e. Ring )"),
            ("k2", "adantr", "k", f"|- ( {c2} -> K e. NN0 )"),
            ("e2", "simpr", "", f"|- ( {c2} -> -. 2 || K )"),
            ("v2", "ringneg1expodd", "o n e r2 k2 e2"),
        ]
    return out


ringneg1expif = thm(
    "ringneg1expif", "neg__one__pow__eq__ite", RPAR,
    "A power of the negative of the ring unity is the ring unity or its "
    "negative, according to the parity of the exponent.  Compare "
    "~ ringneg1expev and ~ ringneg1expodd .",
    "o n e r k", f"( K .^ {N1} ) = {IF}",
    cases(True, True) + [
        ("i1", "iftrue", "", f"|- ( 2 || K -> {IF} = .1. )"),
        ("j1", "adantl", "i1", f"|- ( ( ph /\\ 2 || K ) -> {IF} = .1. )"),
        ("t1", "eqtr4d", "v1 j1"),
        ("i2", "iffalse", "", f"|- ( -. 2 || K -> {IF} = {N1} )"),
        ("j2", "adantl", "i2",
         f"|- ( ( ph /\\ -. 2 || K ) -> {IF} = {N1} )"),
        ("t2", "eqtr4d", "v2 j2"),
        ("qed", "pm2.61dan", "t1 t2"),
    ],
)

ringneg1expcong = thm(
    "ringneg1expcong", "neg__one__pow__congr", RPAR,
    "Two powers of the negative of the ring unity are equal if the "
    "exponents have the same parity.",
    "o n e r mk k pk", f"( M .^ {N1} ) = ( K .^ {N1} )",
    [
        ("a", "ringneg1expif", "o n e r mk",
         f"|- ( ph -> ( M .^ {N1} ) = if ( 2 || M , .1. , {N1} ) )"),
        ("b", "ringneg1expif", "o n e r k"),
        ("f", "ifbid", "pk",
         f"|- ( ph -> if ( 2 || M , .1. , {N1} ) = {IF} )"),
        ("g", "eqtrd", "a f"),
        ("qed", "eqtr4d", "g b"),
    ],
)

ringneg1expeq1 = thm(
    "ringneg1expeq1", "neg__one__pow__eq__one__iff__even", RPAR,
    "If the negative of the ring unity differs from the unity, a power of "
    "it is the unity iff the exponent is even.",
    "o n e r k ne", f"( ( K .^ {N1} ) = .1. <-> 2 || K )",
    cases(True, True) + [
        ("n2", "adantr", "ne", f"|- ( ( ph /\\ -. 2 || K ) -> {N1} =/= .1. )"),
        ("w2", "eqnetrd", "v2 n2"),
        ("w3", "ex", "w2"),
        ("f", "necon4bd", "w3"),
        ("g", "ex", "v1"),
        ("qed", "impbid", "f g"),
    ],
)

ringneg1expeqneg1 = thm(
    "ringneg1expeqneg1", "neg__one__pow__eq__neg__one__iff__odd", RPAR,
    "If the negative of the ring unity differs from the unity, a power of "
    "it is the negative of the unity iff the exponent is odd.",
    "o n e r k ne", f"( ( K .^ {N1} ) = {N1} <-> -. 2 || K )",
    cases(True, True) + [
        ("n1", "adantr", "ne", f"|- ( ( ph /\\ 2 || K ) -> {N1} =/= .1. )"),
        ("n1c", "necomd", "n1"),
        ("w1", "eqnetrd", "v1 n1c"),
        ("w3", "ex", "w1"),
        ("f", "necon2bd", "w3"),
        ("g", "ex", "v2"),
        ("qed", "impbid", "f g"),
    ],
)

ALL = [
    crngsqadd2, crngsubsq2, crngmuladdself, ringneg1expif, ringneg1expcong,
    ringneg1expeq1, ringneg1expeqneg1,
]
