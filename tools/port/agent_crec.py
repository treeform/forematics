"""Primitive and partial recursive functions: unfolded definitions,
introduction rules, minimality and induction for PrimRec and PartRec."""
AUTHOR = "opus"


def norm(s):
    """Normalizes spacing and writes conjunctions."""
    return " ".join(s.replace("&", "/\\").split())


def T(label, text, concl, steps, dv=(), hyps=()):
    """Packs one theorem, adding ` |- ` to formulas."""
    out = []
    for st in steps:
        if len(st) > 3:
            out.append((st[0], st[1], st[2], "|- " + norm(st[3])))
        else:
            out.append(st)
    return dict(
        label=label, lean=None, text=text,
        hyps=[(n, "|- " + norm(h)) for n, h in hyps],
        concl="|- " + norm(concl), steps=out, dvlines=list(dv),
    )


AN = "( F e. V & G e. W )"
SUC = "( n e. NN0 |-> ( n + 1 ) )"
ZERO = "( NN0 X. { 0 } )"
N2 = "( NN0 X. NN0 )"
CC = "( NN0 u. { (/) } )"
PP = f"( NN0 X. {CC} )"
BD = f"~P {PP}"


def ppv(f, g):
    """The value of ` ( f prPair g ) ` ."""
    return (f"( n e. ( dom {f} i^i dom {g} ) |-> "
            f"( ( {f} ` n ) NCPair ( {g} ` n ) ) )")


def mpo(g):
    return (f"( i e. _V , y e. _V |-> ( {g} ` ( ( NC1st ` n ) NCPair "
            f"( ( y - 1 ) NCPair i ) ) ) )")


def mpt(f):
    return f"( k e. NN0 |-> if ( k = 0 , ( {f} ` ( NC1st ` n ) ) , k ) )"


def sq(f, g):
    return f"( seq 0 ( {mpo(g)} , {mpt(f)} ) ` ( NC2nd ` n ) )"


def rr(f, g):
    """The value of ` ( f prRec g ) ` ."""
    return (f"{{ <. n , m >. | ( ( n e. NN0 & m e. NN0 ) & m = {sq(f, g)} ) }}")


def phm(f, v):
    return (f"( ( x e. NN0 & {v} e. NN0 ) & ( ( {f} ` ( x NCPair {v} ) ) = 0 "
            f"& A. m e. ( 0 ..^ {v} ) ( {f} ` ( x NCPair m ) ) e. NN ) )")


def pm(f):
    """The value of ` ( prMin ` f ) ` ."""
    return f"{{ <. x , n >. | {phm(f, 'n')} }}"


def q(f, g, s):
    return (f"( ( {f} o. {g} ) e. {s} & ( {f} prPair {g} ) e. {s} "
            f"& ( {f} prRec {g} ) e. {s} )")


def prs(s):
    """The closure condition of ~ df-primrec for ` s ` ."""
    return (f"( ( {ZERO} e. {s} & {SUC} e. {s} ) & ( NC1st e. {s} & "
            f"NC2nd e. {s} ) & A. f e. {s} A. g e. {s} {q('f', 'g', s)} )")


def pas(s):
    """The closure condition of ~ df-partrec for ` s ` ."""
    return (f"( ( {ZERO} e. {s} & {SUC} e. {s} ) & ( NC1st e. {s} & "
            f"NC2nd e. {s} ) & A. f e. {s} ( ( prMin ` f ) e. {s} & "
            f"A. g e. {s} {q('f', 'g', s)} ) )")


def qsub(tag, var, val, s, fixed):
    """Steps for ` ( var = val -> ( q <-> q' ) ) ` , last step ` tag ` ."""
    h = f"{var} = {val}"
    if var == "f":
        a, b = ("f", fixed), (val, fixed)
        co, ov = "coeq1", "oveq1"
    else:
        a, b = (fixed, "g"), (fixed, val)
        co, ov = "coeq2", "oveq2"
    out = []
    for i, (ref, op) in enumerate([(co, "o."), (ov, "prPair"),
                                   (ov, "prRec")]):
        x = f"( {a[0]} {op} {a[1]} )"
        y = f"( {b[0]} {op} {b[1]} )"
        out.append((f"{tag}e{i}", ref, "", f"( {h} -> {x} = {y} )"))
        out.append((f"{tag}b{i}", "eleq1d", f"{tag}e{i}",
                    f"( {h} -> ( {x} e. {s} <-> {y} e. {s} ) )"))
    out.append((tag, "3anbi123d", f"{tag}b0 {tag}b1 {tag}b2"))
    return out


def ssub(tag, s, S, part):
    """Steps for ` ( s = S -> ( prs(s) <-> prs(S) ) ) ` ."""
    h = f"{s} = {S}"
    out = []
    for i, a in enumerate([ZERO, SUC, "NC1st", "NC2nd"]):
        out.append((f"{tag}a{i}", "eleq2", "",
                    f"( {h} -> ( {a} e. {s} <-> {a} e. {S} ) )"))
    out.append((f"{tag}c1", "anbi12d", f"{tag}a0 {tag}a1"))
    out.append((f"{tag}c2", "anbi12d", f"{tag}a2 {tag}a3"))
    out.append((f"{tag}id", "id", "", f"( {h} -> {h} )"))
    for i, op in enumerate(["o.", "prPair", "prRec"]):
        x = f"( f {op} g )"
        out.append((f"{tag}q{i}", "eleq2", "",
                    f"( {h} -> ( {x} e. {s} <-> {x} e. {S} ) )"))
    out.append((f"{tag}q", "3anbi123d", f"{tag}q0 {tag}q1 {tag}q2"))
    out.append((f"{tag}g", "raleqbidv", f"{tag}id {tag}q",
                f"( {h} -> ( A. g e. {s} {q('f', 'g', s)} <-> "
                f"A. g e. {S} {q('f', 'g', S)} ) )"))
    if part:
        out.append((f"{tag}m", "eleq2", "",
                    f"( {h} -> ( ( prMin ` f ) e. {s} <-> "
                    f"( prMin ` f ) e. {S} ) )"))
        out.append((f"{tag}mg", "anbi12d", f"{tag}m {tag}g"))
        inner = f"{tag}mg"
        body = lambda t: (f"( ( prMin ` f ) e. {t} & "
                          f"A. g e. {t} {q('f', 'g', t)} )")
    else:
        inner = f"{tag}g"
        body = lambda t: f"A. g e. {t} {q('f', 'g', t)}"
    out.append((f"{tag}f", "raleqbidv", f"{tag}id {inner}",
                f"( {h} -> ( A. f e. {s} {body(s)} <-> "
                f"A. f e. {S} {body(S)} ) )"))
    out.append((tag, "3anbi123d", f"{tag}c1 {tag}c2 {tag}f"))
    return out


DVPP = ["$d f g n F $.", "$d f g n G $."]
DVRR = ["$d f g i k m n y F $.", "$d f g i k m n y G $."]
DVPM = ["$d f m n x F $."]

VAL = "( ( ( ( x + y ) + 1 ) _C 2 ) + y )"

prlemncex = T(
    "prlemncex",
    "The Cantor pairing function ~ df-ncpair is a set.",
    "NCPair e. _V",
    [
        ("a", "nn0ex", ""),
        ("b", "mpoex", "a a", "( x e. NN0 , y e. NN0 |-> "
         "( ( ( ( x + y ) + 1 ) _C 2 ) + y ) ) e. _V"),
        ("d", "df-ncpair", "", f"NCPair = ( x e. NN0 , y e. NN0 |-> {VAL} )"),
        ("qed", "eqeltri", "d b"),
    ],
    dv=["$d x y $."],
)


def ncex(label, which, df, fo):
    return T(
        label,
        f"The unpairing function ` {which} ` is a set, see ~ {df} .",
        f"{which} e. _V",
        [
            ("f", fo, ""),
            ("f0", "fofun", "", f"( {fo[2:]} : _V -onto-> _V -> Fun {fo[2:]} )"),
            ("ff", "ax-mp", "f f0"),
            ("c", "prlemncex", ""),
            ("cv", "cnvex", "c"),
            ("e", "cofunexg", "", f"( ( Fun {fo[2:]} & `' NCPair e. _V ) "
             f"-> ( {fo[2:]} o. `' NCPair ) e. _V )"),
            ("e2", "mp2an", "ff cv e"),
            ("d", df, ""),
            ("qed", "eqeltri", "d e2"),
        ],
    )


prlemnc1ex = ncex("prlemnc1ex", "NC1st", "df-nc1st", "fo1st")
prlemnc2ex = ncex("prlemnc2ex", "NC2nd", "df-nc2nd", "fo2nd")

prlemncf = T(
    "prlemncf",
    "The Cantor pairing function ~ df-ncpair maps pairs of nonnegative "
    "integers to nonnegative integers.",
    f"NCPair : {N2} --> NN0",
    [
        ("a", "nn0addcl", "", "( ( x e. NN0 & y e. NN0 ) -> "
         "( x + y ) e. NN0 )"),
        ("b", "peano2nn0", "", "( ( x + y ) e. NN0 -> "
         "( ( x + y ) + 1 ) e. NN0 )"),
        ("c", "syl", "a b"),
        ("t", "2z", ""),
        ("t2", "a1i", "t", "( ( x e. NN0 & y e. NN0 ) -> 2 e. ZZ )"),
        ("bc", "bccl", "", "( ( ( ( x + y ) + 1 ) e. NN0 & 2 e. ZZ ) -> "
         "( ( ( x + y ) + 1 ) _C 2 ) e. NN0 )"),
        ("d", "syl2anc", "c t2 bc"),
        ("yy", "simpr", "", "( ( x e. NN0 & y e. NN0 ) -> y e. NN0 )"),
        ("ad", "nn0addcl", "", "( ( ( ( ( x + y ) + 1 ) _C 2 ) e. NN0 & "
         f"y e. NN0 ) -> {VAL} e. NN0 )"),
        ("e", "syl2anc", "d yy ad"),
        ("r", "rgen2", "e"),
        ("df", "df-ncpair", "", f"NCPair = ( x e. NN0 , y e. NN0 |-> {VAL} )"),
        ("fm", "fmpo", "df", f"( A. x e. NN0 A. y e. NN0 {VAL} e. NN0 <-> "
         f"NCPair : {N2} --> NN0 )"),
        ("qed", "mpbi", "r fm"),
    ],
    dv=["$d x y $."],
)

PPF = ppv("F", "G")
prpairval = T(
    "prpairval",
    "Value of the pairing ~ df-prpair of two partial functions.",
    f"( {AN} -> ( F prPair G ) = {PPF} )",
    [
        ("fv", "simpl", "", f"( {AN} -> F e. V )"),
        ("gw", "simpr", "", f"( {AN} -> G e. W )"),
        ("fx", "elexd", "fv"),
        ("gx", "elexd", "gw"),
        ("d1", "dmexg", "", "( F e. V -> dom F e. _V )"),
        ("d2", "inex1g", "", "( dom F e. _V -> ( dom F i^i dom G ) e. _V )"),
        ("d3", "mptexg", "", f"( ( dom F i^i dom G ) e. _V -> {PPF} e. _V )"),
        ("d4", "syl", "d1 d2"),
        ("d5", "syl", "d4 d3"),
        ("mx", "syl", "fv d5"),
        ("i1", "id", "", "( f = F -> f = F )"),
        ("i2", "dmeqd", "i1"),
        ("i3", "ineq1d", "i2", "( f = F -> ( dom f i^i dom g ) = "
         "( dom F i^i dom g ) )"),
        ("i4", "fveq1d", "i1", "( f = F -> ( f ` n ) = ( F ` n ) )"),
        ("i5", "oveq1d", "i4", "( f = F -> ( ( f ` n ) NCPair ( g ` n ) ) "
         "= ( ( F ` n ) NCPair ( g ` n ) ) )"),
        ("h1", "mpteq12dv", "i3 i5", f"( f = F -> {ppv('f', 'g')} = {ppv('F', 'g')} )"),
        ("j1", "id", "", "( g = G -> g = G )"),
        ("j2", "dmeqd", "j1"),
        ("j3", "ineq2d", "j2", "( g = G -> ( dom F i^i dom g ) = "
         "( dom F i^i dom G ) )"),
        ("j4", "fveq1d", "j1", "( g = G -> ( g ` n ) = ( G ` n ) )"),
        ("j5", "oveq2d", "j4", "( g = G -> ( ( F ` n ) NCPair ( g ` n ) ) "
         "= ( ( F ` n ) NCPair ( G ` n ) ) )"),
        ("h2", "mpteq12dv", "j3 j5", f"( g = G -> {ppv('F', 'g')} = {PPF} )"),
        ("df", "df-prpair", "", f"prPair = ( f e. _V , g e. _V |-> {ppv('f', 'g')} )"),
        ("ov", "ovmpog", "h1 h2 df", f"( ( F e. _V & G e. _V & {PPF} e. _V ) "
         f"-> ( F prPair G ) = {PPF} )"),
        ("qed", "syl3anc", "fx gx mx ov"),
    ],
    dv=DVPP,
)

prpairfn = T(
    "prpairfn",
    "The pairing ~ df-prpair of two partial functions is a function on the "
    "intersection of their domains.",
    f"( {AN} -> ( F prPair G ) Fn ( dom F i^i dom G ) )",
    [
        ("v", "prpairval", "", f"( {AN} -> ( F prPair G ) = {PPF} )"),
        ("e", "fneq1d", "v", f"( {AN} -> ( ( F prPair G ) Fn "
         f"( dom F i^i dom G ) <-> {PPF} Fn ( dom F i^i dom G ) ) )"),
        ("o", "ovex", "", "( ( F ` n ) NCPair ( G ` n ) ) e. _V"),
        ("q", "eqid", "", f"{PPF} = {PPF}"),
        ("fn", "fnmpti", "o q"),
        ("qed", "mpbiri", "fn e"),
    ],
    dv=["$d n F $.", "$d n G $."],
)

FV3 = "( ( F ` N ) NCPair ( G ` N ) )"
A3 = f"( {AN} & N e. ( dom F i^i dom G ) )"
prpairfv = T(
    "prpairfv",
    "Value of the pairing ~ df-prpair of two partial functions at a point "
    "where both are defined.",
    f"( {A3} -> ( ( F prPair G ) ` N ) = {FV3} )",
    [
        ("v", "prpairval", "", f"( {AN} -> ( F prPair G ) = {PPF} )"),
        ("va", "adantr", "v", f"( {A3} -> ( F prPair G ) = {PPF} )"),
        ("f1", "fveq1d", "va", f"( {A3} -> ( ( F prPair G ) ` N ) = "
         f"( {PPF} ` N ) )"),
        ("s1", "fveq2", "", "( n = N -> ( F ` n ) = ( F ` N ) )"),
        ("s2", "fveq2", "", "( n = N -> ( G ` n ) = ( G ` N ) )"),
        ("s3", "oveq12d", "s1 s2", f"( n = N -> ( ( F ` n ) NCPair "
         f"( G ` n ) ) = {FV3} )"),
        ("q", "eqid", "", f"{PPF} = {PPF}"),
        ("o", "ovex", "", f"{FV3} e. _V"),
        ("f2", "fvmpt", "s3 q o", f"( N e. ( dom F i^i dom G ) -> "
         f"( {PPF} ` N ) = {FV3} )"),
        ("f3", "adantl", "f2", f"( {A3} -> ( {PPF} ` N ) = {FV3} )"),
        ("qed", "eqtrd", "f1 f3"),
    ],
    dv=["$d n F $.", "$d n G $.", "$d n N $."],
)

RRF = rr("F", "G")


def rrchain():
    """Substitution steps ` h1 ` , ` h2 ` for ~ df-prrec ."""
    h = "f = F"
    st = [
        ("i1", "id", "", f"( {h} -> {h} )"),
        ("i2", "fveq1d", "i1", f"( {h} -> ( f ` ( NC1st ` n ) ) = "
         "( F ` ( NC1st ` n ) ) )"),
        ("i3", "ifeq1d", "i2", f"( {h} -> if ( k = 0 , ( f ` ( NC1st ` n ) )"
         " , k ) = if ( k = 0 , ( F ` ( NC1st ` n ) ) , k ) )"),
        ("i4", "mpteq2dv", "i3", f"( {h} -> {mpt('f')} = {mpt('F')} )"),
        ("i5", "seqeq3d", "i4", f"( {h} -> seq 0 ( {mpo('g')} , {mpt('f')} )"
         f" = seq 0 ( {mpo('g')} , {mpt('F')} ) )"),
        ("i6", "fveq1d", "i5", f"( {h} -> {sq('f', 'g')} = {sq('F', 'g')} )"),
        ("i7", "eqeq2d", "i6", f"( {h} -> ( m = {sq('f', 'g')} <-> "
         f"m = {sq('F', 'g')} ) )"),
        ("i8", "anbi2d", "i7", f"( {h} -> ( ( ( n e. NN0 & m e. NN0 ) & "
         f"m = {sq('f', 'g')} ) <-> ( ( n e. NN0 & m e. NN0 ) & "
         f"m = {sq('F', 'g')} ) ) )"),
        ("h1", "opabbidv", "i8", f"( {h} -> {rr('f', 'g')} = "
         f"{rr('F', 'g')} )"),
    ]
    h = "g = G"
    gi = "( g ` ( ( NC1st ` n ) NCPair ( ( y - 1 ) NCPair i ) ) )"
    st += [
        ("j1", "id", "", f"( {h} -> {h} )"),
        ("j2", "fveq1d", "j1", f"( {h} -> {gi} = "
         f"{gi.replace('( g `', '( G `')} )"),
        ("j3", "mpoeq3dv", "j2", f"( {h} -> {mpo('g')} = {mpo('G')} )"),
        ("j4", "seqeq2d", "j3", f"( {h} -> seq 0 ( {mpo('g')} , {mpt('F')} )"
         f" = seq 0 ( {mpo('G')} , {mpt('F')} ) )"),
        ("j5", "fveq1d", "j4", f"( {h} -> {sq('F', 'g')} = {sq('F', 'G')} )"),
        ("j6", "eqeq2d", "j5", f"( {h} -> ( m = {sq('F', 'g')} <-> "
         f"m = {sq('F', 'G')} ) )"),
        ("j7", "anbi2d", "j6", f"( {h} -> ( ( ( n e. NN0 & m e. NN0 ) & "
         f"m = {sq('F', 'g')} ) <-> ( ( n e. NN0 & m e. NN0 ) & "
         f"m = {sq('F', 'G')} ) ) )"),
        ("h2", "opabbidv", "j7", f"( {h} -> {rr('F', 'g')} = "
         f"{rr('F', 'G')} )"),
    ]
    return st


prrecval = T(
    "prrecval",
    "Value of the primitive recursion ~ df-prrec of two partial functions.",
    f"( {AN} -> ( F prRec G ) = {RRF} )",
    [
        ("fv", "simpl", "", f"( {AN} -> F e. V )"),
        ("gw", "simpr", "", f"( {AN} -> G e. W )"),
        ("fx", "elexd", "fv"),
        ("gx", "elexd", "gw"),
    ] + rrchain() + [
        ("x1", "nn0ex", ""),
        ("x2", "xpex", "x1 x1"),
        ("x3", "opabssxp", "", f"{RRF} C_ {N2}"),
        ("x4", "ssex", "x2", f"( {RRF} C_ {N2} -> {RRF} e. _V )"),
        ("x5", "ax-mp", "x3 x4"),
        ("df", "df-prrec", "", f"prRec = ( f e. _V , g e. _V |-> {rr('f', 'g')} )"),
        ("ov", "ovmpo", "h1 h2 df x5", "( ( F e. _V & G e. _V ) -> "
         f"( F prRec G ) = {RRF} )"),
        ("qed", "syl2anc", "fx gx ov"),
    ],
    dv=DVRR,
)

RX = "( F e. _V & G e. _V )"


def recsplit(label, text, concl, ref, aux, zero):
    """Proves a property of ` ( F prRec G ) ` by cases on sethood."""
    return T(
        label, text, concl,
        [
            ("v", "prrecval", "", f"( {RX} -> ( F prRec G ) = {RRF} )"),
            ("s", ref, "v", f"( {RX} -> ( {concl} <-> "
             f"{concl.replace('( F prRec G )', RRF)} ) )"),
            ("o", aux, "", concl.replace("( F prRec G )", RRF)),
            ("a", "mpbiri", "o s"),
            ("df", "df-prrec", "", f"prRec = ( f e. _V , g e. _V |-> {rr('f', 'g')} )"),
            ("rel", "reldmmpo", "df"),
            ("p", "ovprc", "rel", f"( -. {RX} -> ( F prRec G ) = (/) )"),
            ("s2", ref, "p", f"( -. {RX} -> ( {concl} <-> "
             f"{concl.replace('( F prRec G )', '(/)')} ) )"),
            ("z", zero, "", concl.replace("( F prRec G )", "(/)")),
            ("b", "mpbiri", "z s2"),
            ("qed", "pm2.61i", "a b"),
        ],
        dv=DVRR,
    )


prrecss = recsplit(
    "prrecss",
    "Primitive recursion ~ df-prrec gives a relation on the nonnegative "
    "integers.",
    f"( F prRec G ) C_ {N2}", "sseq1d", "opabssxp", "0ss",
)

prrecfun = recsplit(
    "prrecfun",
    "Primitive recursion ~ df-prrec gives a function.",
    "Fun ( F prRec G )", "funeqd", "funopab4", "fun0",
)


def dmrn(label, text, cls, ss, which):
    ref, xp = ("dmss", "dmxpss") if which == "dom" else ("rnss", "rnxpss")
    return T(
        label, text, f"{which} {cls} C_ NN0",
        [
            ("s", ss, "", f"{cls} C_ {N2}"),
            ("d0", ref, "", f"( {cls} C_ {N2} -> {which} {cls} C_ "
             f"{which} {N2} )"),
            ("d", "ax-mp", "s d0"),
            ("x", xp, "", f"{which} {N2} C_ NN0"),
            ("qed", "sstri", "d x"),
        ],
    )


prrecdmss = dmrn(
    "prrecdmss", "The domain of a primitive recursion ~ df-prrec consists "
    "of nonnegative integers.", "( F prRec G )", "prrecss", "dom")
prrecrnss = dmrn(
    "prrecrnss", "The range of a primitive recursion ~ df-prrec consists "
    "of nonnegative integers.", "( F prRec G )", "prrecss", "ran")

PMF = pm("F")
prminval = T(
    "prminval",
    "Value of the minimization ~ df-prmin of a partial function.",
    f"( F e. V -> ( prMin ` F ) = {PMF} )",
    [
        ("i1", "id", "", "( f = F -> f = F )"),
        ("i2", "fveq1d", "i1", "( f = F -> ( f ` ( x NCPair n ) ) = "
         "( F ` ( x NCPair n ) ) )"),
        ("i3", "eqeq1d", "i2", "( f = F -> ( ( f ` ( x NCPair n ) ) = 0 <-> "
         "( F ` ( x NCPair n ) ) = 0 ) )"),
        ("i4", "fveq1d", "i1", "( f = F -> ( f ` ( x NCPair m ) ) = "
         "( F ` ( x NCPair m ) ) )"),
        ("i5", "eleq1d", "i4", "( f = F -> ( ( f ` ( x NCPair m ) ) e. NN "
         "<-> ( F ` ( x NCPair m ) ) e. NN ) )"),
        ("i6", "ralbidv", "i5", "( f = F -> ( A. m e. ( 0 ..^ n ) "
         "( f ` ( x NCPair m ) ) e. NN <-> A. m e. ( 0 ..^ n ) "
         "( F ` ( x NCPair m ) ) e. NN ) )"),
        ("i7", "anbi12d", "i3 i6"),
        ("i8", "anbi2d", "i7", f"( f = F -> ( {phm('f', 'n')} <-> "
         f"{phm('F', 'n')} ) )"),
        ("h", "opabbidv", "i8", f"( f = F -> {pm('f')} = {PMF} )"),
        ("x1", "nn0ex", ""),
        ("x2", "xpex", "x1 x1"),
        ("x3", "opabssxp", "", f"{PMF} C_ {N2}"),
        ("x4", "ssex", "x2", f"( {PMF} C_ {N2} -> {PMF} e. _V )"),
        ("x5", "ax-mp", "x3 x4"),
        ("df", "df-prmin", "", f"prMin = ( f e. _V |-> {pm('f')} )"),
        ("fv", "fvmpt", "h df x5", f"( F e. _V -> ( prMin ` F ) = {PMF} )"),
        ("e", "elex", "", "( F e. V -> F e. _V )"),
        ("qed", "syl", "e fv"),
    ],
    dv=DVPM,
)


def minsplit(label, text, concl, ref, pre, aux, zero):
    """Proves a property of ` ( prMin ` F ) ` by cases on sethood."""
    return T(
        label, text, concl,
        pre + [
            ("v", "prminval", "", f"( F e. _V -> ( prMin ` F ) = {PMF} )"),
            ("s", ref, "v", f"( F e. _V -> ( {concl} <-> "
             f"{concl.replace('( prMin ` F )', PMF)} ) )"),
            ("o", aux[0], aux[1], concl.replace("( prMin ` F )", PMF)),
            ("a", "mpbiri", "o s"),
            ("p", "fvprc", "", "( -. F e. _V -> ( prMin ` F ) = (/) )"),
            ("s2", ref, "p", f"( -. F e. _V -> ( {concl} <-> "
             f"{concl.replace('( prMin ` F )', '(/)')} ) )"),
            ("z", zero, "", concl.replace("( prMin ` F )", "(/)")),
            ("b", "mpbiri", "z s2"),
            ("qed", "pm2.61i", "a b"),
        ],
        dv=DVPM + ["$d k m n x F $."],
    )


prminss = minsplit(
    "prminss",
    "Minimization ~ df-prmin gives a relation on the nonnegative integers.",
    f"( prMin ` F ) C_ {N2}", "sseq1d", [], ("opabssxp", ""), "0ss",
)

PN, PK = phm("F", "n"), phm("F", "k")
CTX = f"( {PN} & {PK} )"
CTX2 = f"( {CTX} & n < k )"
prlemmin = T(
    "prlemmin",
    "Lemma for ~ prminfun :  two candidates for the value of a minimization "
    "~ df-prmin are not in strict order.",
    f"( {CTX} -> -. n < k )",
    [
        ("a1", "simpl", "", f"( {CTX} -> {PN} )"),
        ("a2", "simpr", "", f"( {CTX} -> {PK} )"),
        ("n0", "simplr", "", f"( {PN} -> n e. NN0 )"),
        ("n1", "syl", "a1 n0"),
        ("n2", "adantr", "n1", f"( {CTX2} -> n e. NN0 )"),
        ("k0", "simplr", "", f"( {PK} -> k e. NN0 )"),
        ("k1", "syl", "a2 k0"),
        ("k2", "nn0zd", "k1"),
        ("k3", "adantr", "k2", f"( {CTX2} -> k e. ZZ )"),
        ("lt", "simpr", "", f"( {CTX2} -> n < k )"),
        ("el", "3jca", "n2 k3 lt"),
        ("ez", "elfzo0z", "", "( n e. ( 0 ..^ k ) <-> "
         "( n e. NN0 & k e. ZZ & n < k ) )"),
        ("fz", "sylibr", "el ez"),
        ("r0", "simprr", "", f"( {PK} -> A. m e. ( 0 ..^ k ) "
         "( F ` ( x NCPair m ) ) e. NN )"),
        ("r1", "syl", "a2 r0"),
        ("r2", "adantr", "r1", f"( {CTX2} -> A. m e. ( 0 ..^ k ) "
         "( F ` ( x NCPair m ) ) e. NN )"),
        ("s1", "oveq2", "", "( m = n -> ( x NCPair m ) = ( x NCPair n ) )"),
        ("s2", "fveq2d", "s1", "( m = n -> ( F ` ( x NCPair m ) ) = "
         "( F ` ( x NCPair n ) ) )"),
        ("s3", "eleq1d", "s2", "( m = n -> ( ( F ` ( x NCPair m ) ) e. NN "
         "<-> ( F ` ( x NCPair n ) ) e. NN ) )"),
        ("rc", "rspcva", "s3", "( ( n e. ( 0 ..^ k ) & A. m e. ( 0 ..^ k ) "
         "( F ` ( x NCPair m ) ) e. NN ) -> ( F ` ( x NCPair n ) ) e. NN )"),
        ("nn", "syl2anc", "fz r2 rc"),
        ("z0", "simprl", "", f"( {PN} -> ( F ` ( x NCPair n ) ) = 0 )"),
        ("z1", "syl", "a1 z0"),
        ("z2", "adantr", "z1", f"( {CTX2} -> ( F ` ( x NCPair n ) ) = 0 )"),
        ("zn", "eqeltrrd", "z2 nn"),
        ("nz", "0nnn", ""),
        ("nz2", "a1i", "nz", f"( {CTX2} -> -. 0 e. NN )"),
        ("qed", "pm2.65da", "zn nz2"),
    ],
    dv=["$d k m n x F $."],
)

FUNPM = [
    ("u", "prlemmin", "", f"( {CTX} -> -. n < k )"),
    ("u2", "prlemmin", "", f"( ( {PK} & {PN} ) -> -. k < n )"),
    ("u3", "ancoms", "u2"),
    ("a1", "simpl", "", f"( {CTX} -> {PN} )"),
    ("n0", "simplr", "", f"( {PN} -> n e. NN0 )"),
    ("n1", "syl", "a1 n0"),
    ("nr", "nn0red", "n1"),
    ("a2", "simpr", "", f"( {CTX} -> {PK} )"),
    ("k0", "simplr", "", f"( {PK} -> k e. NN0 )"),
    ("k1", "syl", "a2 k0"),
    ("kr", "nn0red", "k1"),
    ("l", "lttri3", "", "( ( n e. RR & k e. RR ) -> ( n = k <-> "
     "( -. n < k & -. k < n ) ) )"),
    ("l2", "syl2anc", "nr kr l"),
    ("j", "jca", "u u3"),
    ("eq", "mpbird", "j l2"),
    ("g", "gen2", "eq", f"A. n A. k ( {CTX} -> n = k )"),
    ("t1", "eleq1", "", "( n = k -> ( n e. NN0 <-> k e. NN0 ) )"),
    ("t2", "anbi2d", "t1", "( n = k -> ( ( x e. NN0 & n e. NN0 ) <-> "
     "( x e. NN0 & k e. NN0 ) ) )"),
    ("t3", "oveq2", "", "( n = k -> ( x NCPair n ) = ( x NCPair k ) )"),
    ("t4", "fveq2d", "t3", "( n = k -> ( F ` ( x NCPair n ) ) = "
     "( F ` ( x NCPair k ) ) )"),
    ("t5", "eqeq1d", "t4", "( n = k -> ( ( F ` ( x NCPair n ) ) = 0 <-> "
     "( F ` ( x NCPair k ) ) = 0 ) )"),
    ("t6", "oveq2", "", "( n = k -> ( 0 ..^ n ) = ( 0 ..^ k ) )"),
    ("t7", "raleqdv", "t6", "( n = k -> ( A. m e. ( 0 ..^ n ) "
     "( F ` ( x NCPair m ) ) e. NN <-> A. m e. ( 0 ..^ k ) "
     "( F ` ( x NCPair m ) ) e. NN ) )"),
    ("t8", "anbi12d", "t5 t7"),
    ("t9", "anbi12d", "t2 t8"),
    ("mo", "mo4", "t9", f"( E* n {PN} <-> A. n A. k ( {CTX} -> n = k ) )"),
    ("m1", "mpbir", "g mo"),
    ("m2", "ax-gen", "m1", f"A. x E* n {PN}"),
    ("fo", "funopab", "", f"( Fun {PMF} <-> A. x E* n {PN} )"),
    ("pf", "mpbir", "m2 fo"),
]

prminfun = minsplit(
    "prminfun",
    "Minimization ~ df-prmin gives a function:  the least zero is unique.",
    "Fun ( prMin ` F )", "funeqd", FUNPM, ("mpbir", "m2 fo"), "fun0",
)

prmindmss = dmrn(
    "prmindmss", "The domain of a minimization ~ df-prmin consists of "
    "nonnegative integers.", "( prMin ` F )", "prminss", "dom")
prminrnss = dmrn(
    "prminrnss", "The range of a minimization ~ df-prmin consists of "
    "nonnegative integers.", "( prMin ` F )", "prminss", "ran")

prpairex = T("prpairex", "The pairing ~ df-prpair of two classes is a set.",
             "( F prPair G ) e. _V",
             [("qed", "ovex", "", "( F prPair G ) e. _V")])
prrecex = T("prrecex", "The primitive recursion ~ df-prrec of two classes "
            "is a set.", "( F prRec G ) e. _V",
            [("qed", "ovex", "", "( F prRec G ) e. _V")])
prminex = T("prminex", "The minimization ~ df-prmin of a class is a set.",
            "( prMin ` F ) e. _V",
            [("qed", "fvex", "", "( prMin ` F ) e. _V")])


def elcls(label, cls, df, cond):
    return T(
        label,
        f"Membership in ` {cls} ` :  a set belongs to it if and only if it "
        f"belongs to every class closed as in ~ {df} .",
        f"( A e. V -> ( A e. {cls} <-> A. s ( {cond('s')} -> A e. s ) ) )",
        [
            ("d", df, "", f"{cls} = |^| {{ s | {cond('s')} }}"),
            ("e", "eleq2i", "d", f"( A e. {cls} <-> A e. |^| {{ s | "
             f"{cond('s')} }} )"),
            ("g", "elintabg", "", f"( A e. V -> ( A e. |^| {{ s | "
             f"{cond('s')} }} <-> A. s ( {cond('s')} -> A e. s ) ) )"),
            ("qed", "bitrid", "e g"),
        ],
        dv=["$d f g n s $.", "$d A s $.", "$d V s $."],
    )


elprimrec = elcls("elprimrec", "PrimRec", "df-primrec", prs)
elpartrec = elcls("elpartrec", "PartRec", "df-partrec", pas)


def base(label, cls, el, cond, a, ex, simp, what):
    return T(
        label, f"{what} belongs to ` {cls} ` .", f"{a} e. {cls}",
        ex + [
            ("el", el, "", f"( {a} e. _V -> ( {a} e. {cls} <-> "
             f"A. s ( {cond('s')} -> {a} e. s ) ) )"),
            ("el2", "ax-mp", "x el"),
            ("a", simp, "", f"( {cond('s')} -> {a} e. s )"),
            ("g", "ax-gen", "a", f"A. s ( {cond('s')} -> {a} e. s )"),
            ("qed", "mpbir", "g el2"),
        ],
        dv=["$d f g n s $."],
    )


EXZ = [("n", "nn0ex", ""), ("sn", "snex", "", "{ 0 } e. _V"),
       ("x", "xpex", "n sn")]
EXS = [("n", "nn0ex", ""), ("x", "mptex", "n", f"{SUC} e. _V")]
EX1 = [("x", "prlemnc1ex", "")]
EX2 = [("x", "prlemnc2ex", "")]
BASES = [("0", ZERO, EXZ, "simp1l", "The zero function"),
         ("suc", SUC, EXS, "simp1r", "The successor function"),
         ("1st", "NC1st", EX1, "simp2l", "The first unpairing function"),
         ("2nd", "NC2nd", EX2, "simp2r", "The second unpairing function")]
primbases = [base(f"primrec{t}", "PrimRec", "elprimrec", prs, a, ex, sp, w)
             for t, a, ex, sp, w in BASES]
partbases = [base(f"partrec{t}", "PartRec", "elpartrec", pas, a, ex, sp, w)
             for t, a, ex, sp, w in BASES]

DVOP = ["$d f g n s $.", "$d f g s F $.", "$d f g s G $."]


def opcl(label, cls, el, cond):
    ctx = f"( F e. {cls} & G e. {cls} )"
    ctx2 = f"( {ctx} & {cond('s')} )"
    st = []
    for v, ad in (("F", "adantlr"), ("G", "adantll")):
        t = v.lower()
        st += [
            (f"{t}1", el, "", f"( {v} e. {cls} -> ( {v} e. {cls} <-> "
             f"A. s ( {cond('s')} -> {v} e. s ) ) )"),
            (f"{t}2", "ibi", f"{t}1"),
            (f"{t}3", "19.21bi", f"{t}2", f"( {v} e. {cls} -> "
             f"( {cond('s')} -> {v} e. s ) )"),
            (f"{t}4", "imp", f"{t}3"),
            (f"{t}5", ad, f"{t}4", f"( {ctx2} -> {v} e. s )"),
        ]
    st += [("cl", "simp3", "", f"( {cond('s')} -> "
            f"{cond('s')[cond('s').index('A. f'):-2]} )")]
    st += [("cl2", "adantl", "cl", f"( {ctx2} -> "
            f"{cond('s')[cond('s').index('A. f'):-2]} )")]
    st += qsub("a", "f", "F", "s", "g") + qsub("b", "g", "G", "s", "F")
    if cls == "PrimRec":
        st += [
            ("j", "jca", "f5 g5"),
            ("r", "rspc2va", "a b", f"( ( ( F e. s & G e. s ) & A. f e. s "
             f"A. g e. s {q('f', 'g', 's')} ) -> {q('F', 'G', 's')} )"),
            ("r2", "syl2anc", "j cl2 r"),
        ]
    else:
        inner = (lambda f: f"( ( prMin ` {f} ) e. s & "
                 f"A. g e. s {q(f, 'g', 's')} )")
        st += [
            ("m1", "fveq2", "", "( f = F -> ( prMin ` f ) = ( prMin ` F ) )"),
            ("m2", "eleq1d", "m1", "( f = F -> ( ( prMin ` f ) e. s <-> "
             "( prMin ` F ) e. s ) )"),
            ("m3", "ralbidv", "a", f"( f = F -> ( A. g e. s "
             f"{q('f', 'g', 's')} <-> A. g e. s {q('F', 'g', 's')} ) )"),
            ("m4", "anbi12d", "m2 m3"),
            ("r1", "rspcva", "m4", f"( ( F e. s & A. f e. s {inner('f')} ) "
             f"-> {inner('F')} )"),
            ("r1a", "syl2anc", "f5 cl2 r1"),
            ("r1b", "simprd", "r1a"),
            ("rg", "rspcva", "b", f"( ( G e. s & A. g e. s "
             f"{q('F', 'g', 's')} ) -> {q('F', 'G', 's')} )"),
            ("r2", "syl2anc", "g5 r1b rg"),
        ]
    st += [("qed", "ex", "r2")]
    return T(
        label,
        f"Lemma for the closure of ` {cls} ` :  a class closed as in its "
        "definition contains the composition, pairing and primitive "
        "recursion of two members.",
        f"( {ctx} -> ( {cond('s')} -> {q('F', 'G', 's')} ) )",
        st, dv=DVOP,
    )


primrecopcl = opcl("primrecopcl", "PrimRec", "elprimrec", prs)
partrecopcl = opcl("partrecopcl", "PartRec", "elpartrec", pas)


def opthm(label, cls, el, cond, opcl_, op, simp, what):
    ctx = f"( F e. {cls} & G e. {cls} )"
    x = f"( F {op} G )"
    st = [
        ("o", opcl_, "", f"( {ctx} -> ( {cond('s')} -> "
         f"{q('F', 'G', 's')} ) )"),
        ("o1", simp, "", f"( {q('F', 'G', 's')} -> {x} e. s )"),
        ("o2", "syl6", "o o1"),
        ("o3", "alrimiv", "o2", f"( {ctx} -> A. s ( {cond('s')} -> "
         f"{x} e. s ) )"),
    ]
    if op == "o.":
        st += [
            ("fp", "simpl", "", f"( {ctx} -> F e. {cls} )"),
            ("fx", "elexd", "fp"),
            ("gp", "simpr", "", f"( {ctx} -> G e. {cls} )"),
            ("gx", "elexd", "gp"),
            ("cx", "coexg", "", f"( ( F e. _V & G e. _V ) -> {x} e. _V )"),
            ("cx2", "syl2anc", "fx gx cx"),
            ("el", el, "", f"( {x} e. _V -> ( {x} e. {cls} <-> "
             f"A. s ( {cond('s')} -> {x} e. s ) ) )"),
            ("el2", "syl", "cx2 el"),
            ("qed", "mpbird", "o3 el2"),
        ]
    else:
        st += [
            ("cx", "ovex", "", f"{x} e. _V"),
            ("el", el, "", f"( {x} e. _V -> ( {x} e. {cls} <-> "
             f"A. s ( {cond('s')} -> {x} e. s ) ) )"),
            ("el2", "ax-mp", "cx el"),
            ("qed", "sylibr", "o3 el2"),
        ]
    return T(label, f"{what} of two members of ` {cls} ` belongs to it.",
             f"( {ctx} -> {x} e. {cls} )", st, dv=DVOP)


OPS = [("co", "o.", "simp1", "The composition"),
       ("pair", "prPair", "simp2", "The pairing ~ df-prpair"),
       ("rec", "prRec", "simp3", "The primitive recursion ~ df-prrec")]
primops = [opthm(f"primrec{t}", "PrimRec", "elprimrec", prs, "primrecopcl",
                 op, sp, w) for t, op, sp, w in OPS]
partops = [opthm(f"partrec{t}", "PartRec", "elpartrec", pas, "partrecopcl",
                 op, sp, w) for t, op, sp, w in OPS]


def minthm(label, cls, df, cond, part):
    return T(
        label,
        f"Minimality of ` {cls} ` :  it is contained in every set closed "
        f"under the operations of ~ {df} .",
        f"( ( S e. V & {cond('S')} ) -> {cls} C_ S )",
        ssub("h", "s", "S", part) + [
            ("el", "elabg", "h", f"( S e. V -> ( S e. {{ s | {cond('s')} }} "
             f"<-> {cond('S')} ) )"),
            ("b", "biimpar", "el"),
            ("is", "intss1", "", f"( S e. {{ s | {cond('s')} }} -> "
             f"|^| {{ s | {cond('s')} }} C_ S )"),
            ("c", "syl", "b is"),
            ("d", df, "", f"{cls} = |^| {{ s | {cond('s')} }}"),
            ("qed", "eqsstrid", "d c"),
        ],
        dv=["$d f g n s $.", "$d f g s S $.", "$d s V $."],
    )


primrecmin = minthm("primrecmin", "PrimRec", "df-primrec", prs, False)
partrecmin = minthm("partrecmin", "PartRec", "df-partrec", pas, True)

partrecmin1 = T(
    "partrecmin1",
    "The minimization ~ df-prmin of a member of ` PartRec ` belongs to it.",
    "( F e. PartRec -> ( prMin ` F ) e. PartRec )",
    [
        ("f1", "elpartrec", "", f"( F e. PartRec -> ( F e. PartRec <-> "
         f"A. s ( {pas('s')} -> F e. s ) ) )"),
        ("f2", "ibi", "f1"),
        ("f3", "19.21bi", "f2", f"( F e. PartRec -> ( {pas('s')} -> "
         "F e. s ) )"),
        ("f4", "imp", "f3"),
        ("cl", "simp3", "", f"( {pas('s')} -> "
         f"{pas('s')[pas('s').index('A. f'):-2]} )"),
        ("cl2", "adantl", "cl", f"( ( F e. PartRec & {pas('s')} ) -> "
         f"{pas('s')[pas('s').index('A. f'):-2]} )"),
    ] + qsub("a", "f", "F", "s", "g") + [
        ("m1", "fveq2", "", "( f = F -> ( prMin ` f ) = ( prMin ` F ) )"),
        ("m2", "eleq1d", "m1", "( f = F -> ( ( prMin ` f ) e. s <-> "
         "( prMin ` F ) e. s ) )"),
        ("m3", "ralbidv", "a", f"( f = F -> ( A. g e. s "
         f"{q('f', 'g', 's')} <-> A. g e. s {q('F', 'g', 's')} ) )"),
        ("m4", "anbi12d", "m2 m3"),
        ("r1", "rspcva", "m4", f"( ( F e. s & A. f e. s ( ( prMin ` f ) e. s "
         f"& A. g e. s {q('f', 'g', 's')} ) ) -> ( ( prMin ` F ) e. s & "
         f"A. g e. s {q('F', 'g', 's')} ) )"),
        ("r2", "syl2anc", "f4 cl2 r1"),
        ("r3", "simpld", "r2"),
        ("r4", "ex", "r3"),
        ("r5", "alrimiv", "r4", f"( F e. PartRec -> A. s ( {pas('s')} -> "
         "( prMin ` F ) e. s ) )"),
        ("x", "fvex", "", "( prMin ` F ) e. _V"),
        ("el", "elpartrec", "", f"( ( prMin ` F ) e. _V -> ( ( prMin ` F ) "
         f"e. PartRec <-> A. s ( {pas('s')} -> ( prMin ` F ) e. s ) ) )"),
        ("el2", "ax-mp", "x el"),
        ("qed", "sylibr", "r5 el2"),
    ],
    dv=["$d f g n s $.", "$d f g s F $."],
)


def ncss(label, which, df, f, res):
    X = f"( {f} o. `' NCPair )"
    return T(
        label,
        f"The unpairing function ` {which} ` is a relation on the "
        f"nonnegative integers, see ~ {df} .",
        f"{which} C_ {N2}",
        [
            ("r", "relco", "", f"Rel {X}"),
            ("rs", "relssdmrn", "", f"( Rel {X} -> {X} C_ "
             f"( dom {X} X. ran {X} ) )"),
            ("a", "ax-mp", "r rs"),
            ("d1", "dmcoss", "", f"dom {X} C_ dom `' NCPair"),
            ("d2", "df-rn", "", "ran NCPair = dom `' NCPair"),
            ("d3", "eqcomi", "d2"),
            ("nf", "prlemncf", ""),
            ("fr0", "frn", "", f"( NCPair : {N2} --> NN0 -> "
             "ran NCPair C_ NN0 )"),
            ("fr", "ax-mp", "nf fr0"),
            ("d4", "eqsstri", "d3 fr"),
            ("d5", "sstri", "d1 d4"),
            ("r1", "rnco2", "", f"ran {X} = ( {f} \" ran `' NCPair )"),
            ("r2", "dfdm4", "", "dom NCPair = ran `' NCPair"),
            ("r30", "fdm", "", f"( NCPair : {N2} --> NN0 -> "
             f"dom NCPair = {N2} )"),
            ("r3", "ax-mp", "nf r30"),
            ("r4", "eqtr3i", "r2 r3"),
            ("r5", "imaeq2i", "r4", f"( {f} \" ran `' NCPair ) = "
             f"( {f} \" {N2} )"),
            ("r6", "df-ima", "", f"( {f} \" {N2} ) = ran ( {f} |` {N2} )"),
            ("r7", "eqtri", "r1 r5"),
            ("r8", "eqtri", "r7 r6"),
            ("r9", res, "", f"( {f} |` {N2} ) : {N2} --> NN0"),
            ("r100", "frn", "", f"( ( {f} |` {N2} ) : {N2} --> NN0 -> "
             f"ran ( {f} |` {N2} ) C_ NN0 )"),
            ("r10", "ax-mp", "r9 r100"),
            ("r11", "eqsstri", "r8 r10"),
            ("x", "xpss12", "", f"( ( dom {X} C_ NN0 & ran {X} C_ NN0 ) -> "
             f"( dom {X} X. ran {X} ) C_ {N2} )"),
            ("x2", "mp2an", "d5 r11 x"),
            ("s", "sstri", "a x2"),
            ("df", df, ""),
            ("qed", "eqsstri", "df s"),
        ],
    )


prlem1stss = ncss("prlem1stss", "NC1st", "df-nc1st", "1st", "f1stres")
prlem2ndss = ncss("prlem2ndss", "NC2nd", "df-nc2nd", "2nd", "f2ndres")

prlemovcl = T(
    "prlemovcl",
    "A value of the Cantor pairing function ~ df-ncpair is a nonnegative "
    "integer or the empty set.",
    f"( A NCPair B ) e. {CC}",
    [
        ("o", "df-ov", "", "( A NCPair B ) = ( NCPair ` <. A , B >. )"),
        ("r", "fvrn0", "", "( NCPair ` <. A , B >. ) e. "
         "( ran NCPair u. { (/) } )"),
        ("e", "eqeltri", "o r"),
        ("nf", "prlemncf", ""),
        ("fr0", "frn", "", f"( NCPair : {N2} --> NN0 -> "
         "ran NCPair C_ NN0 )"),
        ("fr", "ax-mp", "nf fr0"),
        ("u", "unss1", "", f"( ran NCPair C_ NN0 -> "
         f"( ran NCPair u. {{ (/) }} ) C_ {CC} )"),
        ("u2", "ax-mp", "fr u"),
        ("s", "sseli", "u2", "( ( A NCPair B ) e. ( ran NCPair u. "
         f"{{ (/) }} ) -> ( A NCPair B ) e. {CC} )"),
        ("qed", "ax-mp", "e s"),
    ],
)

CTXB = f"( f e. {BD} & g e. {BD} )"
PVB = ppv("f", "g")
prlembnd = T(
    "prlembnd",
    "Lemma for ~ partrecex :  the set of relations from the nonnegative "
    "integers to the nonnegative integers and the empty set is closed as "
    "in ~ df-partrec .",
    pas(BD),
    [
        ("u", "ssun1", "", f"NN0 C_ {CC}"),
        ("pp", "xpss2", "", f"( NN0 C_ {CC} -> {N2} C_ {PP} )"),
        ("p", "ax-mp", "u pp"),
        ("z0", "0nn0", ""),
        ("z1a", "elun1", "", f"( 0 e. NN0 -> 0 e. {CC} )"),
        ("z1", "ax-mp", "z0 z1a"),
        ("z2a", "snssi", "", f"( 0 e. {CC} -> {{ 0 }} C_ {CC} )"),
        ("z2", "ax-mp", "z1 z2a"),
        ("z3", "xpss2", "", f"( {{ 0 }} C_ {CC} -> {ZERO} C_ {PP} )"),
        ("z4", "ax-mp", "z2 z3"),
        ("n", "nn0ex", ""),
        ("sn", "snex", "", "{ 0 } e. _V"),
        ("zx", "xpex", "n sn"),
        ("z5", "elpw", "zx", f"( {ZERO} e. {BD} <-> {ZERO} C_ {PP} )"),
        ("Z", "mpbir", "z4 z5"),
        ("s1", "peano2nn0", "", "( n e. NN0 -> ( n + 1 ) e. NN0 )"),
        ("s2", "eqid", "", f"{SUC} = {SUC}"),
        ("s3", "fmpti", "s2 s1", f"{SUC} : NN0 --> NN0"),
        ("s4a", "fssxp", "", f"( {SUC} : NN0 --> NN0 -> {SUC} C_ {N2} )"),
        ("s4", "ax-mp", "s3 s4a"),
        ("s5", "sstri", "s4 p"),
        ("sx", "mptex", "n", f"{SUC} e. _V"),
        ("s6", "elpw", "sx", f"( {SUC} e. {BD} <-> {SUC} C_ {PP} )"),
        ("SU", "mpbir", "s5 s6"),
        ("c11", "prlem1stss", ""),
        ("c12", "sstri", "c11 p"),
        ("c13", "prlemnc1ex", ""),
        ("c14", "elpw", "c13", f"( NC1st e. {BD} <-> NC1st C_ {PP} )"),
        ("C1", "mpbir", "c12 c14"),
        ("c21", "prlem2ndss", ""),
        ("c22", "sstri", "c21 p"),
        ("c23", "prlemnc2ex", ""),
        ("c24", "elpw", "c23", f"( NC2nd e. {BD} <-> NC2nd C_ {PP} )"),
        ("C2", "mpbir", "c22 c24"),
        ("vf", "vex", "", "f e. _V"),
        ("vg", "vex", "", "g e. _V"),
        ("ef", "elpw", "vf", f"( f e. {BD} <-> f C_ {PP} )"),
        ("eg", "elpw", "vg", f"( g e. {BD} <-> g C_ {PP} )"),
        ("fs", "simpl", "", f"( {CTXB} -> f e. {BD} )"),
        ("fs2", "sylib", "fs ef"),
        ("gs", "simpr", "", f"( {CTXB} -> g e. {BD} )"),
        ("gs2", "sylib", "gs eg"),
        ("dga", "dmss", "", f"( g C_ {PP} -> dom g C_ dom {PP} )"),
        ("dg", "syl", "gs2 dga"),
        ("dx", "dmxpss", "", f"dom {PP} C_ NN0"),
        ("dg2", "sstrdi", "dg dx"),
        ("rfa", "rnss", "", f"( f C_ {PP} -> ran f C_ ran {PP} )"),
        ("rf", "syl", "fs2 rfa"),
        ("rx", "rnxpss", "", f"ran {PP} C_ {CC}"),
        ("rf2", "sstrdi", "rf rx"),
        ("co1", "cossxp", "", "( f o. g ) C_ ( dom g X. ran f )"),
        ("co2", "xpss12", "", f"( ( dom g C_ NN0 & ran f C_ {CC} ) -> "
         f"( dom g X. ran f ) C_ {PP} )"),
        ("co3", "syl2anc", "dg2 rf2 co2"),
        ("co4", "sstrid", "co1 co3"),
        ("cox", "coex", "vf vg", "( f o. g ) e. _V"),
        ("co5", "elpw", "cox", f"( ( f o. g ) e. {BD} <-> "
         f"( f o. g ) C_ {PP} )"),
        ("CO", "sylibr", "co4 co5"),
        ("pv", "prpairval", "", f"( ( f e. _V & g e. _V ) -> "
         f"( f prPair g ) = {PVB} )"),
        ("pv2", "mp2an", "vf vg pv"),
        ("pc", "prlemovcl", "", f"( ( f ` n ) NCPair ( g ` n ) ) e. {CC}"),
        ("pc2", "a1i", "pc", f"( n e. ( dom f i^i dom g ) -> "
         f"( ( f ` n ) NCPair ( g ` n ) ) e. {CC} )"),
        ("pq", "eqid", "", f"{PVB} = {PVB}"),
        ("pf", "fmpti", "pq pc2", f"{PVB} : ( dom f i^i dom g ) --> {CC}"),
        ("pfa", "fssxp", "", f"( {PVB} : ( dom f i^i dom g ) --> {CC} -> "
         f"{PVB} C_ ( ( dom f i^i dom g ) X. {CC} ) )"),
        ("pfs", "ax-mp", "pf pfa"),
        ("dfa", "dmss", "", f"( f C_ {PP} -> dom f C_ dom {PP} )"),
        ("df1", "syl", "fs2 dfa"),
        ("df2", "sstrdi", "df1 dx"),
        ("pi", "ssinss1", "", "( dom f C_ NN0 -> "
         "( dom f i^i dom g ) C_ NN0 )"),
        ("pi2", "syl", "df2 pi"),
        ("px", "xpss1", "", f"( ( dom f i^i dom g ) C_ NN0 -> "
         f"( ( dom f i^i dom g ) X. {CC} ) C_ {PP} )"),
        ("px2", "syl", "pi2 px"),
        ("p3", "sstrid", "pfs px2"),
        ("p4", "eqsstrid", "pv2 p3"),
        ("pox", "ovex", "", "( f prPair g ) e. _V"),
        ("p5", "elpw", "pox", f"( ( f prPair g ) e. {BD} <-> "
         f"( f prPair g ) C_ {PP} )"),
        ("PA", "sylibr", "p4 p5"),
        ("rc1", "prrecss", "", f"( f prRec g ) C_ {N2}"),
        ("rc2", "sstri", "rc1 p"),
        ("rcx", "ovex", "", "( f prRec g ) e. _V"),
        ("rc3", "elpw", "rcx", f"( ( f prRec g ) e. {BD} <-> "
         f"( f prRec g ) C_ {PP} )"),
        ("rc4", "mpbir", "rc2 rc3"),
        ("RC", "a1i", "rc4", f"( {CTXB} -> ( f prRec g ) e. {BD} )"),
        ("Q", "3jca", "CO PA RC"),
        ("Qg", "ralrimiva", "Q", f"( f e. {BD} -> A. g e. {BD} "
         f"{q('f', 'g', BD)} )"),
        ("m1", "prminss", "", f"( prMin ` f ) C_ {N2}"),
        ("m2", "sstri", "m1 p"),
        ("mx", "fvex", "", "( prMin ` f ) e. _V"),
        ("m3", "elpw", "mx", f"( ( prMin ` f ) e. {BD} <-> "
         f"( prMin ` f ) C_ {PP} )"),
        ("m4", "mpbir", "m2 m3"),
        ("m5", "a1i", "m4", f"( f e. {BD} -> ( prMin ` f ) e. {BD} )"),
        ("fj", "jca", "m5 Qg"),
        ("fr", "rgen", "fj"),
        ("t1", "pm3.2i", "Z SU"),
        ("t2", "pm3.2i", "C1 C2"),
        ("qed", "3pm3.2i", "t1 t2 fr"),
    ],
    dv=["$d f g n $."],
)

BDX = [
    ("b1", "nn0ex", ""),
    ("b2", "snex", "", "{ (/) } e. _V"),
    ("b3", "unex", "b1 b2", f"{CC} e. _V"),
    ("b4", "xpex", "b1 b3", f"{PP} e. _V"),
    ("bx", "pwex", "b4", f"{BD} e. _V"),
]
partrecex = T(
    "partrecex",
    "The class of partial recursive functions ~ df-partrec is a set.  Its "
    "members are relations from the nonnegative integers to the "
    "nonnegative integers and the empty set, see ~ prlembnd .",
    "PartRec e. _V",
    BDX + [
        ("b", "prlembnd", "", pas(BD)),
        ("m", "partrecmin", "", f"( ( {BD} e. _V & {pas(BD)} ) -> "
         f"PartRec C_ {BD} )"),
        ("m2", "mp2an", "bx b m"),
        ("s", "ssex", "bx", f"( PartRec C_ {BD} -> PartRec e. _V )"),
        ("qed", "ax-mp", "m2 s"),
    ],
    dv=["$d f g n $."],
)

primrecsspartrec = T(
    "primrecsspartrec",
    "Every primitive recursive function is partial recursive.",
    "PrimRec C_ PartRec",
    [
        ("x", "partrecex", ""),
        ("a1", "partrec0", ""),
        ("a2", "partrecsuc", "", f"{SUC} e. PartRec"),
        ("a", "pm3.2i", "a1 a2"),
        ("b1", "partrec1st", ""),
        ("b2", "partrec2nd", ""),
        ("b", "pm3.2i", "b1 b2"),
    ] + [
        (f"c{i}", f"partrec{t}", "", "( ( f e. PartRec & g e. PartRec ) -> "
         f"( f {op} g ) e. PartRec )")
        for i, (t, op, _, _) in enumerate(OPS)
    ] + [
        ("c4", "3jca", "c0 c1 c2"),
        ("c", "rgen2", "c4"),
        ("p", "3pm3.2i", "a b c"),
        ("m", "primrecmin", "", f"( ( PartRec e. _V & {prs('PartRec')} ) "
         "-> PrimRec C_ PartRec )"),
        ("qed", "mp2an", "x p m"),
    ],
    dv=["$d f g n $."],
)

primrecpartrec = T(
    "primrecpartrec",
    "A primitive recursive function is partial recursive.",
    "( F e. PrimRec -> F e. PartRec )",
    [("a", "primrecsspartrec", ""),
     ("qed", "sseli", "a", "( F e. PrimRec -> F e. PartRec )")],
)

primrecex = T(
    "primrecex",
    "The class of primitive recursive functions ~ df-primrec is a set.",
    "PrimRec e. _V",
    [
        ("a", "partrecex", ""),
        ("b", "primrecsspartrec", ""),
        ("c", "ssex", "a", "( PrimRec C_ PartRec -> PrimRec e. _V )"),
        ("qed", "ax-mp", "b c"),
    ],
)


def ind(label, cls, cond, mint, ex, part):
    S = f"{{ x e. {cls} | ph }}"
    pre = "primrec" if cls == "PrimRec" else "partrec"
    hy = [
        ("1", f"( x = {ZERO} -> ( ph <-> ps ) )"),
        ("2", f"( x = {SUC} -> ( ph <-> ch ) )"),
        ("3", "( x = NC1st -> ( ph <-> th ) )"),
        ("4", "( x = NC2nd -> ( ph <-> ta ) )"),
        ("5", "( x = f -> ( ph <-> et ) )"),
        ("6", "( x = g -> ( ph <-> ze ) )"),
        ("7", "( x = ( f o. g ) -> ( ph <-> si ) )"),
        ("8", "( x = ( f prPair g ) -> ( ph <-> rh ) )"),
        ("9", "( x = ( f prRec g ) -> ( ph <-> mu ) )"),
    ]
    if part:
        hy.append(("10", "( x = ( prMin ` f ) -> ( ph <-> ka ) )"))
    hy += [
        ("11", "( x = F -> ( ph <-> la ) )"),
        ("12", "ps"), ("13", "ch"), ("14", "th"), ("15", "ta"),
        ("16", f"( ( ( f e. {cls} & g e. {cls} ) & ( et & ze ) ) -> si )"),
        ("17", f"( ( ( f e. {cls} & g e. {cls} ) & ( et & ze ) ) -> rh )"),
        ("18", f"( ( ( f e. {cls} & g e. {cls} ) & ( et & ze ) ) -> mu )"),
    ]
    if part:
        hy.append(("19", f"( ( f e. {cls} & et ) -> ka )"))
    st = [("ex", ex, ""), ("sx", "rabex", "ex", f"{S} e. _V")]
    for h, b, a, t, w in [("1", "12", ZERO, "0", "ps"),
                          ("2", "13", SUC, "suc", "ch"),
                          ("3", "14", "NC1st", "1st", "th"),
                          ("4", "15", "NC2nd", "2nd", "ta")]:
        st += [
            (f"e{h}", "elrab", h, f"( {a} e. {S} <-> ( {a} e. {cls} & "
             f"{w} ) )"),
            (f"t{h}", pre + t, "", f"{a} e. {cls}"),
            (f"B{h}", "mpbir2an", f"t{h} {b} e{h}"),
        ]
    ctx = f"( f e. {S} & g e. {S} )"
    st += [
        ("fe", "elrab", "5", f"( f e. {S} <-> ( f e. {cls} & et ) )"),
        ("ge", "elrab", "6", f"( g e. {S} <-> ( g e. {cls} & ze ) )"),
        ("f1", "simpl", "", f"( {ctx} -> f e. {S} )"),
        ("f2", "sylib", "f1 fe"),
        ("g1", "simpr", "", f"( {ctx} -> g e. {S} )"),
        ("g2", "sylib", "g1 ge"),
        ("fp", "simpld", "f2"),
        ("gp", "simpld", "g2"),
        ("fw", "simprd", "f2"),
        ("gw", "simprd", "g2"),
        ("pp", "jca", "fp gp"),
        ("ee", "jca", "fw gw"),
    ]
    for h, op, t, w, hs in [("7", "o.", "co", "si", "16"),
                            ("8", "prPair", "pair", "rh", "17"),
                            ("9", "prRec", "rec", "mu", "18")]:
        X = f"( f {op} g )"
        st += [
            (f"c{h}", pre + t, "", f"( ( f e. {cls} & g e. {cls} ) -> "
             f"{X} e. {cls} )"),
            (f"d{h}", "syl", f"pp c{h}"),
            (f"w{h}", "syl2anc", f"pp ee {hs}"),
            (f"j{h}", "jca", f"d{h} w{h}"),
            (f"r{h}", "elrab", h, f"( {X} e. {S} <-> ( {X} e. {cls} & "
             f"{w} ) )"),
            (f"O{h}", "sylibr", f"j{h} r{h}"),
        ]
    st += [("Q", "3jca", "O7 O8 O9")]
    if part:
        M = "( prMin ` f )"
        st += [
            ("Q2", "ralrimiva", "Q", f"( f e. {S} -> A. g e. {S} "
             f"{q('f', 'g', S)} )"),
            ("mi", "biimpi", "fe"),
            ("mc", "partrecmin1", "", f"( f e. {cls} -> {M} e. {cls} )"),
            ("mp", "simpl", "", f"( ( f e. {cls} & et ) -> f e. {cls} )"),
            ("md", "syl", "mp mc"),
            ("mj", "jca", "md 19"),
            ("mr", "elrab", "10", f"( {M} e. {S} <-> ( {M} e. {cls} & "
             "ka ) )"),
            ("mk", "sylibr", "mj mr"),
            ("ml", "syl", "mi mk"),
            ("fj", "jca", "ml Q2"),
            ("Q3", "rgen", "fj"),
        ]
    else:
        st += [("Q3", "rgen2", "Q")]
    st += [
        ("u1", "pm3.2i", "B1 B2"),
        ("u2", "pm3.2i", "B3 B4"),
        ("cl", "3pm3.2i", "u1 u2 Q3"),
        ("m", mint, "", f"( ( {S} e. _V & {cond(S)} ) -> {cls} C_ {S} )"),
        ("m2", "mp2an", "sx cl m"),
        ("i", "sseli", "m2", f"( F e. {cls} -> F e. {S} )"),
        ("ie", "elrab", "11", f"( F e. {S} <-> ( F e. {cls} & la ) )"),
        ("i2", "sylib", "i ie"),
        ("qed", "simprd", "i2"),
    ]
    wffs = "ps ch th ta et ze si rh mu la" + (" ka" if part else "")
    return T(
        label,
        f"Induction on ` {cls} ` :  a property that holds for the basic "
        "functions and is preserved by the operations of "
        f"~ df-{cls.lower()} holds for every member.  Compare ~ nn0ind .",
        f"( F e. {cls} -> la )", st,
        dv=["$d f g n x $.", "$d f g ph $.", "$d x F $."]
        + [f"$d x {w} $." for w in wffs.split()],
        hyps=hy,
    )


primrecind = ind("primrecind", "PrimRec", prs, "primrecmin", "primrecex",
                 False)
partrecind = ind("partrecind", "PartRec", pas, "partrecmin", "partrecex",
                 True)

ALL = [
    prlemncex, prlemnc1ex, prlemnc2ex, prlemncf,
    prpairval, prpairfn, prpairfv,
    prrecval, prrecss, prrecfun, prrecdmss, prrecrnss,
    prminval, prminss, prlemmin, prminfun, prmindmss, prminrnss,
    prpairex, prrecex, prminex,
    elprimrec, *primbases, primrecopcl, *primops, primrecmin,
    elpartrec, *partbases, partrecopcl, *partops, partrecmin1, partrecmin,
    prlem1stss, prlem2ndss, prlemovcl, prlembnd, partrecex,
    primrecsspartrec, primrecpartrec, primrecex, primrecind, partrecind,
]
