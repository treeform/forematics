"""Turing computable functions are partial recursive:  a machine run is
simulated on coded configurations by primitive recursive step, halting,
input and output functions, and ~ primrecrun turns the simulation into a
partial recursive function."""
import textwrap

AUTHOR = "opus"


def norm(s):
    """Normalizes spacing and writes conjunctions."""
    return " ".join(s.replace("&", "/\\").split())


SETVARS = "a b c i j k l p q t u v w x y z m n".split()


def dvauto(text, classes):
    """Distinct variable lines:  every setvar in the text distinct from the
    other setvars and from the listed class and wff variables in it."""
    toks = set(text.split())
    sv = [s for s in SETVARS if s in toks]
    cl = [c for c in classes.split() if c in toks]
    out = []
    if len(sv) > 1:
        out.append(f"$d {' '.join(sv)} $.")
    for c in cl:
        if sv:
            out.append(f"$d {' '.join(sv)} {c} $.")
    return out


CLASSES = "ph A B F G H K M O R S V D L T I"


def T(label, text, concl, steps, dv=None, hyps=()):
    """Packs one theorem, adding ` |- ` to formulas.  A step whose hypothesis
    names are not earlier steps or hypotheses gets a step of its own (a
    closed theorem)."""
    names = set(h[0] for h in hyps)
    out = []
    for st in steps:
        for r in st[2].split():
            if r not in names:
                out.append((r, r, ""))
                names.add(r)
        if len(st) > 3:
            out.append((st[0], st[1], st[2], "|- " + norm(st[3])))
        else:
            out.append(st)
        names.add(st[0])
    hy = []
    for n, h in hyps:
        n2 = n
        for extra in [""] + list("123456789"):
            n2 = n + extra
            lines = textwrap.wrap(
                f"{label}.{n2} $e |- {norm(h)} $.", 75,
                break_long_words=False, break_on_hyphens=False)
            if all(len(x) <= 73 for x in lines[1:]):
                break
        if n2 != n:
            out = [(st[0], st[1], " ".join(n2 if r == n else r
                                            for r in st[2].split()))
                   + tuple(st[3:]) for st in out]
        hy.append((n2, "|- " + norm(h)))
    if dv is None:
        alltext = norm(concl) + " " + " ".join(
            norm(s[3]) for s in steps if len(s) > 3) + " " + " ".join(
            h for _, h in hy)
        dv = dvauto(alltext, CLASSES)
    return dict(
        label=label, lean=None, text=text, hyps=hy,
        concl="|- " + norm(concl), steps=out, dvlines=list(dv),
    )


MPO = "( u e. _V , v e. _V |-> ( S ` u ) )"


def IT(a, k):
    """The ` k ` -fold iterate of ` S ` at ` a ` ."""
    return f"( seq 0 ( {MPO} , ( NN0 X. {{ {a} }} ) ) ` {k} )"


def FX(e):
    return f"( F ` {e} )"


def NZA(k):
    return f"A. j e. ( 0 ..^ {k} ) ( H ` {IT('A', 'j')} ) =/= 0"


FA = "( F ` A )"
TR = "( t* ` R )"
HX = "( ( H ` x ) = 0 <-> -. ( F ` x ) e. dom R )"
TX = "( ( H ` x ) =/= 0 -> ( F ` x ) R ( F ` ( S ` x ) ) )"
GX = "( G ` ( F ` x ) ) = ( O ` x )"
HG = [
    ("v", "( ph -> R e. V )"),
    ("f", "( ph -> Fun R )"),
    ("s", "( ph -> S : NN0 --> NN0 )"),
    ("a", "( ph -> A e. NN0 )"),
    ("h", f"( ph -> A. x e. NN0 {HX} )"),
    ("t", f"( ph -> A. x e. NN0 {TX} )"),
]


def hY(y):
    return f"( ( H ` {y} ) = 0 <-> -. ( F ` {y} ) e. dom R )"


def tY(y):
    return f"( ( H ` {y} ) =/= 0 -> ( F ` {y} ) R ( F ` ( S ` {y} ) ) )"


def gY(y):
    return f"( G ` ( F ` {y} ) ) = ( O ` {y} )"


def subH(tag, y):
    return [
        (f"{tag}a", "fveq2", "", f"( x = {y} -> ( H ` x ) = ( H ` {y} ) )"),
        (f"{tag}b", "eqeq1d", f"{tag}a", f"( x = {y} -> ( ( H ` x ) = 0 "
         f"<-> ( H ` {y} ) = 0 ) )"),
        (f"{tag}c", "fveq2", "", f"( x = {y} -> ( F ` x ) = ( F ` {y} ) )"),
        (f"{tag}d", "eleq1d", f"{tag}c", f"( x = {y} -> ( ( F ` x ) e. dom R "
         f"<-> ( F ` {y} ) e. dom R ) )"),
        (f"{tag}e", "notbid", f"{tag}d"),
        (tag, "bibi12d", f"{tag}b {tag}e"),
    ]


def subT(tag, y):
    return [
        (f"{tag}a", "fveq2", "", f"( x = {y} -> ( H ` x ) = ( H ` {y} ) )"),
        (f"{tag}b", "neeq1d", f"{tag}a", f"( x = {y} -> ( ( H ` x ) =/= 0 "
         f"<-> ( H ` {y} ) =/= 0 ) )"),
        (f"{tag}c", "fveq2", "", f"( x = {y} -> ( F ` x ) = ( F ` {y} ) )"),
        (f"{tag}d", "fveq2", "", f"( x = {y} -> ( S ` x ) = ( S ` {y} ) )"),
        (f"{tag}e", "fveq2d", f"{tag}d", f"( x = {y} -> ( F ` ( S ` x ) ) = "
         f"( F ` ( S ` {y} ) ) )"),
        (f"{tag}f", "breq12d", f"{tag}c {tag}e", f"( x = {y} -> ( ( F ` x ) "
         f"R ( F ` ( S ` x ) ) <-> ( F ` {y} ) R ( F ` ( S ` {y} ) ) ) )"),
        (tag, "imbi12d", f"{tag}b {tag}f"),
    ]


def subG(tag, y):
    return [
        (f"{tag}a", "fveq2", "", f"( x = {y} -> ( F ` x ) = ( F ` {y} ) )"),
        (f"{tag}b", "fveq2d", f"{tag}a", f"( x = {y} -> ( G ` ( F ` x ) ) = "
         f"( G ` ( F ` {y} ) ) )"),
        (f"{tag}c", "fveq2", "", f"( x = {y} -> ( O ` x ) = ( O ` {y} ) )"),
        (tag, "eqeq12d", f"{tag}b {tag}c"),
    ]


def inst(tag, ctx, kind, y, hall, ynn):
    """Steps ` tag ` :  ` ( ctx -> phi(y) ) ` from ` hall ` :
    ` ( ctx -> A. x e. NN0 phi(x) ) ` and ` ynn ` : ` ( ctx -> y e. NN0 ) ` ."""
    sub, fx, fy = {
        "h": (subH, HX, hY(y)), "t": (subT, TX, tY(y)),
        "g": (subG, GX, gY(y)),
    }[kind]
    return sub(f"{tag}q", y) + [
        (f"{tag}r", "rspcv", f"{tag}q", f"( {y} e. NN0 -> ( A. x e. NN0 {fx} "
         f"-> {fy} ) )"),
        (f"{tag}s", "syl", f"{ynn} {tag}r"),
        (tag, "mpd", f"{hall} {tag}s"),
    ]


def ctxhyps(tag, ctx, cph):
    """Steps ` tag<h> ` : ` ( ctx -> ... ) ` for every hypothesis in ` HG `
    from ` cph ` : ` ( ctx -> ph ) ` ."""
    return [(f"{tag}{n}", "syl", f"{cph} {n}") for n, _ in HG]


def PHI(k):
    return (f"( {NZA(k)} -> ( {FA} = {FX(IT('A', k))} \\/ {FA} {TR} "
            f"{FX(IT('A', k))} ) )")


def phieq(tag, v):
    """Steps ` tag ` : ` ( w = v -> ( PHI(w) <-> PHI(v) ) ) ` ."""
    return [
        (f"{tag}a", "oveq2", "", f"( w = {v} -> ( 0 ..^ w ) = ( 0 ..^ {v} ) )"),
        (f"{tag}b", "raleqdv", f"{tag}a", f"( w = {v} -> ( {NZA('w')} <-> "
         f"{NZA(v)} ) )"),
        (f"{tag}c", "fveq2", "", f"( w = {v} -> {IT('A', 'w')} = "
         f"{IT('A', v)} )"),
        (f"{tag}c2", "fveq2d", f"{tag}c", f"( w = {v} -> {FX(IT('A', 'w'))} = "
         f"{FX(IT('A', v))} )"),
        (f"{tag}d", "eqeq2d", f"{tag}c2", f"( w = {v} -> ( {FA} = "
         f"{FX(IT('A', 'w'))} <-> {FA} = {FX(IT('A', v))} ) )"),
        (f"{tag}e", "breq2d", f"{tag}c2", f"( w = {v} -> ( {FA} {TR} "
         f"{FX(IT('A', 'w'))} <-> {FA} {TR} {FX(IT('A', v))} ) )"),
        (f"{tag}f", "orbi12d", f"{tag}d {tag}e"),
        (tag, "imbi12d", f"{tag}b {tag}f"),
    ]


RV = "( R e. V & Rel R )"
Y1 = "( y + 1 )"
ITY, ITY1 = IT("A", "y"), IT("A", Y1)
FY, FY1 = FX(ITY), FX(ITY1)
ST = f"( ( ( ph & y e. NN0 ) & {PHI('y')} ) & {NZA(Y1)} )"

priterimlem1 = T(
    "priterimlem1",
    "Lemma for ~ priterimhalt :  if no iterate of ` S ` at ` A ` below "
    "` K ` has halted, the image under ` F ` of the ` K ` -th iterate is "
    "reached from the image of ` A ` in the relation ` R ` .",
    f"( ( ph & K e. NN0 ) -> {PHI('K')} )",
    phieq("i1", "0") + phieq("i2", "y") + phieq("i3", Y1) + phieq("i4", "K")
    + [
        ("b2", "priterval0", "", f"( A e. NN0 -> {IT('A', '0')} = A )"),
        ("b3", "syl", "a b2"),
        ("b3f", "fveq2d", "b3", f"( ph -> {FX(IT('A', '0'))} = {FA} )"),
        ("b4", "eqcomd", "b3f"),
        ("b5", "orcd", "b4", f"( ph -> ( {FA} = {FX(IT('A', '0'))} \\/ "
         f"{FA} {TR} {FX(IT('A', '0'))} ) )"),
        ("b6", "a1d", "b5", f"( ph -> {PHI('0')} )"),
        ("s1", "simpllr", "", f"( {ST} -> y e. NN0 )"),
        ("s2", "simplll", "", f"( {ST} -> ph )"),
    ] + ctxhyps("g", ST, "s2") + [
        ("s5", "priterlemsplit", "", f"( y e. NN0 -> ( {NZA(Y1)} <-> "
         f"( {NZA('y')} & ( H ` {ITY} ) =/= 0 ) ) )"),
        ("s6", "syl", "s1 s5"),
        ("s7", "simpr", "", f"( {ST} -> {NZA(Y1)} )"),
        ("s8", "mpbid", "s7 s6"),
        ("s9", "simpld", "s8"),
        ("s10", "simprd", "s8"),
        ("s11", "simplr", "", f"( {ST} -> {PHI('y')} )"),
        ("s12", "mpd", "s9 s11"),
        ("s13", "pritercl", "", f"( ( S : NN0 --> NN0 & A e. NN0 & y e. NN0 ) "
         f"-> {ITY} e. NN0 )"),
        ("s14", "syl3anc", "gs ga s1 s13"),
    ] + inst("s15", ST, "t", ITY, "gt", "s14") + [
        ("s16", "mpd", "s10 s15"),
        ("s19", "pritervalsuc", "", f"( y e. NN0 -> {ITY1} = ( S ` {ITY} ) )"),
        ("s20", "syl", "s1 s19"),
        ("s21", "fveq2d", "s20", f"( {ST} -> {FY1} = ( F ` ( S ` {ITY} ) ) )"),
        ("s22", "breq2d", "s21", f"( {ST} -> ( {FY} R {FY1} <-> {FY} R "
         f"( F ` ( S ` {ITY} ) ) ) )"),
        ("s25", "mpbird", "s16 s22"),
        ("s26a", "funrel", "", "( Fun R -> Rel R )"),
        ("s26b", "syl", "gf s26a"),
        ("s26", "jca", "gv s26b"),
        ("d1", "rtrclbr1", "", f"( ( {RV} & {FA} R {FY1} ) -> {FA} {TR} {FY1} )"),
        ("d2a", "adantr", "s25", f"( ( {ST} & {FA} = {FY} ) -> {FY} R {FY1} )"),
        ("d2b", "simpr", "", f"( ( {ST} & {FA} = {FY} ) -> {FA} = {FY} )"),
        ("d2c", "breq1d", "d2b", f"( ( {ST} & {FA} = {FY} ) -> ( {FA} R {FY1} "
         f"<-> {FY} R {FY1} ) )"),
        ("d2", "mpbird", "d2a d2c"),
        ("d3", "adantr", "s26", f"( ( {ST} & {FA} = {FY} ) -> {RV} )"),
        ("d4", "syl2anc", "d3 d2 d1"),
        ("d5", "ex", "d4"),
        ("e1", "rtrclstepr", "", f"( ( {RV} & {FA} {TR} {FY} & {FY} R {FY1} ) "
         f"-> {FA} {TR} {FY1} )"),
        ("e2", "adantr", "s26", f"( ( {ST} & {FA} {TR} {FY} ) -> {RV} )"),
        ("e3", "simpr", "", f"( ( {ST} & {FA} {TR} {FY} ) -> {FA} {TR} {FY} )"),
        ("e4", "adantr", "s25", f"( ( {ST} & {FA} {TR} {FY} ) -> {FY} R {FY1} )"),
        ("e5", "syl3anc", "e2 e3 e4 e1"),
        ("e6", "ex", "e5"),
        ("s27", "jaod", "d5 e6"),
        ("s28", "mpd", "s12 s27"),
        ("s29", "olcd", "s28", f"( {ST} -> ( {FA} = {FY1} \\/ {FA} {TR} "
         f"{FY1} ) )"),
        ("s30", "ex", "s29"),
        ("qed", "nn0indd", "i1 i2 i3 i4 b6 s30"),
    ],
    hyps=HG,
)



def CJ(w, k):
    return f"( {w} = {FX(IT('A', k))} & {NZA(k)} )"


def PSI(w):
    return f"E. k e. NN0 {CJ(w, 'k')}"


def kq(tag, w, v, k="k"):
    """Steps ` tag ` : ` ( k = v -> ( CJ(w, k) <-> CJ(w, v) ) ) ` ."""
    return [
        (f"{tag}a", "fveq2", "", f"( {k} = {v} -> {IT('A', k)} = "
         f"{IT('A', v)} )"),
        (f"{tag}a2", "fveq2d", f"{tag}a", f"( {k} = {v} -> {FX(IT('A', k))} = "
         f"{FX(IT('A', v))} )"),
        (f"{tag}b", "eqeq2d", f"{tag}a2", f"( {k} = {v} -> ( {w} = "
         f"{FX(IT('A', k))} <-> {w} = {FX(IT('A', v))} ) )"),
        (f"{tag}c", "oveq2", "", f"( {k} = {v} -> ( 0 ..^ {k} ) = "
         f"( 0 ..^ {v} ) )"),
        (f"{tag}d", "raleqdv", f"{tag}c", f"( {k} = {v} -> ( {NZA(k)} <-> "
         f"{NZA(v)} ) )"),
        (tag, "anbi12d", f"{tag}b {tag}d"),
    ]


def weq(tag, w, v, th="eqeq1"):
    """Steps ` tag ` : ` ( w = v -> ( PSI(w) <-> PSI(v) ) ) ` ."""
    return [
        (f"{tag}a", th, "", f"( {w} = {v} -> ( {w} = {FX(IT('A', 'k'))} <-> "
         f"{v} = {FX(IT('A', 'k'))} ) )"),
        (f"{tag}b", "anbi1d", f"{tag}a", f"( {w} = {v} -> ( {CJ(w, 'k')} <-> "
         f"{CJ(v, 'k')} ) )"),
        (tag, "rexbidv", f"{tag}b", f"( {w} = {v} -> ( {PSI(w)} <-> "
         f"{PSI(v)} ) )"),
    ]


HJ = f"( H ` {IT('A', 'j')} ) =/= 0"
CT = f"( ph & {FA} {TR} B )"
C4 = f"( ( ( {CT} & y R z ) & l e. NN0 ) & {CJ('y', 'l')} )"
L1 = "( l + 1 )"
ITL, ITL1 = IT("A", "l"), IT("A", L1)
FL, FL1 = FX(ITL), FX(ITL1)
OR = f"( {FA} = B \\/ {FA} {TR} B )"

priterimlem2 = T(
    "priterimlem2",
    "Lemma for ~ priterimhalt :  every element that is the image of ` A ` "
    "under ` F ` or reached from it in the functional relation ` R ` is the "
    "image of an iterate of ` S ` at ` A ` , and the earlier iterates have "
    "not halted.",
    f"( ph -> ( {OR} -> {PSI('B')} ) )",
    [
        ("z1", "priterval0", "", f"( A e. NN0 -> {IT('A', '0')} = A )"),
        ("z2", "syl", "a z1"),
        ("z3", "fveq2d", "z2", f"( ph -> {FX(IT('A', '0'))} = {FA} )"),
        ("z4", "eqcomd", "z3"),
        ("z5", "fzo0", "", "( 0 ..^ 0 ) = (/)"),
        ("z6", "raleqi", "z5", f"( {NZA('0')} <-> A. j e. (/) {HJ} )"),
        ("z7", "ral0", "", f"A. j e. (/) {HJ}"),
        ("z8", "mpbir", "z7 z6"),
        ("z9", "a1i", "z8", f"( ph -> {NZA('0')} )"),
        ("z10", "jca", "z4 z9"),
    ] + kq("zq", FA, "0") + [
        ("z11", "rspcev", "zq", f"( ( 0 e. NN0 & {CJ(FA, '0')} ) -> "
         f"{PSI(FA)} )"),
        ("z12", "0nn0", ""),
        ("z13", "sylancr", "z12 z10 z11"),
    ] + weq("z14", FA, "B") + [
        ("z15", "biimpcd", "z14"),
        ("z16", "syl", "z13 z15"),
        ("c0", "simpl", "", f"( {CT} -> ph )"),
    ] + ctxhyps("k", CT, "c0") + [
        ("h1a", "funrel", "", "( Fun R -> Rel R )"),
        ("h1", "syl", "kf h1a"),
        ("h2", "fvex", "", f"{FA} e. _V"),
        ("h2a", "a1i", "h2", f"( {CT} -> {FA} e. _V )"),
        ("t1", "relrtrclfv", "", f"( {RV} -> Rel {TR} )"),
        ("t2", "syl2anc", "kv h1 t1"),
        ("t3", "simpr", "", f"( {CT} -> {FA} {TR} B )"),
        ("t4", "brrelex2", "", f"( ( Rel {TR} & {FA} {TR} B ) -> B e. _V )"),
        ("h3", "syl2anc", "t2 t3 t4"),
    ] + weq("h4", "w", FA) + weq("h5", "w", "z") + weq("h6", "w", "y")
    + weq("h7", "z", "B") + [
        ("h8", "adantr", "z13", f"( {CT} -> {PSI(FA)} )"),
        ("c1", "simp-4l", "", f"( {C4} -> ph )"),
    ] + ctxhyps("m", C4, "c1") + [
        ("c2", "simpllr", "", f"( {C4} -> y R z )"),
        ("c7", "simpr", "", f"( {C4} -> {CJ('y', 'l')} )"),
        ("c8", "simpld", "c7"),
        ("c9", "simprd", "c7"),
        ("c11", "simplr", "", f"( {C4} -> l e. NN0 )"),
        ("c12", "pritercl", "", f"( ( S : NN0 --> NN0 & A e. NN0 & l e. NN0 ) "
         f"-> {ITL} e. NN0 )"),
        ("c13", "syl3anc", "ms ma c11 c12"),
        ("c14", "syl", "mf h1a"),
        ("c15", "releldm", "", "( ( Rel R & y R z ) -> y e. dom R )"),
        ("c16", "syl2anc", "c14 c2 c15"),
        ("c17", "eleq1d", "c8", f"( {C4} -> ( y e. dom R <-> {FL} e. dom R ) )"),
        ("c18", "mpbid", "c16 c17"),
    ] + inst("c19", C4, "h", ITL, "mh", "c13") + [
        ("c20", "con2bid", "c19"),
        ("c21", "mpbid", "c18 c20"),
        ("c22", "df-ne", "", f"( ( H ` {ITL} ) =/= 0 <-> -. ( H ` {ITL} ) = 0 )"),
        ("c23", "sylibr", "c21 c22"),
    ] + inst("c24", C4, "t", ITL, "mt", "c13") + [
        ("c25", "mpd", "c23 c24"),
        ("c26", "pritervalsuc", "", f"( l e. NN0 -> {ITL1} = ( S ` {ITL} ) )"),
        ("c27", "syl", "c11 c26"),
        ("c28", "fveq2d", "c27", f"( {C4} -> {FL1} = ( F ` ( S ` {ITL} ) ) )"),
        ("c29", "breq2d", "c28", f"( {C4} -> ( {FL} R {FL1} <-> {FL} R "
         f"( F ` ( S ` {ITL} ) ) ) )"),
        ("c30", "mpbird", "c25 c29"),
        ("c31", "funbrfv", "", f"( Fun R -> ( {FL} R {FL1} -> "
         f"( R ` {FL} ) = {FL1} ) )"),
        ("c32", "sylc", "mf c30 c31"),
        ("c33", "breq1d", "c8", f"( {C4} -> ( y R z <-> {FL} R z ) )"),
        ("c34", "mpbid", "c2 c33"),
        ("c35", "funbrfv", "", f"( Fun R -> ( {FL} R z -> ( R ` {FL} ) = z ) )"),
        ("c36", "sylc", "mf c34 c35"),
        ("c37", "eqtr3d", "c36 c32"),
        ("c38", "priterlemsplit", "", f"( l e. NN0 -> ( {NZA(L1)} <-> "
         f"( {NZA('l')} & ( H ` {ITL} ) =/= 0 ) ) )"),
        ("c39", "syl", "c11 c38"),
        ("c40", "jca", "c9 c23"),
        ("c41", "mpbird", "c40 c39"),
        ("c42", "jca", "c37 c41"),
        ("c43", "peano2nn0", "", f"( l e. NN0 -> {L1} e. NN0 )"),
        ("c44", "syl", "c11 c43"),
    ] + kq("q1", "z", L1) + [
        ("c45", "rspcev", "q1", f"( ( {L1} e. NN0 & {CJ('z', L1)} ) -> "
         f"{PSI('z')} )"),
        ("c46", "syl2anc", "c44 c42 c45"),
        ("c47", "ex", "c46"),
        ("c48", "rexlimdva", "c47"),
    ] + kq("q2", "y", "l") + [
        ("c49", "cbvrexvw", "q2", f"( {PSI('y')} <-> E. l e. NN0 "
         f"{CJ('y', 'l')} )"),
        ("c50", "biimtrid", "c49 c48"),
        ("h9", "ex", "c50"),
        ("ri", "rtrclind", "h1 h2a h3 h4 h5 h6 h7 h8 h9",
         f"( {CT} -> ( {FA} {TR} B -> {PSI('B')} ) )"),
        ("r2", "mpd", "t3 ri"),
        ("r3", "ex", "r2"),
        ("qed", "jaod", "z16 r3"),
    ],
    hyps=HG,
)


ITK = IT("A", "k")
FK = FX(ITK)
HK0 = f"( H ` {ITK} ) = 0"
CJ3 = f"( B = {FK} & {HK0} & {NZA('k')} )"
NB = "-. B e. dom R"
K6 = f"( ( ( ph & {NB} ) & k e. NN0 ) & {CJ('B', 'k')} )"
K7 = f"( ( ph & k e. NN0 ) & {CJ3} )"

priterimhalt = T(
    "priterimhalt",
    "Simulation of a functional relation ` R ` by iteration:  if ` F ` "
    "maps every ` x ` with ` ( H `` x ) =/= 0 ` to an element related by "
    "` R ` to the image of ` ( S `` x ) ` , and ` ( H `` x ) = 0 ` exactly "
    "when the image of ` x ` is not in the domain of ` R ` , then the "
    "halted elements reached from ` ( F `` A ) ` are the images of the "
    "iterates of ` S ` at ` A ` at the first halting time.",
    f"( ph -> ( ( {OR} & {NB} ) <-> E. k e. NN0 {CJ3} ) )",
    [
        ("a1", "priterimlem2", "v f s a h t", f"( ph -> ( {OR} -> "
         f"{PSI('B')} ) )"),
        ("a2", "imp", "a1"),
        ("a3", "adantrr", "a2", f"( ( ph & ( {OR} & {NB} ) ) -> {PSI('B')} )"),
        ("b1", "simplll", "", f"( {K6} -> ph )"),
    ] + ctxhyps("m", K6, "b1") + [
        ("b2", "simpllr", "", f"( {K6} -> {NB} )"),
        ("b3", "simpr", "", f"( {K6} -> {CJ('B', 'k')} )"),
        ("b4", "simpld", "b3"),
        ("b5", "simprd", "b3"),
        ("b6", "eleq1d", "b4", f"( {K6} -> ( B e. dom R <-> {FK} e. dom R ) )"),
        ("b7", "notbid", "b6"),
        ("b8", "mpbid", "b2 b7"),
        ("b9", "simplr", "", f"( {K6} -> k e. NN0 )"),
        ("b10", "pritercl", "", f"( ( S : NN0 --> NN0 & A e. NN0 & k e. NN0 ) "
         f"-> {ITK} e. NN0 )"),
        ("b11", "syl3anc", "ms ma b9 b10"),
    ] + inst("b12", K6, "h", ITK, "mh", "b11") + [
        ("b13", "mpbird", "b8 b12"),
        ("b14", "3jca", "b4 b13 b5"),
        ("b15", "ex", "b14"),
        ("b16", "reximdva", "b15", f"( ( ph & {NB} ) -> ( {PSI('B')} -> "
         f"E. k e. NN0 {CJ3} ) )"),
        ("b17", "adantrl", "b16", f"( ( ph & ( {OR} & {NB} ) ) -> "
         f"( {PSI('B')} -> E. k e. NN0 {CJ3} ) )"),
        ("b18", "mpd", "a3 b17"),
        ("fw", "ex", "b18"),
        ("c1", "simpll", "", f"( {K7} -> ph )"),
    ] + ctxhyps("n", K7, "c1") + [
        ("c2", "simplr", "", f"( {K7} -> k e. NN0 )"),
        ("c3", "priterimlem1", "v f s a h t", f"( ( ph & k e. NN0 ) -> "
         f"{PHI('k')} )"),
        ("c4", "adantr", "c3", f"( {K7} -> {PHI('k')} )"),
        ("c5", "simpr3", "", f"( {K7} -> {NZA('k')} )"),
        ("c6", "mpd", "c5 c4"),
        ("c7", "simpr1", "", f"( {K7} -> B = {FK} )"),
        ("c8", "eqcomd", "c7"),
        ("c9", "eqeq2d", "c8", f"( {K7} -> ( {FA} = {FK} <-> {FA} = B ) )"),
        ("c10", "breq2d", "c8", f"( {K7} -> ( {FA} {TR} {FK} <-> "
         f"{FA} {TR} B ) )"),
        ("c11", "orbi12d", "c9 c10"),
        ("c12", "mpbid", "c6 c11"),
        ("c13", "pritercl", "", f"( ( S : NN0 --> NN0 & A e. NN0 & k e. NN0 ) "
         f"-> {ITK} e. NN0 )"),
        ("c14", "syl3anc", "ns na c2 c13"),
    ] + inst("c15", K7, "h", ITK, "nh", "c14") + [
        ("c16", "simpr2", "", f"( {K7} -> {HK0} )"),
        ("c17", "mpbid", "c16 c15"),
        ("c18", "eleq1d", "c8", f"( {K7} -> ( {FK} e. dom R <-> B e. dom R ) )"),
        ("c19", "notbid", "c18"),
        ("c20", "mpbid", "c17 c19"),
        ("c21", "jca", "c12 c20"),
        ("c22", "ex", "c21"),
        ("bw", "rexlimdva", "c22"),
        ("qed", "impbid", "fw bw"),
    ],
    hyps=HG,
)

U = f"( {{ {FA} }} u. ( {TR} \" {{ {FA} }} ) )"
ORC = f"( {FA} = c \\/ {FA} {TR} c )"
NC = "-. c e. dom R"
MG = "M = ( G ` c )"
CJ3C = f"( c = {FK} & {HK0} & {NZA('k')} )"
MO = f"M = ( O ` {ITK} )"
RHS = f"E. k e. NN0 ( {HK0} & {NZA('k')} & {MO} )"
PHK = f"( {HK0} & {NZA('k')} )"

priterimrun = T(
    "priterimrun",
    "Simulation of a functional relation ` R ` by iteration, with output:  "
    "under the hypotheses of ~ priterimhalt , if ` G ` maps the image of "
    "each ` x ` to ` ( O `` x ) ` , then ` M ` is the value of ` G ` at a "
    "halted element reached from ` ( F `` A ) ` exactly when ` M ` is the "
    "output of the iterate of ` S ` at ` A ` at the first halting time.",
    f"( ph -> ( E. c e. {U} ( {NC} & {MG} ) <-> {RHS} ) )",
    [
        ("a1", "df-rex", "", f"( E. c e. {U} ( {NC} & {MG} ) <-> E. c ( c e. "
         f"{U} & ( {NC} & {MG} ) ) )"),
        ("a2", "fvex", "", f"{FA} e. _V"),
        ("a3", "vex", "", "c e. _V"),
        ("a4", "elrtrclun", "", f"( ( {FA} e. _V & c e. _V ) -> ( c e. {U} "
         f"<-> {ORC} ) )"),
        ("a5", "mp2an", "a2 a3 a4"),
        ("a6", "anbi1i", "a5", f"( ( c e. {U} & ( {NC} & {MG} ) ) <-> "
         f"( {ORC} & ( {NC} & {MG} ) ) )"),
        ("a7", "anass", "", f"( ( ( {ORC} & {NC} ) & {MG} ) <-> "
         f"( {ORC} & ( {NC} & {MG} ) ) )"),
        ("a8", "bitr4i", "a6 a7"),
        ("a9", "exbii", "a8", f"( E. c ( c e. {U} & ( {NC} & {MG} ) ) <-> "
         f"E. c ( ( {ORC} & {NC} ) & {MG} ) )"),
        ("a10", "bitri", "a1 a9"),
        ("b1", "priterimhalt", "v f s a h t", f"( ph -> ( ( {ORC} & {NC} ) "
         f"<-> E. k e. NN0 {CJ3C} ) )"),
        ("b2", "anbi1d", "b1", f"( ph -> ( ( ( {ORC} & {NC} ) & {MG} ) <-> "
         f"( E. k e. NN0 {CJ3C} & {MG} ) ) )"),
        ("b3", "exbidv", "b2", f"( ph -> ( E. c ( ( {ORC} & {NC} ) & {MG} ) "
         f"<-> E. c ( E. k e. NN0 {CJ3C} & {MG} ) ) )"),
        ("b4", "bitrid", "a10 b3"),
        ("d1", "r19.41v", "", f"( E. k e. NN0 ( {CJ3C} & {MG} ) <-> "
         f"( E. k e. NN0 {CJ3C} & {MG} ) )"),
        ("d2", "exbii", "d1", f"( E. c E. k e. NN0 ( {CJ3C} & {MG} ) <-> "
         f"E. c ( E. k e. NN0 {CJ3C} & {MG} ) )"),
        ("d3", "rexcom4", "", f"( E. k e. NN0 E. c ( {CJ3C} & {MG} ) <-> "
         f"E. c E. k e. NN0 ( {CJ3C} & {MG} ) )"),
        ("d4", "bitr2i", "d3 d2"),
        ("e1", "3anass", "", f"( {CJ3C} <-> ( c = {FK} & {PHK} ) )"),
        ("e2", "anbi1i", "e1", f"( ( {CJ3C} & {MG} ) <-> ( ( c = {FK} & "
         f"{PHK} ) & {MG} ) )"),
        ("e3", "anass", "", f"( ( ( c = {FK} & {PHK} ) & {MG} ) <-> "
         f"( c = {FK} & ( {PHK} & {MG} ) ) )"),
        ("e4", "bitri", "e2 e3"),
        ("e5", "exbii", "e4", f"( E. c ( {CJ3C} & {MG} ) <-> E. c ( c = {FK} "
         f"& ( {PHK} & {MG} ) ) )"),
        ("e6", "fvex", "", f"{FK} e. _V"),
        ("e7", "fveq2", "", f"( c = {FK} -> ( G ` c ) = ( G ` {FK} ) )"),
        ("e8", "eqeq2d", "e7", f"( c = {FK} -> ( {MG} <-> M = ( G ` {FK} ) ) )"),
        ("e9", "anbi2d", "e8", f"( c = {FK} -> ( ( {PHK} & {MG} ) <-> "
         f"( {PHK} & M = ( G ` {FK} ) ) ) )"),
        ("e10", "ceqsexv", "e6 e9"),
        ("e11", "bitri", "e5 e10"),
        ("e12", "rexbii", "e11", f"( E. k e. NN0 E. c ( {CJ3C} & {MG} ) <-> "
         f"E. k e. NN0 ( {PHK} & M = ( G ` {FK} ) ) )"),
        ("e13", "bitri", "d4 e12"),
        ("e14", "bitrdi", "b4 e13"),
        ("f1", "simpl", "", "( ( ph & k e. NN0 ) -> ph )"),
    ] + ctxhyps("m", "( ph & k e. NN0 )", "f1") + [
        ("f2", "simpr", "", "( ( ph & k e. NN0 ) -> k e. NN0 )"),
        ("f3", "pritercl", "", f"( ( S : NN0 --> NN0 & A e. NN0 & k e. NN0 ) "
         f"-> {ITK} e. NN0 )"),
        ("f4", "syl3anc", "ms ma f2 f3"),
        ("f5", "syl", "f1 g"),
    ] + inst("f6", "( ph & k e. NN0 )", "g", ITK, "f5", "f4") + [
        ("f7", "eqeq2d", "f6", f"( ( ph & k e. NN0 ) -> ( M = ( G ` {FK} ) "
         f"<-> {MO} ) )"),
        ("f8", "anbi2d", "f7", f"( ( ph & k e. NN0 ) -> ( ( {PHK} & "
         f"M = ( G ` {FK} ) ) <-> ( {PHK} & {MO} ) ) )"),
        ("f9", "df-3an", "", f"( ( {HK0} & {NZA('k')} & {MO} ) <-> "
         f"( {PHK} & {MO} ) )"),
        ("f10", "bitr4di", "f8 f9"),
        ("f11", "rexbidva", "f10"),
        ("qed", "bitrd", "e14 f11"),
    ],
    hyps=HG + [("g", f"( ph -> A. x e. NN0 {GX} )")],
)



def dvs(bound, others):
    """One ` $d ` line for the bound variables and one per other variable."""
    out = [f"$d {bound} $."] if len(bound.split()) > 1 else []
    for o in others.split():
        out.append(f"$d {bound} {o} $.")
    return out


TP = "{ -u 1 , 0 , 1 }"
OUT = f"( ( NN0 X. NN0 ) X. {TP} )"


def R_(z):
    return f"( 1st ` ( 1st ` {z} ) )"


def W_(z):
    return f"( 2nd ` ( 1st ` {z} ) )"


def M_(z):
    return f"( 2nd ` {z} )"


def B1(z):
    return f"if ( {M_(z)} = 1 , 1 , 0 )"


def B0(z):
    return f"if ( {M_(z)} = 0 , 1 , 0 )"


def VZ(z):
    return f"( {R_(z)} NCPair ( {W_(z)} NCPair ( {B1(z)} NCPair {B0(z)} ) ) )"


def PMB(z):
    return f"( 1 NCPair {VZ(z)} )"


PM = f"( y e. {OUT} |-> {PMB('y')} )"
TT = f"( {PM} o. ( D o. `' NCPair ) )"
LDEF = f"( q e. NN0 |-> if ( q e. dom {TT} , ( {TT} ` q ) , 0 ) )"
ZO = f"Z e. {OUT}"
X2 = "( NN0 X. NN0 )"

tmprvcl = T(
    "tmprvcl",
    "Lemma for ~ tmfnpartrec :  the code of the new state, the written "
    "symbol and the move of a transition is a nonnegative integer.",
    f"( {ZO} -> {VZ('Z')} e. NN0 )",
    [
        ("a1", "xp1st", "", f"( {ZO} -> ( 1st ` Z ) e. {X2} )"),
        ("a2", "xp1st", "", f"( ( 1st ` Z ) e. {X2} -> {R_('Z')} e. NN0 )"),
        ("a3", "syl", "a1 a2"),
        ("a4", "xp2nd", "", f"( ( 1st ` Z ) e. {X2} -> {W_('Z')} e. NN0 )"),
        ("a5", "syl", "a1 a4"),
        ("b1", "ifcli", "1nn0 0nn0", f"{B1('Z')} e. NN0"),
        ("b2", "ifcli", "1nn0 0nn0", f"{B0('Z')} e. NN0"),
        ("b3", "ncpaircl", "", f"( ( {B1('Z')} e. NN0 & {B0('Z')} e. NN0 ) -> "
         f"( {B1('Z')} NCPair {B0('Z')} ) e. NN0 )"),
        ("b4", "mp2an", "b1 b2 b3"),
        ("b5", "a1i", "b4", f"( {ZO} -> ( {B1('Z')} NCPair {B0('Z')} ) e. NN0 )"),
        ("c1", "ncpaircl", "", f"( ( {W_('Z')} e. NN0 & ( {B1('Z')} NCPair "
         f"{B0('Z')} ) e. NN0 ) -> ( {W_('Z')} NCPair ( {B1('Z')} NCPair "
         f"{B0('Z')} ) ) e. NN0 )"),
        ("c2", "syl2anc", "a5 b5 c1"),
        ("c3", "ncpaircl", "", f"( ( {R_('Z')} e. NN0 & ( {W_('Z')} NCPair "
         f"( {B1('Z')} NCPair {B0('Z')} ) ) e. NN0 ) -> {VZ('Z')} e. NN0 )"),
        ("qed", "syl2anc", "a3 c2 c3"),
    ],
    dv=[],
)

tmprpmf = T(
    "tmprpmf",
    "Lemma for ~ tmfnpartrec :  the coding of the right side of a "
    "transition maps into the nonnegative integers.",
    f"{PM} : {OUT} --> NN0",
    [
        ("a", "eqid", "", f"{PM} = {PM}"),
        ("b", "tmprvcl", "", f"( y e. {OUT} -> {VZ('y')} e. NN0 )"),
        ("c", "ncpaircl", "", f"( ( 1 e. NN0 & {VZ('y')} e. NN0 ) -> "
         f"{PMB('y')} e. NN0 )"),
        ("d", "mpan", "1nn0 c"),
        ("e", "syl", "b d"),
        ("qed", "fmpti", "a e"),
    ],
    dv=[],
)


def zsub(tag, a, b):
    """Steps ` tag ` : ` ( a = b -> PMB(a) = PMB(b) ) ` ."""
    h = f"{a} = {b}"
    return [
        (f"{tag}1", "fveq2", "", f"( {h} -> ( 1st ` {a} ) = ( 1st ` {b} ) )"),
        (f"{tag}2", "fveq2d", f"{tag}1", f"( {h} -> {R_(a)} = {R_(b)} )"),
        (f"{tag}3", "fveq2d", f"{tag}1", f"( {h} -> {W_(a)} = {W_(b)} )"),
        (f"{tag}4", "fveq2", "", f"( {h} -> {M_(a)} = {M_(b)} )"),
        (f"{tag}5", "eqeq1d", f"{tag}4", f"( {h} -> ( {M_(a)} = 1 <-> "
         f"{M_(b)} = 1 ) )"),
        (f"{tag}6", "ifbid", f"{tag}5", f"( {h} -> {B1(a)} = {B1(b)} )"),
        (f"{tag}7", "eqeq1d", f"{tag}4", f"( {h} -> ( {M_(a)} = 0 <-> "
         f"{M_(b)} = 0 ) )"),
        (f"{tag}8", "ifbid", f"{tag}7", f"( {h} -> {B0(a)} = {B0(b)} )"),
        (f"{tag}9", "oveq12d", f"{tag}6 {tag}8", f"( {h} -> ( {B1(a)} NCPair "
         f"{B0(a)} ) = ( {B1(b)} NCPair {B0(b)} ) )"),
        (f"{tag}10", "oveq12d", f"{tag}3 {tag}9", f"( {h} -> ( {W_(a)} NCPair "
         f"( {B1(a)} NCPair {B0(a)} ) ) = ( {W_(b)} NCPair ( {B1(b)} NCPair "
         f"{B0(b)} ) ) )"),
        (f"{tag}11", "oveq12d", f"{tag}2 {tag}10", f"( {h} -> {VZ(a)} = "
         f"{VZ(b)} )"),
        (tag, "oveq2d", f"{tag}11", f"( {h} -> {PMB(a)} = {PMB(b)} )"),
    ]


tmprpmfv = T(
    "tmprpmfv",
    "Lemma for ~ tmfnpartrec :  value of the coding of the right side of a "
    "transition.",
    f"( {ZO} -> ( {PM} ` Z ) = {PMB('Z')} )",
    zsub("a", "y", "Z") + [
        ("b", "eqid", "", f"{PM} = {PM}"),
        ("c", "ovex", "", f"{PMB('Z')} e. _V"),
        ("qed", "fvmpt", "a b c", f"( {ZO} -> ( {PM} ` Z ) = {PMB('Z')} )"),
    ],
    dv=dvs("y", "Z"),
)

CNV = "`' NCPair"
GG = f"( D o. {CNV} )"
tmprtab = T(
    "tmprtab",
    "Lemma for ~ tmfnpartrec :  the transition table of a Turing machine "
    "coded on nonnegative integers is a finite function from nonnegative "
    "integers to nonnegative integers.",
    f"( D e. TM -> ( ( Fun {TT} & {TT} e. Fin ) & ( dom {TT} C_ NN0 & "
    f"ran {TT} C_ NN0 ) ) )",
    [
        ("pmf", "tmprpmf", "", f"{PM} : {OUT} --> NN0"),
        ("f1", "ffun", "", f"( {PM} : {OUT} --> NN0 -> Fun {PM} )"),
        ("f2", "ax-mp", "pmf f1"),
        ("g1", "f1ofun", "", f"( {CNV} : NN0 -1-1-onto-> {X2} -> Fun {CNV} )"),
        ("g2", "ax-mp", "ncpaircnv g1"),
        ("g3", "tmfun", "", "( D e. TM -> Fun D )"),
        ("g4", "funco", "", f"( ( Fun D & Fun {CNV} ) -> Fun {GG} )"),
        ("g5", "sylancl", "g3 g2 g4"),
        ("g6", "funco", "", f"( ( Fun {PM} & Fun {GG} ) -> Fun {TT} )"),
        ("g7", "sylancr", "f2 g5 g6"),
        ("h1", "dmcoss", "", f"dom {TT} C_ dom {GG}"),
        ("h2", "dmco", "", f"dom {GG} = ( `' {CNV} \" dom D )"),
        ("h3", "sseqtri", "h1 h2"),
        ("h4", "ffun", "", f"( NCPair : {X2} --> NN0 -> Fun NCPair )"),
        ("h5", "ax-mp", "ncpairf h4"),
        ("h6", "funcnvcnv", "", f"( Fun NCPair -> Fun `' {CNV} )"),
        ("h7", "ax-mp", "h5 h6"),
        ("h8", "eltm", "", f"( D e. TM <-> ( D e. ( {OUT} ^pm {X2} ) & "
         "D e. Fin ) )"),
        ("h9", "simprbi", "h8"),
        ("h10", "dmfi", "", "( D e. Fin -> dom D e. Fin )"),
        ("h11", "syl", "h9 h10"),
        ("h12", "imafi", "", f"( ( Fun `' {CNV} & dom D e. Fin ) -> "
         f"( `' {CNV} \" dom D ) e. Fin )"),
        ("h13", "sylancr", "h7 h11 h12"),
        ("h14", "ssfi", "", f"( ( ( `' {CNV} \" dom D ) e. Fin & dom {TT} C_ "
         f"( `' {CNV} \" dom D ) ) -> dom {TT} e. Fin )"),
        ("h15", "sylancl", "h13 h3 h14"),
        ("h16", "fundmfibi", "", f"( Fun {TT} -> ( {TT} e. Fin <-> "
         f"dom {TT} e. Fin ) )"),
        ("h17", "syl", "g7 h16"),
        ("h18", "mpbird", "h15 h17"),
        ("d1", "dmcoss", "", f"dom {GG} C_ dom {CNV}"),
        ("d2", "f1odm", "", f"( {CNV} : NN0 -1-1-onto-> {X2} -> dom {CNV} = "
         "NN0 )"),
        ("d3", "ax-mp", "ncpaircnv d2"),
        ("d4", "sseqtri", "d1 d3"),
        ("d5", "sstri", "h1 d4"),
        ("r1", "rncoss", "", f"ran {TT} C_ ran {PM}"),
        ("r2", "frn", "", f"( {PM} : {OUT} --> NN0 -> ran {PM} C_ NN0 )"),
        ("r3", "ax-mp", "pmf r2"),
        ("r4", "sstri", "r1 r3"),
        ("k5", "jca", "g7 h18"),
        ("k6", "pm3.2i", "d5 r4"),
        ("k7", "a1i", "k6", f"( D e. TM -> ( dom {TT} C_ NN0 & ran {TT} C_ "
         "NN0 ) )"),
        ("qed", "jca", "k5 k7"),
    ],
    dv=dvs("y", "D"),
)


C3 = "( D e. TM & Q e. NN0 & Y e. NN0 )"
KEY = "( Q NCPair Y )"
QY = "<. Q , Y >."
DQY = f"( D ` {QY} )"
LKIF = f"if ( {KEY} e. dom {TT} , ( {TT} ` {KEY} ) , 0 )"
C3D = f"( {C3} & {QY} e. dom D )"

tmprlk = T(
    "tmprlk",
    "Lemma for ~ tmfnpartrec :  the lookup function ` L ` of the coded "
    "transition table at the code of a state ` Q ` and a symbol ` Y ` is "
    "the code of the transition, or ` 0 ` when there is none.",
    f"( {C3} -> ( {LDEF} ` {KEY} ) = if ( {QY} e. dom D , {PMB(DQY)} , 0 ) )",
    [
        ("k1", "ncpaircl", "", f"( ( Q e. NN0 & Y e. NN0 ) -> {KEY} e. NN0 )"),
        ("k2", "3adant1", "k1", f"( {C3} -> {KEY} e. NN0 )"),
        ("a1", "eleq1", "", f"( q = {KEY} -> ( q e. dom {TT} <-> {KEY} e. "
         f"dom {TT} ) )"),
        ("a2", "fveq2", "", f"( q = {KEY} -> ( {TT} ` q ) = ( {TT} ` {KEY} ) )"),
        ("a3", "ifbieq1d", "a1 a2", f"( q = {KEY} -> if ( q e. dom {TT} , "
         f"( {TT} ` q ) , 0 ) = {LKIF} )"),
        ("a4", "fvex", "", f"( {TT} ` {KEY} ) e. _V"),
        ("a5", "ifex", "a4 c0ex", f"{LKIF} e. _V"),
        ("ld", "eqid", "", f"{LDEF} = {LDEF}"),
        ("a6", "fvmpt", "a3 ld a5", f"( {KEY} e. NN0 -> ( {LDEF} ` {KEY} ) = "
         f"{LKIF} )"),
        ("a7", "syl", "k2 a6"),
        # domain of the table
        ("pmf", "tmprpmf", "", f"{PM} : {OUT} --> NN0"),
        ("b1", "rncoss", "", f"ran {GG} C_ ran D"),
        ("b2", "tmf", "", f"( D e. TM -> D : dom D --> {OUT} )"),
        ("b3", "frn", "", f"( D : dom D --> {OUT} -> ran D C_ {OUT} )"),
        ("b4", "syl", "b2 b3"),
        ("b5", "fdm", "", f"( {PM} : {OUT} --> NN0 -> dom {PM} = {OUT} )"),
        ("b6", "ax-mp", "pmf b5"),
        ("b7", "sseqtrrdi", "b4 b6", f"( D e. TM -> ran D C_ dom {PM} )"),
        ("b8", "sstrid", "b1 b7", f"( D e. TM -> ran {GG} C_ dom {PM} )"),
        ("b9", "dmcosseq", "", f"( ran {GG} C_ dom {PM} -> dom {TT} = "
         f"dom {GG} )"),
        ("b10", "syl", "b8 b9"),
        ("b13", "3ad2ant1", "b10", f"( {C3} -> dom {TT} = dom {GG} )"),
        ("b14", "eleq2d", "b13", f"( {C3} -> ( {KEY} e. dom {TT} <-> {KEY} e. "
         f"dom {GG} ) )"),
        ("g1", "f1ofun", "", f"( {CNV} : NN0 -1-1-onto-> {X2} -> Fun {CNV} )"),
        ("g2", "ax-mp", "ncpaircnv g1"),
        ("d2", "f1odm", "", f"( {CNV} : NN0 -1-1-onto-> {X2} -> dom {CNV} = "
         "NN0 )"),
        ("d3", "ax-mp", "ncpaircnv d2"),
        ("c1", "eleqtrrdi", "k2 d3", f"( {C3} -> {KEY} e. dom {CNV} )"),
        ("c2", "dmfco", "", f"( ( Fun {CNV} & {KEY} e. dom {CNV} ) -> "
         f"( {KEY} e. dom {GG} <-> ( {CNV} ` {KEY} ) e. dom D ) )"),
        ("c3", "sylancr", "g2 c1 c2"),
        ("e1", "df-ov", "", f"{KEY} = ( NCPair ` {QY} )"),
        ("e2", "fveq2i", "e1", f"( {CNV} ` {KEY} ) = ( {CNV} ` ( NCPair ` "
         f"{QY} ) )"),
        ("e3", "opelxpi", "", f"( ( Q e. NN0 & Y e. NN0 ) -> {QY} e. {X2} )"),
        ("e4", "3adant1", "e3", f"( {C3} -> {QY} e. {X2} )"),
        ("e5", "f1ocnvfv1", "", f"( ( NCPair : {X2} -1-1-onto-> NN0 & {QY} e. "
         f"{X2} ) -> ( {CNV} ` ( NCPair ` {QY} ) ) = {QY} )"),
        ("e6", "sylancr", "ncpairf1o e4 e5"),
        ("e7", "eqtrid", "e2 e6", f"( {C3} -> ( {CNV} ` {KEY} ) = {QY} )"),
        ("e8", "eleq1d", "e7", f"( {C3} -> ( ( {CNV} ` {KEY} ) e. dom D <-> "
         f"{QY} e. dom D ) )"),
        ("c4", "bitrd", "c3 e8"),
        ("c5", "bitrd", "b14 c4"),
        ("c6", "ifbid", "c5", f"( {C3} -> {LKIF} = if ( {QY} e. dom D , "
         f"( {TT} ` {KEY} ) , 0 ) )"),
        ("v2", "simpl", "", f"( {C3D} -> {C3} )"),
        ("v3", "simpr", "", f"( {C3D} -> {QY} e. dom D )"),
        ("v4", "simpl1", "", f"( {C3D} -> D e. TM )"),
        ("v5", "tmfun", "", "( D e. TM -> Fun D )"),
        ("v6", "funco", "", f"( ( Fun D & Fun {CNV} ) -> Fun {GG} )"),
        ("v7", "sylancl", "v5 g2 v6"),
        ("v8", "syl", "v4 v7"),
        ("v9", "adantr", "c4", f"( {C3D} -> ( {KEY} e. dom {GG} <-> "
         f"{QY} e. dom D ) )"),
        ("v10", "mpbird", "v3 v9"),
        ("v11", "fvco", "", f"( ( Fun {GG} & {KEY} e. dom {GG} ) -> "
         f"( {TT} ` {KEY} ) = ( {PM} ` ( {GG} ` {KEY} ) ) )"),
        ("v12", "syl2anc", "v8 v10 v11"),
        ("c1d", "adantr", "c1", f"( {C3D} -> {KEY} e. dom {CNV} )"),
        ("v13", "fvco", "", f"( ( Fun {CNV} & {KEY} e. dom {CNV} ) -> "
         f"( {GG} ` {KEY} ) = ( D ` ( {CNV} ` {KEY} ) ) )"),
        ("v14", "sylancr", "g2 c1d v13"),
        ("v15", "adantr", "e7", f"( {C3D} -> ( {CNV} ` {KEY} ) = {QY} )"),
        ("v16", "fveq2d", "v15", f"( {C3D} -> ( D ` ( {CNV} ` {KEY} ) ) = "
         f"{DQY} )"),
        ("v17", "eqtrd", "v14 v16"),
        ("v18", "fveq2d", "v17", f"( {C3D} -> ( {PM} ` ( {GG} ` {KEY} ) ) = "
         f"( {PM} ` {DQY} ) )"),
        ("v19", "syl", "v4 b2"),
        ("v20", "ffvelcdm", "", f"( ( D : dom D --> {OUT} & {QY} e. dom D ) "
         f"-> {DQY} e. {OUT} )"),
        ("v21", "syl2anc", "v19 v3 v20"),
        ("v22", "tmprpmfv", "", f"( {DQY} e. {OUT} -> ( {PM} ` {DQY} ) = "
         f"{PMB(DQY)} )"),
        ("v23", "syl", "v21 v22"),
        ("v24", "eqtrd", "v12 v18"),
        ("v25", "eqtrd", "v24 v23"),
        ("v27", "ifeq1da", "v25", f"( {C3} -> if ( {QY} e. dom D , "
         f"( {TT} ` {KEY} ) , 0 ) = if ( {QY} e. dom D , {PMB(DQY)} , 0 ) )"),
        ("v28", "eqtrd", "a7 c6"),
        ("qed", "eqtrd", "v28 v27"),
    ],
    dv=dvs("q", "Q Y D") + dvs("y", "Q Y D") + ["$d q y $."],
)

tmprlkpr = T(
    "tmprlkpr",
    "Lemma for ~ tmfnpartrec :  the lookup function ` L ` of the coded "
    "transition table of a Turing machine is primitive recursive.",
    f"( D e. TM -> {LDEF} e. PrimRec )",
    [
        ("a", "tmprtab", "", f"( D e. TM -> ( ( Fun {TT} & {TT} e. Fin ) & "
         f"( dom {TT} C_ NN0 & ran {TT} C_ NN0 ) ) )"),
        ("b", "simpld", "a"),
        ("c", "simprd", "a"),
        ("d", "0nn0", ""),
        ("e", "a1i", "d", "( D e. TM -> 0 e. NN0 )"),
        ("f", "primrecfinfn", "", f"( ( ( Fun {TT} & {TT} e. Fin ) & "
         f"( dom {TT} C_ NN0 & ran {TT} C_ NN0 ) & 0 e. NN0 ) -> {LDEF} e. "
         "PrimRec )"),
        ("qed", "syl3anc", "b c e f"),
    ],
    dv=dvs("q", "D") + dvs("y", "D") + ["$d q y $."],
)


# Coded configurations:  ` p ` codes the state ` ( NC1st `` p ) ` and the
# tape ` ( TMDec `` ( NC2nd `` p ) ) ` .


def n1(e):
    return f"( NC1st ` {e} )"


def n2(e):
    return f"( NC2nd ` {e} )"


def pr(a, b):
    return f"( {a} NCPair {b} )"


def STEP(c, w, m1, m0):
    """The coded tape after writing ` w ` and moving, with tests ` m1 ` (move
    right) and ` m0 ` (stay), as in ~ tmdecstep ."""
    return (f"if ( {m1} , {pr(pr(w, n1(c)), n2(n2(c)))} , if ( {m0} , "
            f"{pr(n1(c), pr(w, n2(n2(c))))} , "
            f"{pr(n2(n1(c)), pr(n1(n1(c)), pr(w, n2(n2(c)))))} ) )")


QX, CX = n1("p"), n2("p")
SX = n1(n2(CX))
KEYP = pr(QX, SX)
LKP = f"( L ` {KEYP} )"
VP = n2(LKP)
RP, WP = n1(VP), n1(n2(VP))
F1P, F0P = n1(n2(n2(VP))), n2(n2(n2(VP)))
STEPP = STEP(CX, WP, f"{F1P} = 1", f"{F0P} = 1")
HD = f"( p e. NN0 |-> {n1(LKP)} )"
SD = f"( p e. NN0 |-> {pr(RP, STEPP)} )"
FD = "( p e. NN0 |-> <. ( NC1st ` p ) , ( TMDec ` ( NC2nd ` p ) ) >. )"
ONESA = "seq 0 ( ( a e. _V , b e. _V |-> ( 1 NCPair a ) ) , ( NN0 X. { 0 } ) )"
ONESU = "seq 0 ( ( u e. _V , v e. _V |-> ( 1 NCPair u ) ) , ( NN0 X. { 0 } ) )"
ID = f"( p e. NN0 |-> ( 0 NCPair ( 0 NCPair ( {ONESA} ` p ) ) ) )"


def CNT(e):
    return f"( # ` {{ i e. NN0 | ( {e} NCNth i ) = 1 }} )"


OD = f"( p e. NN0 |-> ( {CNT(n1(n2('p')))} + {CNT(n2(n2('p')))} ) )"
GD = "( z e. _V |-> ( # ` ( `' ( 2nd ` z ) \" { 1 } ) ) )"


def MP(e):
    return f"( p e. NN0 |-> {e} )"


class Prim:
    """Builds steps ` ( ctx -> ( p e. NN0 |-> e ) e. PrimRec ) ` bottom up."""

    def __init__(self, ctx, tag):
        self.ctx, self.tag, self.steps, self.memo, self.n = ctx, tag, [], {}, 0

    def new(self, ref, hyps, e):
        self.n += 1
        name = f"{self.tag}{self.n}"
        self.steps.append((name, ref, hyps,
                           f"( {self.ctx} -> {MP(e)} e. PrimRec )"))
        return name

    def go(self, t):
        e = render(t)
        if e in self.memo:
            return self.memo[e]
        k = t[0]
        if k == "v":
            self.steps.append((f"{self.tag}id", "primrecmptid", "",
                               f"{MP('p')} e. PrimRec"))
            name = self.new("a1i", f"{self.tag}id", e)
        elif k == "k":
            c = f"{self.tag}k{t[1]}"
            self.steps.append((c, "primrecmptconst", "",
                               f"( {t[1]} e. NN0 -> {MP(t[1])} e. PrimRec )"))
            self.steps.append((c + "m", "ax-mp", f"{t[1]}nn0 {c}"))
            name = self.new("a1i", c + "m", e)
        elif k == "f":
            a = self.go(t[2])
            pa = f"{MP(render(t[2]))} e. PrimRec"
            pe = f"{MP(e)} e. PrimRec"
            th = f"{self.tag}t{self.n + 1}"
            if t[1] == "NC1st":
                self.steps.append((th, "primrecmpt1st", "", f"( {pa} -> {pe} )"))
                name = self.new("syl", f"{a} {th}", e)
            elif t[1] == "NC2nd":
                self.steps.append((th, "primrecmpt2nd", "", f"( {pa} -> {pe} )"))
                name = self.new("syl", f"{a} {th}", e)
            else:
                self.steps.append((th, "primrecmptco", "",
                                   f"( ( {pa} & {t[1]} e. PrimRec ) -> {pe} )"))
                name = self.new("syl2anc", f"{a} {self.tag}L {th}", e)
        elif k == "pr":
            a, b = self.go(t[1]), self.go(t[2])
            th = f"{self.tag}t{self.n + 1}"
            self.steps.append((th, "primrecmptpair", "", (
                f"( ( {MP(render(t[1]))} e. PrimRec & {MP(render(t[2]))} e. "
                f"PrimRec ) -> {MP(e)} e. PrimRec )")))
            name = self.new("syl2anc", f"{a} {b} {th}", e)
        elif k == "if":
            a, b, c, d = [self.go(x) for x in t[1:]]
            ps = [f"{MP(render(x))} e. PrimRec" for x in t[1:]]
            self.n += 1
            j1, j2 = f"{self.tag}j{self.n}", f"{self.tag}k{self.n}"
            th = f"{self.tag}t{self.n}"
            self.steps.append((j1, "jca", f"{a} {b}"))
            self.steps.append((j2, "jca", f"{c} {d}"))
            self.steps.append((th, "primrecmptifeq", "", (
                f"( ( ( {ps[0]} & {ps[1]} ) & ( {ps[2]} & {ps[3]} ) ) -> "
                f"{MP(e)} e. PrimRec )")))
            name = self.new("syl2anc", f"{j1} {j2} {th}", e)
        self.memo[e] = name
        return name


def render(t):
    k = t[0]
    if k == "v":
        return "p"
    if k == "k":
        return t[1]
    if k == "f":
        return f"( {t[1]} ` {render(t[2])} )"
    if k == "pr":
        return f"( {render(t[1])} NCPair {render(t[2])} )"
    if k == "if":
        return (f"if ( {render(t[1])} = {render(t[2])} , {render(t[3])} , "
                f"{render(t[4])} )")


def f1(t):
    return ("f", "NC1st", t)


def f2(t):
    return ("f", "NC2nd", t)


def tpr(a, b):
    return ("pr", a, b)


PV = ("v",)
TQX, TCX = f1(PV), f2(PV)
TKEY = tpr(TQX, f1(f2(TCX)))
TLK = ("f", "L", TKEY)
TV = f2(TLK)
TR_, TW = f1(TV), f1(f2(TV))
TF1, TF0 = f1(f2(f2(TV))), f2(f2(f2(TV)))
ONE = ("k", "1")
TSTEP = ("if", TF1, ONE, tpr(tpr(TW, f1(TCX)), f2(f2(TCX))),
         ("if", TF0, ONE, tpr(f1(TCX), tpr(TW, f2(f2(TCX)))),
          tpr(f2(f1(TCX)), tpr(f1(f1(TCX)), tpr(TW, f2(f2(TCX)))))))
assert render(TSTEP) == STEPP, (render(TSTEP), STEPP)
assert render(f1(TLK)) == n1(LKP)


def primthm(label, text, tree):
    pb = Prim("L e. PrimRec", "z")
    pb.steps.append(("zL", "id", "", "( L e. PrimRec -> L e. PrimRec )"))
    pb.go(tree)
    return T(
        label, text, f"( L e. PrimRec -> {MP(render(tree))} e. PrimRec )",
        pb.steps, dv=dvs("p", "L"),
    )


tmprhpr = primthm(
    "tmprhpr",
    "Lemma for ~ tmfnpartrec :  the halting test on coded configurations "
    "is primitive recursive when the lookup function ` L ` is.",
    f1(TLK))

tmprspr = primthm(
    "tmprspr",
    "Lemma for ~ tmfnpartrec :  the step function on coded configurations "
    "is primitive recursive when the lookup function ` L ` is.",
    tpr(TR_, TSTEP))


MA = "( a e. _V , b e. _V |-> ( 1 NCPair a ) )"
MU = "( u e. _V , v e. _V |-> ( 1 NCPair u ) )"
tmprones = T(
    "tmprones",
    "Lemma for ~ tmfnpartrec :  the sequence of blocks of ones of "
    "~ nconessuc with other bound variables.",
    f"{ONESA} = {ONESU}",
    [
        ("a", "oveq2", "", "( a = u -> ( 1 NCPair a ) = ( 1 NCPair u ) )"),
        ("b", "eqidd", "", "( b = v -> ( 1 NCPair u ) = ( 1 NCPair u ) )"),
        ("c", "cbvmpov", "a b", f"{MA} = {MU}"),
        ("d", "seqeq2", "", f"( {MA} = {MU} -> {ONESA} = {ONESU} )"),
        ("qed", "ax-mp", "c d"),
    ],
    dv=["$d a b u v $."],
)

tmpripr = T(
    "tmpripr",
    "Lemma for ~ tmfnpartrec :  the input coding, which maps ` n ` to the "
    "code of the initial configuration with ` n ` ones on the tape, is "
    "primitive recursive.",
    f"{ID} e. PrimRec",
    [
        ("m1", "primrecncones", "", f"( k e. NN0 |-> ( {ONESU} ` k ) ) e. "
         "PrimRec"),
        ("m2a", "fveq2", "", f"( k = p -> ( {ONESU} ` k ) = ( {ONESU} ` p ) )"),
        ("m2", "cbvmptv", "m2a", f"( k e. NN0 |-> ( {ONESU} ` k ) ) = "
         f"( p e. NN0 |-> ( {ONESU} ` p ) )"),
        ("on", "tmprones", "", f"{ONESA} = {ONESU}"),
        ("m3a", "fveq1i", "on", f"( {ONESA} ` p ) = ( {ONESU} ` p )"),
        ("m3", "mpteq2i", "m3a", f"( p e. NN0 |-> ( {ONESA} ` p ) ) = "
         f"( p e. NN0 |-> ( {ONESU} ` p ) )"),
        ("m4", "eqtr4i", "m3 m2"),
        ("m5", "eqeltri", "m4 m1"),
        ("c0", "primrecmptconst", "", "( 0 e. NN0 -> ( p e. NN0 |-> 0 ) e. "
         "PrimRec )"),
        ("c1", "ax-mp", "0nn0 c0"),
        ("c2", "primrecmptpair", "", f"( ( ( p e. NN0 |-> 0 ) e. PrimRec & "
         f"( p e. NN0 |-> ( {ONESA} ` p ) ) e. PrimRec ) -> ( p e. NN0 |-> "
         f"( 0 NCPair ( {ONESA} ` p ) ) ) e. PrimRec )"),
        ("c3", "mp2an", "c1 m5 c2"),
        ("c4", "primrecmptpair", "", f"( ( ( p e. NN0 |-> 0 ) e. PrimRec & "
         f"( p e. NN0 |-> ( 0 NCPair ( {ONESA} ` p ) ) ) e. PrimRec ) -> "
         f"{ID} e. PrimRec )"),
        ("qed", "mp2an", "c1 c3 c4"),
    ],
    dv=dvs("k p", "") + ["$d a b k p $.", "$d u v k p $.", "$d a b u v $."],
)


def cntsb(tag, a):
    """Steps ` tag ` : ` ( p e. NN0 |-> CNT(a) ) e. PrimRec ` ."""
    h = f"n = {a}"
    return [
        (f"{tag}a", "oveq1", "", f"( {h} -> ( n NCNth i ) = ( {a} NCNth i ) )"),
        (f"{tag}b", "eqeq1d", f"{tag}a", f"( {h} -> ( ( n NCNth i ) = 1 <-> "
         f"( {a} NCNth i ) = 1 ) )"),
        (f"{tag}c", "rabbidv", f"{tag}b", f"( {h} -> {{ i e. NN0 | ( n NCNth i ) "
         f"= 1 }} = {{ i e. NN0 | ( {a} NCNth i ) = 1 }} )"),
        (f"{tag}d", "fveq2d", f"{tag}c", f"( {h} -> {CNT('n')} = {CNT(a)} )"),
        (f"{tag}e", "adantl", f"{tag}d", f"( ( {a} e. NN0 & {h} ) -> "
         f"{CNT('n')} = {CNT(a)} )"),
        (f"{tag}f", "primrecmptsb1", f"{tag}e", f"( ( ( n e. NN0 |-> "
         f"{CNT('n')} ) e. PrimRec & ( p e. NN0 |-> {a} ) e. PrimRec ) -> "
         f"( p e. NN0 |-> {CNT(a)} ) e. PrimRec )"),
        (tag, "mp2an", f"nc {tag}g {tag}f"),
    ]


tmpropr = T(
    "tmpropr",
    "Lemma for ~ tmfnpartrec :  the output decoding, which counts the ones "
    "on both halves of a coded tape, is primitive recursive.",
    f"{OD} e. PrimRec",
    [
        ("nc", "primrecncnt", "", f"( n e. NN0 |-> {CNT('n')} ) e. PrimRec"),
        ("i1", "primrecmptid", "", f"{MP('p')} e. PrimRec"),
        ("i2", "primrecmpt2nd", "", f"( {MP('p')} e. PrimRec -> "
         f"{MP(n2('p'))} e. PrimRec )"),
        ("i3", "ax-mp", "i1 i2"),
        ("i4", "primrecmpt1st", "", f"( {MP(n2('p'))} e. PrimRec -> "
         f"{MP(n1(n2('p')))} e. PrimRec )"),
        ("ag", "ax-mp", "i3 i4"),
        ("i5", "primrecmpt2nd", "", f"( {MP(n2('p'))} e. PrimRec -> "
         f"{MP(n2(n2('p')))} e. PrimRec )"),
        ("bg", "ax-mp", "i3 i5"),
    ] + cntsb("a", n1(n2("p"))) + cntsb("b", n2(n2("p"))) + [
        ("c", "primrecmptadd", "", f"( ( {MP(CNT(n1(n2('p'))))} e. PrimRec & "
         f"{MP(CNT(n2(n2('p'))))} e. PrimRec ) -> {OD} e. PrimRec )"),
        ("qed", "mp2an", "a b c"),
    ],
    dv=["$d i n p $."],
)



def rend(t, v):
    """Renders a tree with ` v ` for the variable leaf."""
    k = t[0]
    if k == "v":
        return v
    if k == "k":
        return t[1]
    if k == "f":
        return f"( {t[1]} ` {rend(t[2], v)} )"
    if k == "pr":
        return f"( {rend(t[1], v)} NCPair {rend(t[2], v)} )"
    if k == "if":
        return (f"if ( {rend(t[1], v)} = {rend(t[2], v)} , {rend(t[3], v)} , "
                f"{rend(t[4], v)} )")


def cong(tag, t, a, b):
    """Steps proving ` ( a = b -> rend(t, a) = rend(t, b) ) ` ; returns the
    steps and the name of the last one."""
    h = f"{a} = {b}"
    steps = []
    cnt = [0]

    def go(t):
        cnt[0] += 1
        name = f"{tag}{cnt[0]}"
        k = t[0]
        if k == "v":
            steps.append((name, "id", "", f"( {h} -> {a} = {b} )"))
        elif k == "k":
            steps.append((name, "eqidd", "", f"( {h} -> {t[1]} = {t[1]} )"))
        elif k == "f":
            x = go(t[2])
            steps.append((name, "fveq2d", x, f"( {h} -> {rend(t, a)} = "
                          f"{rend(t, b)} )"))
        elif k == "pr":
            x, y = go(t[1]), go(t[2])
            steps.append((name, "oveq12d", f"{x} {y}", f"( {h} -> {rend(t, a)} "
                          f"= {rend(t, b)} )"))
        elif k == "if":
            x, y, z, w = [go(u) for u in t[1:]]
            c = f"{name}c"
            steps.append((c, "eqeq12d", f"{x} {y}", f"( {h} -> ( "
                          f"{rend(t[1], a)} = {rend(t[2], a)} <-> "
                          f"{rend(t[1], b)} = {rend(t[2], b)} ) )"))
            steps.append((name, "ifbieq12d", f"{c} {z} {w}", f"( {h} -> "
                          f"{rend(t, a)} = {rend(t, b)} )"))
        return name

    last = go(t)
    return steps, last



def FV(x):
    return f"<. ( NC1st ` {x} ) , ( TMDec ` ( NC2nd ` {x} ) ) >."


tmprdecfv = T(
    "tmprdecfv",
    "Lemma for ~ tmfnpartrec :  a nonnegative integer ` X ` codes the "
    "configuration with state ` ( NC1st `` X ) ` and the tape decoded from "
    "` ( NC2nd `` X ) ` .",
    f"( ( F = {FD} & X e. NN0 ) -> ( F ` X ) = {FV('X')} )",
    [
        ("a", "fveq1", "", f"( F = {FD} -> ( F ` X ) = ( {FD} ` X ) )"),
        ("b1", "fveq2", "", "( p = X -> ( NC1st ` p ) = ( NC1st ` X ) )"),
        ("b2", "fveq2", "", "( p = X -> ( NC2nd ` p ) = ( NC2nd ` X ) )"),
        ("b3", "fveq2d", "b2", "( p = X -> ( TMDec ` ( NC2nd ` p ) ) = "
         "( TMDec ` ( NC2nd ` X ) ) )"),
        ("b4", "opeq12d", "b1 b3", f"( p = X -> {FV('p')} = {FV('X')} )"),
        ("b5", "eqid", "", f"{FD} = {FD}"),
        ("b6", "opex", "", f"{FV('X')} e. _V"),
        ("b7", "fvmpt", "b4 b5 b6", f"( X e. NN0 -> ( {FD} ` X ) = {FV('X')} )"),
        ("qed", "sylan9eq", "a b7"),
    ],
    dv=dvs("p", "X"),
)

N2Z = f"( {B1('Z')} NCPair {B0('Z')} )"
N1Z = f"( {W_('Z')} NCPair {N2Z} )"
tmprvdec = T(
    "tmprvdec",
    "Lemma for ~ tmfnpartrec :  decoding the new state, the written symbol "
    "and the two move flags from the code of a transition.",
    f"( {ZO} -> ( ( {n1(VZ('Z'))} = {R_('Z')} & {n1(n2(VZ('Z')))} = "
    f"{W_('Z')} ) & ( {n1(n2(n2(VZ('Z'))))} = {B1('Z')} & "
    f"{n2(n2(n2(VZ('Z'))))} = {B0('Z')} ) ) )",
    [
        ("a1", "xp1st", "", f"( {ZO} -> ( 1st ` Z ) e. {X2} )"),
        ("a2", "xp1st", "", f"( ( 1st ` Z ) e. {X2} -> {R_('Z')} e. NN0 )"),
        ("a3", "syl", "a1 a2"),
        ("a4", "xp2nd", "", f"( ( 1st ` Z ) e. {X2} -> {W_('Z')} e. NN0 )"),
        ("a5", "syl", "a1 a4"),
        ("b1", "ifcli", "1nn0 0nn0", f"{B1('Z')} e. NN0"),
        ("b2", "ifcli", "1nn0 0nn0", f"{B0('Z')} e. NN0"),
        ("b3", "ncpaircl", "", f"( ( {B1('Z')} e. NN0 & {B0('Z')} e. NN0 ) -> "
         f"{N2Z} e. NN0 )"),
        ("b4", "mp2an", "b1 b2 b3"),
        ("b5", "a1i", "b4", f"( {ZO} -> {N2Z} e. NN0 )"),
        ("c1", "ncpaircl", "", f"( ( {W_('Z')} e. NN0 & {N2Z} e. NN0 ) -> "
         f"{N1Z} e. NN0 )"),
        ("c2", "syl2anc", "a5 b5 c1"),
        ("e1", "nc1stpair", "", f"( ( {R_('Z')} e. NN0 & {N1Z} e. NN0 ) -> "
         f"{n1(VZ('Z'))} = {R_('Z')} )"),
        ("e2", "syl2anc", "a3 c2 e1"),
        ("f1", "nc2ndpair", "", f"( ( {R_('Z')} e. NN0 & {N1Z} e. NN0 ) -> "
         f"{n2(VZ('Z'))} = {N1Z} )"),
        ("f2", "syl2anc", "a3 c2 f1"),
        ("f3", "fveq2d", "f2", f"( {ZO} -> {n1(n2(VZ('Z')))} = {n1(N1Z)} )"),
        ("f4", "nc1stpair", "", f"( ( {W_('Z')} e. NN0 & {N2Z} e. NN0 ) -> "
         f"{n1(N1Z)} = {W_('Z')} )"),
        ("f5", "syl2anc", "a5 b5 f4"),
        ("f6", "eqtrd", "f3 f5"),
        ("g1", "fveq2d", "f2", f"( {ZO} -> {n2(n2(VZ('Z')))} = {n2(N1Z)} )"),
        ("g2", "nc2ndpair", "", f"( ( {W_('Z')} e. NN0 & {N2Z} e. NN0 ) -> "
         f"{n2(N1Z)} = {N2Z} )"),
        ("g3", "syl2anc", "a5 b5 g2"),
        ("g4", "eqtrd", "g1 g3"),
        ("h1", "fveq2d", "g4", f"( {ZO} -> {n1(n2(n2(VZ('Z'))))} = "
         f"{n1(N2Z)} )"),
        ("h2", "nc1stpair", "", f"( ( {B1('Z')} e. NN0 & {B0('Z')} e. NN0 ) -> "
         f"{n1(N2Z)} = {B1('Z')} )"),
        ("h3", "mp2an", "b1 b2 h2"),
        ("h4", "eqtrdi", "h1 h3"),
        ("i1", "fveq2d", "g4", f"( {ZO} -> {n2(n2(n2(VZ('Z'))))} = "
         f"{n2(N2Z)} )"),
        ("i2", "nc2ndpair", "", f"( ( {B1('Z')} e. NN0 & {B0('Z')} e. NN0 ) -> "
         f"{n2(N2Z)} = {B0('Z')} )"),
        ("i3", "mp2an", "b1 b2 i2"),
        ("i4", "eqtrdi", "i1 i3"),
        ("j1", "jca", "e2 f6"),
        ("j2", "jca", "h4 i4"),
        ("qed", "jca", "j1 j2"),
    ],
    dv=[],
)

tmprzop = T(
    "tmprzop",
    "Lemma for ~ tmfnpartrec :  the right side of a transition is the "
    "ordered triple of its components.",
    f"( {ZO} -> Z = <. <. {R_('Z')} , {W_('Z')} >. , {M_('Z')} >. )",
    [
        ("a", "1st2nd2", "", f"( {ZO} -> Z = <. ( 1st ` Z ) , {M_('Z')} >. )"),
        ("b", "xp1st", "", f"( {ZO} -> ( 1st ` Z ) e. {X2} )"),
        ("c", "1st2nd2", "", f"( ( 1st ` Z ) e. {X2} -> ( 1st ` Z ) = "
         f"<. {R_('Z')} , {W_('Z')} >. )"),
        ("d", "syl", "b c"),
        ("e", "opeq1d", "d", f"( {ZO} -> <. ( 1st ` Z ) , {M_('Z')} >. = "
         f"<. <. {R_('Z')} , {W_('Z')} >. , {M_('Z')} >. )"),
        ("qed", "eqtrd", "a e"),
    ],
    dv=[],
)

# Trees of the halting test and the step function, with the variable leaf.
THB = f1(TLK)
TSB = tpr(TR_, TSTEP)
assert rend(THB, "p") == n1(LKP) and rend(TSB, "p") == pr(RP, STEPP)
CTX = f"( D e. TM & ( L = {LDEF} & H = {HD} ) & ( S = {SD} & F = {FD} ) )"
XN = "X e. NN0"
PX = f"( {CTX} & {XN} )"
QXX, CXX = n1("X"), n2("X")
SXX = n1(n2(CXX))
KEYX = pr(QXX, SXX)
LKX = f"( L ` {KEYX} )"
CONDX = f"<. {QXX} , {SXX} >. e. dom D"
ZX = f"( D ` <. {QXX} , {SXX} >. )"


def ctxsteps(tag, ctx, cctx):
    """Steps ` tag<d,l,h,s,f> ` : components of ` CTX ` from ` cctx ` :
    ` ( ctx -> CTX ) ` ."""
    return [
        (f"{tag}d0", "simp1", "", f"( {CTX} -> D e. TM )"),
        (f"{tag}d", "syl", f"{cctx} {tag}d0"),
        (f"{tag}l0", "simp2l", "", f"( {CTX} -> L = {LDEF} )"),
        (f"{tag}l", "syl", f"{cctx} {tag}l0"),
        (f"{tag}h0", "simp2r", "", f"( {CTX} -> H = {HD} )"),
        (f"{tag}h", "syl", f"{cctx} {tag}h0"),
        (f"{tag}s0", "simp3l", "", f"( {CTX} -> S = {SD} )"),
        (f"{tag}s", "syl", f"{cctx} {tag}s0"),
        (f"{tag}f0", "simp3r", "", f"( {CTX} -> F = {FD} )"),
        (f"{tag}f", "syl", f"{cctx} {tag}f0"),
    ]


def xcl(tag, ctx, xnn):
    """Steps:  ` tag<q,c,s> ` : the state, the tape code and the scanned
    symbol of ` X ` are in ` NN0 ` ."""
    return [
        (f"{tag}q0", "nc1stcl", "", f"( {XN} -> {QXX} e. NN0 )"),
        (f"{tag}q", "syl", f"{xnn} {tag}q0"),
        (f"{tag}c0", "nc2ndcl", "", f"( {XN} -> {CXX} e. NN0 )"),
        (f"{tag}c", "syl", f"{xnn} {tag}c0"),
        (f"{tag}s0", "nc2ndcl", "", f"( {CXX} e. NN0 -> {n2(CXX)} e. NN0 )"),
        (f"{tag}s1", "nc1stcl", "", f"( {n2(CXX)} e. NN0 -> {SXX} e. NN0 )"),
        (f"{tag}s2", "syl", f"{tag}c {tag}s0"),
        (f"{tag}s", "syl", f"{tag}s2 {tag}s1"),
    ]


tmprlkp = T(
    "tmprlkp",
    "Lemma for ~ tmfnpartrec :  the lookup at the state and the scanned "
    "symbol of a coded configuration ` X ` .",
    f"( {PX} -> {LKX} = if ( {CONDX} , {PMB(ZX)} , 0 ) )",
    [
        ("p1", "simpl", "", f"( {PX} -> {CTX} )"),
        ("p2", "simpr", "", f"( {PX} -> {XN} )"),
    ] + ctxsteps("c", PX, "p1") + xcl("x", PX, "p2") + [
        ("a1", "fveq1d", "cl", f"( {PX} -> {LKX} = ( {LDEF} ` {KEYX} ) )"),
        ("a2", "tmprlk", "", f"( ( D e. TM & {QXX} e. NN0 & {SXX} e. NN0 ) -> "
         f"( {LDEF} ` {KEYX} ) = if ( {CONDX} , {PMB(ZX)} , 0 ) )"),
        ("a3", "syl3anc", "cd xq xs a2"),
        ("qed", "eqtrd", "a1 a3"),
    ],
    dv=dvs("q", "X D") + dvs("y", "X D") + ["$d q y $."] + dvs("p", "X"),
)


def fvthm(label, text, cls, mdef, tree):
    sts, last = cong("e", tree, "p", "X")
    return T(
        label, text,
        f"( ( {cls} = {mdef} & {XN} ) -> ( {cls} ` X ) = {rend(tree, 'X')} )",
        sts + [
            ("a", "fveq1", "", f"( {cls} = {mdef} -> ( {cls} ` X ) = "
             f"( {mdef} ` X ) )"),
            ("b", "eqid", "", f"{mdef} = {mdef}"),
            ("c", "fvex" if tree[0] == "f" else "ovex", "",
             f"{rend(tree, 'X')} e. _V"),
            ("d", "fvmpt", f"{last} b c", f"( {XN} -> ( {mdef} ` X ) = "
             f"{rend(tree, 'X')} )"),
            ("qed", "sylan9eq", "a d"),
        ],
        dv=dvs("p", "X L"),
    )


tmprhfv = fvthm(
    "tmprhfv",
    "Lemma for ~ tmfnpartrec :  value of the halting test on coded "
    "configurations.", "H", HD, THB)

tmprsfv = fvthm(
    "tmprsfv",
    "Lemma for ~ tmfnpartrec :  value of the step function on coded "
    "configurations.", "S", SD, TSB)


TSD = "( TMStep ` D )"
DXX = f"( {TSD} ` {FV('X')} )"
P2X = f"( {PX} & {CONDX} )"
ZOUT = f"{ZX} e. {OUT}"

tmprhval = T(
    "tmprhval",
    "Lemma for ~ tmfnpartrec :  the halting test is ` 0 ` at a coded "
    "configuration exactly when the machine has no transition for its "
    "state and scanned symbol.",
    f"( {PX} -> ( ( H ` X ) = 0 <-> -. {CONDX} ) )",
    [
        ("p1", "simpl", "", f"( {PX} -> {CTX} )"),
        ("p2", "simpr", "", f"( {PX} -> {XN} )"),
    ] + ctxsteps("c", PX, "p1") + [
        ("h1", "tmprhfv", "", f"( ( H = {HD} & {XN} ) -> ( H ` X ) = "
         f"{n1(LKX)} )"),
        ("h2", "syl2anc", "ch p2 h1"),
        ("h3", "tmprlkp", "", f"( {PX} -> {LKX} = if ( {CONDX} , {PMB(ZX)} , "
         "0 ) )"),
        ("h4", "fveq2d", "h3", f"( {PX} -> {n1(LKX)} = ( NC1st ` if ( {CONDX} "
         f", {PMB(ZX)} , 0 ) ) )"),
        ("h5", "fvif", "", f"( NC1st ` if ( {CONDX} , {PMB(ZX)} , 0 ) ) = "
         f"if ( {CONDX} , {n1(PMB(ZX))} , ( NC1st ` 0 ) )"),
        ("z1", "tmf", "", f"( D e. TM -> D : dom D --> {OUT} )"),
        ("z2", "syl", "cd z1"),
        ("z3", "adantr", "z2", f"( {P2X} -> D : dom D --> {OUT} )"),
        ("z4", "simpr", "", f"( {P2X} -> {CONDX} )"),
        ("z5", "ffvelcdm", "", f"( ( D : dom D --> {OUT} & {CONDX} ) -> "
         f"{ZOUT} )"),
        ("z6", "syl2anc", "z3 z4 z5"),
        ("z7", "tmprvcl", "", f"( {ZOUT} -> {VZ(ZX)} e. NN0 )"),
        ("z8", "syl", "z6 z7"),
        ("z9", "nc1stpair", "", f"( ( 1 e. NN0 & {VZ(ZX)} e. NN0 ) -> "
         f"{n1(PMB(ZX))} = 1 )"),
        ("z10", "mpan", "1nn0 z9"),
        ("z11", "syl", "z8 z10"),
        ("z12", "ifeq1da", "z11", f"( {PX} -> if ( {CONDX} , {n1(PMB(ZX))} , "
         f"( NC1st ` 0 ) ) = if ( {CONDX} , 1 , ( NC1st ` 0 ) ) )"),
        ("z13", "a1i", "nc1st0", f"( {PX} -> ( NC1st ` 0 ) = 0 )"),
        ("z14", "ifeq2d", "z13", f"( {PX} -> if ( {CONDX} , 1 , "
         f"( NC1st ` 0 ) ) = if ( {CONDX} , 1 , 0 ) )"),
        ("z15", "ifnot", "", f"if ( -. {CONDX} , 0 , 1 ) = "
         f"if ( {CONDX} , 1 , 0 )"),
        ("e1", "eqtrd", "h2 h4"),
        ("e2", "eqtrdi", "e1 h5"),
        ("e3", "eqtrd", "e2 z12"),
        ("e4", "eqtrd", "e3 z14"),
        ("e5", "eqtr4di", "e4 z15"),
        ("e6", "eqeq1d", "e5", f"( {PX} -> ( ( H ` X ) = 0 <-> "
         f"if ( -. {CONDX} , 0 , 1 ) = 0 ) )"),
        ("e7", "prlemifz01", "", f"( if ( -. {CONDX} , 0 , 1 ) = 0 <-> "
         f"-. {CONDX} )"),
        ("qed", "bitrdi", "e6 e7"),
    ],
    dv=dvs("p", "X L") + dvs("q", "X D") + dvs("y", "X D") + ["$d p q y $."],
)

tmprsim1 = T(
    "tmprsim1",
    "Lemma for ~ tmfnpartrec :  the halting test is ` 0 ` at a coded "
    "configuration exactly when the decoded configuration has no successor "
    "under the step relation of the machine.",
    f"( {PX} -> ( ( H ` X ) = 0 <-> -. ( F ` X ) e. dom {TSD} ) )",
    [
        ("p1", "simpl", "", f"( {PX} -> {CTX} )"),
        ("p2", "simpr", "", f"( {PX} -> {XN} )"),
    ] + ctxsteps("c", PX, "p1") + xcl("x", PX, "p2") + [
        ("a", "tmprhval", "", f"( {PX} -> ( ( H ` X ) = 0 <-> -. {CONDX} ) )"),
        ("f1", "tmprdecfv", "", f"( ( F = {FD} & {XN} ) -> ( F ` X ) = "
         f"{FV('X')} )"),
        ("f2", "syl2anc", "cf p2 f1"),
        ("b1", "tmdecstepdm", "", f"( ( D e. TM & {QXX} e. NN0 & {CXX} e. NN0 ) "
         f"-> ( {FV('X')} e. dom {TSD} <-> {CONDX} ) )"),
        ("b2", "syl3anc", "cd xq xc b1"),
        ("b3", "eleq1d", "f2", f"( {PX} -> ( ( F ` X ) e. dom {TSD} <-> "
         f"{FV('X')} e. dom {TSD} ) )"),
        ("b4", "bitrd", "b3 b2"),
        ("b5", "notbid", "b4"),
        ("qed", "bitr4d", "a b5"),
    ],
    dv=dvs("p", "X L") + dvs("q", "X D") + dvs("y", "X D") + ["$d p q y $."],
)

WZ, RZ, MZ = W_(ZX), R_(ZX), M_(ZX)
STEPB = STEP(CXX, WZ, f"{B1(ZX)} = 1", f"{B0(ZX)} = 1")
STEPM = STEP(CXX, WZ, f"{MZ} = 1", f"{MZ} = 0")
VX = n2(LKX)
RX, WX = n1(VX), n1(n2(VX))
F1X, F0X = n1(n2(n2(VX))), n2(n2(n2(VX)))
STEPX = STEP(CXX, WX, f"{F1X} = 1", f"{F0X} = 1")
assert rend(TSB, "X") == pr(RX, STEPX)
NNC = n2(n2(CXX))


def A1(w):
    return pr(pr(w, n1(CXX)), NNC)


def A0(w):
    return pr(n1(CXX), pr(w, NNC))


def AN(w):
    return pr(n2(n1(CXX)), pr(n1(n1(CXX)), pr(w, NNC)))


tmprsval = T(
    "tmprsval",
    "Lemma for ~ tmfnpartrec :  value of the step function at a coded "
    "configuration with a transition, in the form of ~ tmdecstepfv .",
    f"( {P2X} -> ( S ` X ) = {pr(RZ, STEPM)} )",
    [
        ("p1", "simpl", "", f"( {P2X} -> {PX} )"),
        ("p0a", "simpl", "", f"( {PX} -> {CTX} )"),
        ("p0", "syl", "p1 p0a"),
        ("p2", "simplr", "", f"( {P2X} -> {XN} )"),
        ("p3", "simpr", "", f"( {P2X} -> {CONDX} )"),
    ] + ctxsteps("c", P2X, "p0") + [
        ("s1", "tmprsfv", "", f"( ( S = {SD} & {XN} ) -> ( S ` X ) = "
         f"{pr(RX, STEPX)} )"),
        ("s2", "syl2anc", "cs p2 s1"),
        ("l1", "tmprlkp", "", f"( {PX} -> {LKX} = if ( {CONDX} , {PMB(ZX)} , "
         "0 ) )"),
        ("l2", "syl", "p1 l1"),
        ("l3", "iftrue", "", f"( {CONDX} -> if ( {CONDX} , {PMB(ZX)} , 0 ) = "
         f"{PMB(ZX)} )"),
        ("l4", "syl", "p3 l3"),
        ("l5", "eqtrd", "l2 l4"),
        ("z1", "tmf", "", f"( D e. TM -> D : dom D --> {OUT} )"),
        ("z2", "syl", "cd z1"),
        ("z5", "ffvelcdm", "", f"( ( D : dom D --> {OUT} & {CONDX} ) -> "
         f"{ZOUT} )"),
        ("z6", "syl2anc", "z2 p3 z5"),
        ("z7", "tmprvcl", "", f"( {ZOUT} -> {VZ(ZX)} e. NN0 )"),
        ("z8", "syl", "z6 z7"),
        ("v1", "nc2ndpair", "", f"( ( 1 e. NN0 & {VZ(ZX)} e. NN0 ) -> "
         f"{n2(PMB(ZX))} = {VZ(ZX)} )"),
        ("v2", "mpan", "1nn0 v1"),
        ("v3", "syl", "z8 v2"),
        ("v4", "fveq2d", "l5", f"( {P2X} -> {VX} = {n2(PMB(ZX))} )"),
        ("v5", "eqtrd", "v4 v3"),
        ("d0", "tmprvdec", "", f"( {ZOUT} -> ( ( {n1(VZ(ZX))} = {RZ} & "
         f"{n1(n2(VZ(ZX)))} = {WZ} ) & ( {n1(n2(n2(VZ(ZX))))} = {B1(ZX)} & "
         f"{n2(n2(n2(VZ(ZX))))} = {B0(ZX)} ) ) )"),
        ("d1", "syl", "z6 d0"),
        ("d2", "simpld", "d1"),
        ("d3", "simprd", "d1"),
        ("da", "simpld", "d2"),
        ("db", "simprd", "d2"),
        ("dc", "simpld", "d3"),
        ("dd", "simprd", "d3"),
        ("r1", "fveq2d", "v5", f"( {P2X} -> {RX} = {n1(VZ(ZX))} )"),
        ("r2", "eqtrd", "r1 da"),
        ("w0", "fveq2d", "v5", f"( {P2X} -> {n2(VX)} = {n2(VZ(ZX))} )"),
        ("w1", "fveq2d", "w0", f"( {P2X} -> {WX} = {n1(n2(VZ(ZX)))} )"),
        ("w2", "eqtrd", "w1 db"),
        ("g0", "fveq2d", "w0", f"( {P2X} -> {n2(n2(VX))} = "
         f"{n2(n2(VZ(ZX)))} )"),
        ("g1", "fveq2d", "g0", f"( {P2X} -> {F1X} = {n1(n2(n2(VZ(ZX))))} )"),
        ("g2", "eqtrd", "g1 dc"),
        ("h1", "fveq2d", "g0", f"( {P2X} -> {F0X} = {n2(n2(n2(VZ(ZX))))} )"),
        ("h2", "eqtrd", "h1 dd"),
        ("e1", "eqeq1d", "g2", f"( {P2X} -> ( {F1X} = 1 <-> {B1(ZX)} = 1 ) )"),
        ("e2", "eqeq1d", "h2", f"( {P2X} -> ( {F0X} = 1 <-> {B0(ZX)} = 1 ) )"),
        ("t1", "oveq1d", "w2", f"( {P2X} -> ( {WX} NCPair {n1(CXX)} ) = "
         f"( {WZ} NCPair {n1(CXX)} ) )"),
        ("t2", "oveq1d", "t1", f"( {P2X} -> {A1(WX)} = {A1(WZ)} )"),
        ("t3", "oveq1d", "w2", f"( {P2X} -> ( {WX} NCPair {NNC} ) = "
         f"( {WZ} NCPair {NNC} ) )"),
        ("t4", "oveq2d", "t3", f"( {P2X} -> {A0(WX)} = {A0(WZ)} )"),
        ("t5", "oveq2d", "t3", f"( {P2X} -> {pr(n1(n1(CXX)), pr(WX, NNC))} = "
         f"{pr(n1(n1(CXX)), pr(WZ, NNC))} )"),
        ("t6", "oveq2d", "t5", f"( {P2X} -> {AN(WX)} = {AN(WZ)} )"),
        ("t7", "ifbieq12d", "e2 t4 t6", f"( {P2X} -> if ( {F0X} = 1 , "
         f"{A0(WX)} , {AN(WX)} ) = if ( {B0(ZX)} = 1 , {A0(WZ)} , "
         f"{AN(WZ)} ) )"),
        ("t8", "ifbieq12d", "e1 t2 t7", f"( {P2X} -> {STEPX} = {STEPB} )"),
        ("i1", "if10eq1", "", f"( {B1(ZX)} = 1 <-> {MZ} = 1 )"),
        ("i2", "if10eq1", "", f"( {B0(ZX)} = 1 <-> {MZ} = 0 )"),
        ("i3", "ifbi", "", f"( ( {B0(ZX)} = 1 <-> {MZ} = 0 ) -> "
         f"if ( {B0(ZX)} = 1 , {A0(WZ)} , {AN(WZ)} ) = if ( {MZ} = 0 , "
         f"{A0(WZ)} , {AN(WZ)} ) )"),
        ("i4", "ax-mp", "i2 i3"),
        ("i5", "ifbieq2i", "i1 i4", f"{STEPB} = {STEPM}"),
        ("i6", "oveq2i", "i5", f"{pr(RZ, STEPB)} = {pr(RZ, STEPM)}"),
        ("f1", "oveq12d", "r2 t8", f"( {P2X} -> {pr(RX, STEPX)} = "
         f"{pr(RZ, STEPB)} )"),
        ("f2", "eqtrdi", "f1 i6"),
        ("qed", "eqtrd", "s2 f2"),
    ],
    dv=dvs("p", "X L") + dvs("q", "X D") + dvs("y", "X D") + ["$d p q y $."],
)

P3X = f"( {PX} & ( H ` X ) =/= 0 )"
SXV = "( S ` X )"

tmprsim2 = T(
    "tmprsim2",
    "Lemma for ~ tmfnpartrec :  if the halting test is not ` 0 ` at a coded "
    "configuration, the step relation of the machine takes the decoded "
    "configuration to the decoded value of the step function.",
    f"( {PX} -> ( ( H ` X ) =/= 0 -> ( F ` X ) {TSD} ( F ` {SXV} ) ) )",
    [
        ("a1", "simpl", "", f"( {P3X} -> {PX} )"),
        ("a0", "simpl", "", f"( {PX} -> {CTX} )"),
        ("p0", "syl", "a1 a0"),
        ("p2", "simplr", "", f"( {P3X} -> {XN} )"),
    ] + ctxsteps("c", P3X, "p0") + xcl("x", P3X, "p2") + [
        ("h1", "tmprhval", "", f"( {PX} -> ( ( H ` X ) = 0 <-> -. {CONDX} ) )"),
        ("h2", "syl", "a1 h1"),
        ("h3", "con2bid", "h2"),
        ("h4", "simpr", "", f"( {P3X} -> ( H ` X ) =/= 0 )"),
        ("h5", "neneq", "", "( ( H ` X ) =/= 0 -> -. ( H ` X ) = 0 )"),
        ("h6", "syl", "h4 h5"),
        ("cn", "mpbird", "h6 h3"),
        ("j1", "jca", "a1 cn"),
        ("sv0", "tmprsval", "", f"( {P2X} -> {SXV} = {pr(RZ, STEPM)} )"),
        ("sv", "syl", "j1 sv0"),
        ("z1", "tmf", "", f"( D e. TM -> D : dom D --> {OUT} )"),
        ("z2", "syl", "cd z1"),
        ("z5", "ffvelcdm", "", f"( ( D : dom D --> {OUT} & {CONDX} ) -> "
         f"{ZOUT} )"),
        ("z", "syl2anc", "z2 cn z5"),
        ("y1", "xp1st", "", f"( {ZOUT} -> ( 1st ` {ZX} ) e. {X2} )"),
        ("y2", "syl", "z y1"),
        ("y3", "xp1st", "", f"( ( 1st ` {ZX} ) e. {X2} -> {RZ} e. NN0 )"),
        ("yr", "syl", "y2 y3"),
        ("y4", "xp2nd", "", f"( ( 1st ` {ZX} ) e. {X2} -> {WZ} e. NN0 )"),
        ("yw", "syl", "y2 y4"),
        ("zo0", "tmprzop", "", f"( {ZOUT} -> {ZX} = <. <. {RZ} , {WZ} >. , "
         f"{MZ} >. )"),
        ("zo", "syl", "z zo0"),
        ("k1", "3jca", "cd xq xc"),
        ("k2", "jca", "cn zo"),
        ("sf0", "tmdecstepfv", "", f"( ( ( D e. TM & {QXX} e. NN0 & {CXX} e. "
         f"NN0 ) & ( {CONDX} & {ZX} = <. <. {RZ} , {WZ} >. , {MZ} >. ) ) -> "
         f"{DXX} = <. {RZ} , ( TMDec ` {STEPM} ) >. )"),
        ("sf", "syl2anc", "k1 k2 sf0"),
        ("f1", "tmprdecfv", "", f"( ( F = {FD} & {XN} ) -> ( F ` X ) = "
         f"{FV('X')} )"),
        ("fp", "syl2anc", "cf p2 f1"),
        ("t1", "fveq2d", "fp", f"( {P3X} -> ( {TSD} ` ( F ` X ) ) = {DXX} )"),
        ("t2", "eqtrd", "t1 sf"),
        ("u1", "tmdecstepcl", "", f"( ( {CXX} e. NN0 & {WZ} e. NN0 ) -> "
         f"{STEPM} e. NN0 )"),
        ("u2", "syl2anc", "xc yw u1"),
        ("u3", "ncpaircl", "", f"( ( {RZ} e. NN0 & {STEPM} e. NN0 ) -> "
         f"{pr(RZ, STEPM)} e. NN0 )"),
        ("u4", "syl2anc", "yr u2 u3"),
        ("g0", "fveq2d", "sv", f"( {P3X} -> ( F ` {SXV} ) = ( F ` "
         f"{pr(RZ, STEPM)} ) )"),
        ("g1", "tmprdecfv", "", f"( ( F = {FD} & {pr(RZ, STEPM)} e. NN0 ) -> "
         f"( F ` {pr(RZ, STEPM)} ) = {FV(pr(RZ, STEPM))} )"),
        ("g2", "syl2anc", "cf u4 g1"),
        ("n1b", "nc1stpair", "", f"( ( {RZ} e. NN0 & {STEPM} e. NN0 ) -> "
         f"{n1(pr(RZ, STEPM))} = {RZ} )"),
        ("n1c", "syl2anc", "yr u2 n1b"),
        ("n2b", "nc2ndpair", "", f"( ( {RZ} e. NN0 & {STEPM} e. NN0 ) -> "
         f"{n2(pr(RZ, STEPM))} = {STEPM} )"),
        ("n2c", "syl2anc", "yr u2 n2b"),
        ("n2e", "fveq2d", "n2c", f"( {P3X} -> ( TMDec ` {n2(pr(RZ, STEPM))} ) "
         f"= ( TMDec ` {STEPM} ) )"),
        ("g3", "opeq12d", "n1c n2e", f"( {P3X} -> {FV(pr(RZ, STEPM))} = "
         f"<. {RZ} , ( TMDec ` {STEPM} ) >. )"),
        ("g5", "eqtrd", "g0 g2"),
        ("g4", "eqtrd", "g5 g3"),
        ("eq", "eqtr4d", "t2 g4"),
        ("m1", "tmdecstepdm", "", f"( ( D e. TM & {QXX} e. NN0 & {CXX} e. NN0 ) "
         f"-> ( {FV('X')} e. dom {TSD} <-> {CONDX} ) )"),
        ("m2", "syl3anc", "cd xq xc m1"),
        ("m3", "mpbird", "cn m2"),
        ("m4", "eqeltrd", "fp m3"),
        ("fun", "tmstepfun", "", f"Fun {TSD}"),
        ("m5", "funfvbrb", "", f"( Fun {TSD} -> ( ( F ` X ) e. dom {TSD} <-> "
         f"( F ` X ) {TSD} ( {TSD} ` ( F ` X ) ) ) )"),
        ("m6", "ax-mp", "fun m5"),
        ("m7", "sylib", "m4 m6"),
        ("m8", "breq2d", "eq", f"( {P3X} -> ( ( F ` X ) {TSD} ( {TSD} ` "
         f"( F ` X ) ) <-> ( F ` X ) {TSD} ( F ` {SXV} ) ) )"),
        ("m9", "mpbid", "m7 m8"),
        ("qed", "ex", "m9"),
    ],
    dv=dvs("p", "X L D") + dvs("q", "X D") + dvs("y", "X D") + ["$d p q y $."],
)


FOG = f"( F = {FD} & O = {OD} & G = {GD} )"
POX = f"( {FOG} & {XN} )"


def ones2(c):
    return f"( # ` ( `' ( 2nd ` {c} ) \" {{ 1 }} ) )"


def gsub(tag, c):
    """Steps ` tag ` : ` ( z = c -> ones2(z) = ones2(c) ) ` ."""
    h = f"z = {c}"
    return [
        (f"{tag}a", "fveq2", "", f"( {h} -> ( 2nd ` z ) = ( 2nd ` {c} ) )"),
        (f"{tag}b", "cnveqd", f"{tag}a", f"( {h} -> `' ( 2nd ` z ) = "
         f"`' ( 2nd ` {c} ) )"),
        (f"{tag}c", "imaeq1d", f"{tag}b", f"( {h} -> ( `' ( 2nd ` z ) \" "
         f"{{ 1 }} ) = ( `' ( 2nd ` {c} ) \" {{ 1 }} ) )"),
        (tag, "fveq2d", f"{tag}c", f"( {h} -> {ones2('z')} = {ones2(c)} )"),
    ]


def osub(tag, f):
    """Steps ` tag ` : ` ( p = X -> CNT(f(p)) = CNT(f(X)) ) ` ."""
    h = "p = X"
    return [
        (f"{tag}a", "fveq2", "", f"( {h} -> {n2('p')} = {n2('X')} )"),
        (f"{tag}b", "fveq2d", f"{tag}a", f"( {h} -> {f(n2('p'))} = "
         f"{f(n2('X'))} )"),
        (f"{tag}c", "oveq1d", f"{tag}b", f"( {h} -> ( {f(n2('p'))} NCNth i ) = "
         f"( {f(n2('X'))} NCNth i ) )"),
        (f"{tag}d", "eqeq1d", f"{tag}c", f"( {h} -> ( ( {f(n2('p'))} NCNth i ) "
         f"= 1 <-> ( {f(n2('X'))} NCNth i ) = 1 ) )"),
        (f"{tag}e", "rabbidv", f"{tag}d", f"( {h} -> {{ i e. NN0 | ( "
         f"{f(n2('p'))} NCNth i ) = 1 }} = {{ i e. NN0 | ( {f(n2('X'))} NCNth "
         f"i ) = 1 }} )"),
        (tag, "fveq2d", f"{tag}e", f"( {h} -> {CNT(f(n2('p')))} = "
         f"{CNT(f(n2('X')))} )"),
    ]


ODB = f"( {CNT(n1(n2('X')))} + {CNT(n2(n2('X')))} )"
tmprout = T(
    "tmprout",
    "Lemma for ~ tmfnpartrec :  the number of ones on the tape of the "
    "decoded configuration is the output decoding of the code.",
    f"( {POX} -> ( G ` ( F ` X ) ) = ( O ` X ) )",
    [
        ("f", "simpl1", "", f"( {POX} -> F = {FD} )"),
        ("o", "simpl2", "", f"( {POX} -> O = {OD} )"),
        ("g", "simpl3", "", f"( {POX} -> G = {GD} )"),
        ("xn", "simpr", "", f"( {POX} -> {XN} )"),
        ("fp0", "tmprdecfv", "", f"( ( F = {FD} & {XN} ) -> ( F ` X ) = "
         f"{FV('X')} )"),
        ("fp", "syl2anc", "f xn fp0"),
        ("g0", "fveq2d", "fp", f"( {POX} -> ( G ` ( F ` X ) ) = "
         f"( G ` {FV('X')} ) )"),
        ("g1", "fveq1d", "g", f"( {POX} -> ( G ` {FV('X')} ) = "
         f"( {GD} ` {FV('X')} ) )"),
    ] + gsub("g2", FV("X")) + [
        ("g3", "eqid", "", f"{GD} = {GD}"),
        ("g4", "fvex", "", f"{ones2(FV('X'))} e. _V"),
        ("g5", "fvmpt", "g2 g3 g4", f"( {FV('X')} e. _V -> ( {GD} ` "
         f"{FV('X')} ) = {ones2(FV('X'))} )"),
        ("g6", "opex", "", f"{FV('X')} e. _V"),
        ("g7", "ax-mp", "g6 g5"),
        ("g8", "fvex", "", f"{QXX} e. _V"),
        ("g9", "fvex", "", f"( TMDec ` {CXX} ) e. _V"),
        ("g10", "op2nd", "g8 g9", f"( 2nd ` {FV('X')} ) = ( TMDec ` {CXX} )"),
        ("g11", "cnveqi", "g10", f"`' ( 2nd ` {FV('X')} ) = `' ( TMDec ` "
         f"{CXX} )"),
        ("g12", "imaeq1i", "g11", f"( `' ( 2nd ` {FV('X')} ) \" {{ 1 }} ) = "
         f"( `' ( TMDec ` {CXX} ) \" {{ 1 }} )"),
        ("g13", "fveq2i", "g12", f"{ones2(FV('X'))} = ( # ` ( `' ( TMDec ` "
         f"{CXX} ) \" {{ 1 }} ) )"),
        ("x1", "nc2ndcl", "", f"( {XN} -> {CXX} e. NN0 )"),
        ("x2", "syl", "xn x1"),
        ("g14", "tmdecout", "", f"( {CXX} e. NN0 -> ( # ` ( `' ( TMDec ` "
         f"{CXX} ) \" {{ 1 }} ) ) = {ODB} )"),
        ("g15", "syl", "x2 g14"),
        ("o1", "fveq1d", "o", f"( {POX} -> ( O ` X ) = ( {OD} ` X ) )"),
    ] + osub("o2", n1) + osub("o3", n2) + [
        ("o4", "oveq12d", "o2 o3", f"( p = X -> ( {CNT(n1(n2('p')))} + "
         f"{CNT(n2(n2('p')))} ) = {ODB} )"),
        ("o5", "eqid", "", f"{OD} = {OD}"),
        ("o6", "ovex", "", f"{ODB} e. _V"),
        ("o7", "fvmpt", "o4 o5 o6", f"( {XN} -> ( {OD} ` X ) = {ODB} )"),
        ("o8", "syl", "xn o7"),
        ("o9", "eqtrd", "o1 o8"),
        ("e1", "eqtrd", "g0 g1"),
        ("e2", "eqtrdi", "e1 g7"),
        ("e3", "eqtrdi", "e2 g13"),
        ("e4", "eqtrd", "e3 g15"),
        ("qed", "eqtr4d", "e4 o9"),
    ],
    dv=dvs("p", "X") + dvs("z", "X") + dvs("i", "X") + ["$d i p z $."],
)

ZN = "( i e. ZZ |-> if ( i e. ( 0 ..^ N ) , 1 , 0 ) )"
INIT = f"<. 0 , {ZN} >."
FI = f"( ( F = {FD} & I = {ID} ) & N e. NN0 )"
ONU = f"( {ONESU} ` N )"
INN = f"( 0 NCPair ( 0 NCPair {ONU} ) )"
tmprinit = T(
    "tmprinit",
    "Lemma for ~ tmfnpartrec :  the input coding of ` N ` decodes to the "
    "initial configuration of ~ df-tmfn .",
    f"( {FI} -> ( F ` ( I ` N ) ) = {INIT} )",
    [
        ("f", "simpll", "", f"( {FI} -> F = {FD} )"),
        ("i", "simplr", "", f"( {FI} -> I = {ID} )"),
        ("n", "simpr", "", f"( {FI} -> N e. NN0 )"),
        ("i1", "fveq1d", "i", f"( {FI} -> ( I ` N ) = ( {ID} ` N ) )"),
        ("i2a", "fveq2", "", f"( p = N -> ( {ONESA} ` p ) = ( {ONESA} ` N ) )"),
        ("i2b", "oveq2d", "i2a", f"( p = N -> ( 0 NCPair ( {ONESA} ` p ) ) = "
         f"( 0 NCPair ( {ONESA} ` N ) ) )"),
        ("i2c", "oveq2d", "i2b", f"( p = N -> ( 0 NCPair ( 0 NCPair ( {ONESA} "
         f"` p ) ) ) = ( 0 NCPair ( 0 NCPair ( {ONESA} ` N ) ) ) )"),
        ("i2d", "eqid", "", f"{ID} = {ID}"),
        ("i2e", "ovex", "", f"( 0 NCPair ( 0 NCPair ( {ONESA} ` N ) ) ) e. _V"),
        ("i2f", "fvmpt", "i2c i2d i2e", f"( N e. NN0 -> ( {ID} ` N ) = "
         f"( 0 NCPair ( 0 NCPair ( {ONESA} ` N ) ) ) )"),
        ("i2", "syl", "n i2f"),
        ("on", "tmprones", "", f"{ONESA} = {ONESU}"),
        ("i3a", "fveq1i", "on", f"( {ONESA} ` N ) = {ONU}"),
        ("i3b", "oveq2i", "i3a", f"( 0 NCPair ( {ONESA} ` N ) ) = "
         f"( 0 NCPair {ONU} )"),
        ("i3c", "oveq2i", "i3b", f"( 0 NCPair ( 0 NCPair ( {ONESA} ` N ) ) ) "
         f"= {INN}"),
        ("i4", "eqtrd", "i1 i2"),
        ("i5", "eqtrdi", "i4 i3c"),
        ("c1", "nconescl", "", f"( N e. NN0 -> {ONU} e. NN0 )"),
        ("c2", "syl", "n c1"),
        ("c3", "ncpaircl", "", f"( ( 0 e. NN0 & {ONU} e. NN0 ) -> "
         f"( 0 NCPair {ONU} ) e. NN0 )"),
        ("c4", "mpan", "0nn0 c3"),
        ("c5", "syl", "c2 c4"),
        ("c6", "ncpaircl", "", f"( ( 0 e. NN0 & ( 0 NCPair {ONU} ) e. NN0 ) -> "
         f"{INN} e. NN0 )"),
        ("c7", "mpan", "0nn0 c6"),
        ("c8", "syl", "c5 c7"),
        ("d1", "fveq2d", "i5", f"( {FI} -> ( F ` ( I ` N ) ) = ( F ` {INN} ) )"),
        ("d2", "tmprdecfv", "", f"( ( F = {FD} & {INN} e. NN0 ) -> "
         f"( F ` {INN} ) = {FV(INN)} )"),
        ("d3", "syl2anc", "f c8 d2"),
        ("e1", "nc1stpair", "", f"( ( 0 e. NN0 & ( 0 NCPair {ONU} ) e. NN0 ) "
         f"-> {n1(INN)} = 0 )"),
        ("e2", "mpan", "0nn0 e1"),
        ("e3", "syl", "c5 e2"),
        ("e4", "nc2ndpair", "", f"( ( 0 e. NN0 & ( 0 NCPair {ONU} ) e. NN0 ) "
         f"-> {n2(INN)} = ( 0 NCPair {ONU} ) )"),
        ("e5", "mpan", "0nn0 e4"),
        ("e6", "syl", "c5 e5"),
        ("e7", "fveq2d", "e6", f"( {FI} -> ( TMDec ` {n2(INN)} ) = ( TMDec ` "
         f"( 0 NCPair {ONU} ) ) )"),
        ("e8", "tmdecones", "", f"( N e. NN0 -> ( TMDec ` ( 0 NCPair {ONU} ) ) "
         f"= {ZN} )"),
        ("e9", "syl", "n e8"),
        ("e10", "eqtrd", "e7 e9"),
        ("e11", "opeq12d", "e3 e10", f"( {FI} -> {FV(INN)} = {INIT} )"),
        ("e12", "eqtrd", "d1 d3"),
        ("qed", "eqtrd", "e12 e11"),
    ],
    dv=dvs("p", "N") + dvs("i", "N") + ["$d a b p $.", "$d p u v $.",
                                        "$d a b u v $.", "$d i u v $."],
)


IOG = f"( I = {ID} & O = {OD} & G = {GD} )"
CM = f"( {CTX} & {IOG} )"
NM = "( n e. NN0 & m e. NN0 )"
CN = f"( {CM} & {NM} )"
INN_ = "( I ` n )"


def ITN(k):
    return IT(INN_, k)


RUNB = (f"E. k e. NN0 ( ( H ` {ITN('k')} ) = 0 & A. j e. ( 0 ..^ k ) "
        f"( H ` {ITN('j')} ) =/= 0 & m = ( O ` {ITN('k')} ) )")
RUN = f"{{ <. n , m >. | ( {NM} & {RUNB} ) }}"
ZNn = ZN.replace("N", "n")
INITn = f"<. 0 , {ZNn} >."
TRD = f"( t* ` {TSD} )"
UI = f"( {{ {INITn} }} u. ( {TRD} \" {{ {INITn} }} ) )"
FIN = f"( F ` {INN_} )"
UF = f"( {{ {FIN} }} u. ( {TRD} \" {{ {FIN} }} ) )"
PSG = f"( -. c e. dom {TSD} & m = ( G ` c ) )"
PSN = f"( -. c e. dom {TSD} & m = {ones2('c')} )"
TFO = f"{{ <. n , m >. | ( {NM} & E. c e. {UI} {PSN} ) }}"
ALLSV = "a b c i j k m n p q u v x y z"
DVMAIN = ([f"$d {ALLSV} $."] + dvs("c j k m n u v x", "L H S F I O G D")
          + dvs("a b i p q y z", "D") + ["$d p L $."])


def hx(x):
    return HX.replace("x", x).replace(" R ", f" {TSD} ").replace(
        "dom R", f"dom {TSD}")


tmprmain = T(
    "tmprmain",
    "Lemma for ~ tmfnpartrec :  the function computed by a Turing machine is "
    "partial recursive, with the coding functions given by hypotheses.",
    f"( {CM} -> ( TMFn ` D ) e. PartRec )",
    [
        ("m1", "simpl", "", f"( {CM} -> {CTX} )"),
    ] + ctxsteps("c", CM, "m1") + [
        ("ci", "simpr1", "", f"( {CM} -> I = {ID} )"),
        ("co", "simpr2", "", f"( {CM} -> O = {OD} )"),
        ("cg", "simpr3", "", f"( {CM} -> G = {GD} )"),
        ("lp0", "tmprlkpr", "", f"( D e. TM -> {LDEF} e. PrimRec )"),
        ("lp1", "syl", "cd lp0"),
        ("lp", "eqeltrd", "cl lp1"),
        ("hp0", "tmprhpr", "", f"( L e. PrimRec -> {HD} e. PrimRec )"),
        ("hp1", "syl", "lp hp0"),
        ("hp", "eqeltrd", "ch hp1"),
        ("sp0", "tmprspr", "", f"( L e. PrimRec -> {SD} e. PrimRec )"),
        ("sp1", "syl", "lp sp0"),
        ("sp", "eqeltrd", "cs sp1"),
        ("ip0", "tmpripr", "", f"{ID} e. PrimRec"),
        ("ip1", "a1i", "ip0", f"( {CM} -> {ID} e. PrimRec )"),
        ("ip", "eqeltrd", "ci ip1"),
        ("op0", "tmpropr", "", f"{OD} e. PrimRec"),
        ("op1", "a1i", "op0", f"( {CM} -> {OD} e. PrimRec )"),
        ("op", "eqeltrd", "co op1"),
        ("r1", "jca", "sp hp"),
        ("r2", "jca", "ip op"),
        ("r3", "primrecrun", "", f"( ( ( S e. PrimRec & H e. PrimRec ) & "
         f"( I e. PrimRec & O e. PrimRec ) ) -> {RUN} e. PartRec )"),
        ("run", "syl2anc", "r1 r2 r3"),
        ("tv0", "tmfnval", "", f"( D e. TM -> ( TMFn ` D ) = {TFO} )"),
        ("tv", "syl", "cd tv0"),
        ("n1", "simpl", "", f"( {CN} -> {CM} )"),
        ("nn", "simprl", "", f"( {CN} -> n e. NN0 )"),
        ("hv0", "fvex", "", f"{TSD} e. _V"),
        ("hv", "a1i", "hv0", f"( {CN} -> {TSD} e. _V )"),
        ("hf0", "tmstepfun", "", f"Fun {TSD}"),
        ("hf", "a1i", "hf0", f"( {CN} -> Fun {TSD} )"),
        ("hs0", "primrecf", "", "( S e. PrimRec -> S : NN0 --> NN0 )"),
        ("hs1", "syl", "n1 sp"),
        ("hs", "syl", "hs1 hs0"),
        ("ha0", "primrecfvcl", "", f"( ( I e. PrimRec & n e. NN0 ) -> "
         f"{INN_} e. NN0 )"),
        ("ha1", "syl", "n1 ip"),
        ("ha", "syl2anc", "ha1 nn ha0"),
        ("x1", "syl", "n1 m1"),
        ("hh0", "tmprsim1", "", f"( ( {CTX} & x e. NN0 ) -> ( ( H ` x ) = 0 "
         f"<-> -. ( F ` x ) e. dom {TSD} ) )"),
        ("hh1", "sylan", "x1 hh0"),
        ("hh", "ralrimiva", "hh1"),
        ("ht0", "tmprsim2", "", f"( ( {CTX} & x e. NN0 ) -> ( ( H ` x ) =/= 0 "
         f"-> ( F ` x ) {TSD} ( F ` ( S ` x ) ) ) )"),
        ("ht1", "sylan", "x1 ht0"),
        ("ht", "ralrimiva", "ht1"),
        ("x2", "syl", "n1 cf"),
        ("x3", "syl", "n1 co"),
        ("x4", "syl", "n1 cg"),
        ("x5", "3jca", "x2 x3 x4"),
        ("hg0", "tmprout", "", f"( ( {FOG} & x e. NN0 ) -> ( G ` ( F ` x ) ) "
         "= ( O ` x ) )"),
        ("hg1", "sylan", "x5 hg0"),
        ("hg", "ralrimiva", "hg1"),
        ("mn", "priterimrun", "hv hf hs ha hh ht hg", f"( {CN} -> ( E. c e. "
         f"{UF} {PSG} <-> {RUNB} ) )"),
        ("x6", "syl", "n1 ci"),
        ("x7", "jca", "x2 x6"),
        ("in0", "tmprinit", "", f"( ( ( F = {FD} & I = {ID} ) & n e. NN0 ) -> "
         f"{FIN} = {INITn} )"),
        ("in", "syl2anc", "x7 nn in0"),
        ("u1", "sneqd", "in", f"( {CN} -> {{ {FIN} }} = {{ {INITn} }} )"),
        ("u2", "imaeq2d", "u1", f"( {CN} -> ( {TRD} \" {{ {FIN} }} ) = "
         f"( {TRD} \" {{ {INITn} }} ) )"),
        ("u3", "uneq12d", "u1 u2", f"( {CN} -> {UF} = {UI} )"),
        ("u4", "rexeqdv", "u3", f"( {CN} -> ( E. c e. {UF} {PSG} <-> "
         f"E. c e. {UI} {PSG} ) )"),
        ("g1", "fveq1d", "x4", f"( {CN} -> ( G ` c ) = ( {GD} ` c ) )"),
    ] + gsub("g2", "c") + [
        ("g3", "eqid", "", f"{GD} = {GD}"),
        ("g4", "fvex", "", f"{ones2('c')} e. _V"),
        ("g5", "fvmpt", "g2 g3 g4", f"( c e. _V -> ( {GD} ` c ) = "
         f"{ones2('c')} )"),
        ("g6", "vex", "", "c e. _V"),
        ("g7", "ax-mp", "g6 g5"),
        ("g8", "eqtrdi", "g1 g7"),
        ("g9", "eqeq2d", "g8", f"( {CN} -> ( m = ( G ` c ) <-> m = "
         f"{ones2('c')} ) )"),
        ("g10", "anbi2d", "g9", f"( {CN} -> ( {PSG} <-> {PSN} ) )"),
        ("g11", "rexbidv", "g10", f"( {CN} -> ( E. c e. {UI} {PSG} <-> "
         f"E. c e. {UI} {PSN} ) )"),
        ("b1", "bitr3d", "u4 mn"),
        ("b2", "bitr3d", "g11 b1"),
        ("b3", "pm5.32da", "b2", f"( {CM} -> ( ( {NM} & E. c e. {UI} {PSN} ) "
         f"<-> ( {NM} & {RUNB} ) ) )"),
        ("b4", "opabbidv", "b3", f"( {CM} -> {TFO} = {RUN} )"),
        ("b5", "eqtrd", "tv b4"),
        ("qed", "eqeltrd", "b5 run"),
    ],
    dv=DVMAIN,
)


def subL(e):
    return e.replace("( L ` ", f"( {LDEF} ` ")


HD2, SD2 = subL(HD), subL(SD)
CTX2 = (f"( D e. TM & ( {LDEF} = {LDEF} & {HD2} = {HD2} ) & ( {SD2} = {SD2} "
        f"& {FD} = {FD} ) )")
IOG2 = f"( {ID} = {ID} & {OD} = {OD} & {GD} = {GD} )"

tmfnpartrec = T(
    "tmfnpartrec",
    "The function computed by a Turing machine is partial recursive.  The "
    "configurations of the machine are coded by nonnegative integers, one "
    "step of the machine is a primitive recursive function of the code "
    "(the transition table is a finite function, ~ primrecfinfn ), and "
    "the run until the first halting configuration is partial recursive by "
    "~ primrecrun .",
    "( D e. TM -> ( TMFn ` D ) e. PartRec )",
    [
        ("a1", "eqid", "", f"{LDEF} = {LDEF}"),
        ("a2", "eqid", "", f"{HD2} = {HD2}"),
        ("a3", "eqid", "", f"{SD2} = {SD2}"),
        ("a4", "eqid", "", f"{FD} = {FD}"),
        ("a5", "eqid", "", f"{ID} = {ID}"),
        ("a6", "eqid", "", f"{OD} = {OD}"),
        ("a7", "eqid", "", f"{GD} = {GD}"),
        ("b1", "pm3.2i", "a1 a2"),
        ("b2", "pm3.2i", "a3 a4"),
        ("b3", "3pm3.2i", "a5 a6 a7"),
        ("c1", "id", "", "( D e. TM -> D e. TM )"),
        ("c2", "a1i", "b1", f"( D e. TM -> ( {LDEF} = {LDEF} & {HD2} = {HD2} "
         ") )"),
        ("c3", "a1i", "b2", f"( D e. TM -> ( {SD2} = {SD2} & {FD} = {FD} ) )"),
        ("c4", "3jca", "c1 c2 c3"),
        ("c5", "a1i", "b3", f"( D e. TM -> {IOG2} )"),
        ("c6", "jca", "c4 c5"),
        ("m", "tmprmain", "", f"( ( {CTX2} & {IOG2} ) -> ( TMFn ` D ) e. "
         "PartRec )"),
        ("qed", "syl", "c6 m"),
    ],
    dv=[f"$d {ALLSV} $."] + dvs(ALLSV, "D"),
)

tmcompsspartrec = T(
    "tmcompsspartrec",
    "Every Turing computable function is partial recursive.  This is one "
    "half of the equivalence of Turing machines and partial recursive "
    "functions.",
    "TMComp C_ PartRec",
    [
        ("a", "tmfnpartrec", "", "( d e. TM -> ( TMFn ` d ) e. PartRec )"),
        ("b", "eleq1", "", "( f = ( TMFn ` d ) -> ( f e. PartRec <-> "
         "( TMFn ` d ) e. PartRec ) )"),
        ("c", "syl5ibrcom", "a b", "( d e. TM -> ( f = ( TMFn ` d ) -> "
         "f e. PartRec ) )"),
        ("d", "rexlimiv", "c", "( E. d e. TM f = ( TMFn ` d ) -> "
         "f e. PartRec )"),
        ("e", "eltmcomp", "", "( f e. TMComp <-> E. d e. TM f = "
         "( TMFn ` d ) )"),
        ("g", "sylbi", "e d"),
        ("qed", "ssriv", "g", "TMComp C_ PartRec"),
    ],
    dv=["$d d f $."],
)

ALL = [priterimlem1, priterimlem2, priterimhalt, priterimrun, tmprvcl,
       tmprpmf, tmprpmfv, tmprtab, tmprlk, tmprlkpr, tmprhpr, tmprspr,
       tmprones, tmpripr, tmpropr, tmprdecfv, tmprvdec, tmprzop, tmprlkp,
       tmprhfv, tmprsfv, tmprhval, tmprsim1, tmprsval, tmprsim2, tmprout,
       tmprinit, tmprmain, tmfnpartrec, tmcompsspartrec]
