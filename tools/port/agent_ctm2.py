"""Turing machines, second part:  the computed function is a function, a
way to prove that a machine computes a value, machines given as finite sets
of transitions, and the computability of the successor and of the zero
function."""
from agent_ctm import (
    TAPES, CONF, NN, OUT, TP, PM, itape, init, sng, reach, ones, halt, ex,
    phi, key, P3, NEW, QT, A3, K0 as KQ,
)

AUTHOR = "opus"
MOD = None
BV = "a b c d e i j k m n x y z"
TD = "( TMStep ` D )"
RT = "( t* ` R )"


def thm(label, text, concl, steps, dv=None, hyps=()):
    """Packs one theorem.  A hypothesis name that is not an earlier step is
    taken to be a closed set.mm theorem and gets a step of its own."""
    names = set(h[0] for h in hyps)
    full = []
    for st in steps:
        for r in st[2].split():
            if r not in names:
                full.append((r, r, ""))
                names.add(r)
        full.append(st)
        names.add(st[0])
    dvl = []
    if dv is not None:
        dvl = [f"$d {BV} $."] + [f"$d {BV} {v} $." for v in dv]
    return dict(
        label=label, lean=None, module=MOD, text=text, hyps=list(hyps),
        concl=f"|- {concl}", steps=full, dvlines=dvl,
    )


def imp(a, b):
    """Returns an implication."""
    return f"|- ( {a} -> {b} )"


P = "( A e. V /\\ B e. W )"
U = f"( {{ A }} u. ( {RT} \" {{ A }} ) )"

elrtrclun = thm(
    "elrtrclun",
    "Membership in the set of points reached from ` A ` together with ` A ` "
    "itself in the reflexive-transitive closure.",
    f"( {P} -> ( B e. {U} <-> ( A = B \\/ A {RT} B ) ) )",
    [
        ("e1", "elun", "", f"|- ( B e. {U} <-> ( B e. {{ A }} \\/ "
         f"B e. ( {RT} \" {{ A }} ) ) )"),
        ("s2", "simpr", "", imp(P, "B e. W")),
        ("e2a", "elsng", "", "|- ( B e. W -> ( B e. { A } <-> B = A ) )"),
        ("e2b", "syl", "s2 e2a"),
        ("e2c", "eqcom", "", "|- ( B = A <-> A = B )"),
        ("e2", "bitrdi", "e2b e2c"),
        ("e3", "elimasng", "", imp(P, f"( B e. ( {RT} \" {{ A }} ) <-> "
                                      f"<. A , B >. e. {RT} )")),
        ("e4", "df-br", "", f"|- ( A {RT} B <-> <. A , B >. e. {RT} )"),
        ("e5", "bitr4di", "e3 e4"),
        ("e6", "orbi12d", "e2 e5"),
        ("qed", "bitrid", "e1 e6"),
    ],
)

H = "( R e. V /\\ Fun R )"
HR = "( R e. V /\\ Rel R )"


def orr(x):
    """Returns ` ( A = x \\/ A ( t* ` R ) x ) ` ."""
    return f"( A = {x} \\/ A {RT} {x} )"


def hx(x):
    """Returns the halting hypothesis for ` x ` ."""
    return f"( {orr(x)} /\\ -. {x} e. dom R )"


PH = f"( {H} /\\ {hx('B')} /\\ {hx('C')} )"


def gen(p, x, y, nx, oy):
    """Steps ` p+12 ` : ( ( PH /\\ A = x ) -> A = y ) ."""
    c = f"( {PH} /\\ A = {x} )"
    c2 = f"( {c} /\\ A {RT} {y} )"
    return [
        (p + "1", "simpr", "", imp(c, f"A = {x}")),
        (p + "2", "adantr", nx, imp(c, f"-. {x} e. dom R")),
        (p + "3", "eleq1d", p + "1",
         imp(c, f"( A e. dom R <-> {x} e. dom R )")),
        (p + "4", "mtbird", f"{p}2 {p}3"),
        (p + "5", "adantr", "hvr", imp(c, HR)),
        (p + "6", "rtrclndm", "", imp(f"( {HR} /\\ A {RT} {y} /\\ "
                                      "-. A e. dom R )", f"A = {y}")),
        (p + "7a", "adantr", p + "5", imp(c2, HR)),
        (p + "7b", "simpr", "", imp(c2, f"A {RT} {y}")),
        (p + "7c", "adantr", p + "4", imp(c2, "-. A e. dom R")),
        (p + "7", "syl3anc", f"{p}7a {p}7b {p}7c {p}6"),
        (p + "8", "ex", p + "7"),
        (p + "9", "idd", "", imp(c, f"( A = {y} -> A = {y} )")),
        (p + "10", "jaod", f"{p}9 {p}8"),
        (p + "11", "adantr", oy, imp(c, orr(y))),
        (p + "12", "mpd", f"{p}11 {p}10"),
    ]


E2 = f"( ( {PH} /\\ A {RT} B ) /\\ A {RT} C )"

rtrclfunhalt2 = thm(
    "rtrclfunhalt2",
    "For a function, a point outside its domain that is equal to ` A ` or "
    "reached from ` A ` in the reflexive-transitive closure is unique, see "
    "~ rtrclfunhalt .",
    f"( {PH} -> B = C )",
    [
        ("h1", "simp1", "", imp(PH, H)),
        ("hv", "simpld", "h1"),
        ("hf", "simprd", "h1"),
        ("hr", "funrel", "", "|- ( Fun R -> Rel R )"),
        ("hrel", "syl", "hf hr"),
        ("hvr", "jca", "hv hrel"),
        ("nb", "simp2r", "", imp(PH, "-. B e. dom R")),
        ("nc", "simp3r", "", imp(PH, "-. C e. dom R")),
        ("ob", "simp2l", "", imp(PH, orr("B"))),
        ("oc", "simp3l", "", imp(PH, orr("C"))),
    ] + gen("g", "B", "C", "nb", "oc") + gen("k", "C", "B", "nc", "ob") + [
        ("b13", "eqtr3d", "g1 g12"),
        ("d1", "adantlr", "k12", imp(f"( ( {PH} /\\ A {RT} B ) /\\ A = C )",
                                     "A = B")),
        ("d2", "simpr", "", imp(f"( ( {PH} /\\ A {RT} B ) /\\ A = C )",
                                "A = C")),
        ("d3", "eqtr3d", "d1 d2"),
        ("d4", "rtrclfunhalt", "", imp(f"( {H} /\\ ( A {RT} B /\\ -. B e. "
                                       f"dom R ) /\\ ( A {RT} C /\\ -. C e. "
                                       "dom R ) )", "B = C")),
        ("d5", "ad2antrr", "h1", imp(E2, H)),
        ("d6", "simplr", "", imp(E2, f"A {RT} B")),
        ("d7", "ad2antrr", "nb", imp(E2, "-. B e. dom R")),
        ("d8", "jca", "d6 d7"),
        ("d9", "simpr", "", imp(E2, f"A {RT} C")),
        ("d10", "ad2antrr", "nc", imp(E2, "-. C e. dom R")),
        ("d11", "jca", "d9 d10"),
        ("d12", "syl3anc", "d5 d8 d11 d4"),
        ("d13", "adantr", "oc", imp(f"( {PH} /\\ A {RT} B )", orr("C"))),
        ("d14", "mpjaodan", "d3 d12 d13"),
        ("qed", "mpjaodan", "b13 d14 ob"),
    ],
)

F = "( TMFn ` D )"
RCH = reach("D", "x")
IX = init("x")
HY = halt("D", "y", "c")
HZ = halt("D", "z", "b")
EXB = f"E. b e. {RCH} {HZ}"
Q = f"( D e. _V /\\ ( x {F} y /\\ x {F} z ) )"
EE = f"E. c e. {RCH} E. b e. {RCH} ( {HY} /\\ {HZ} )"
K0 = f"( D e. _V /\\ ( c e. {RCH} /\\ b e. {RCH} ) )"
K = f"( {K0} /\\ ( {HY} /\\ {HZ} ) )"


def orc(v):
    """Returns the reachability disjunction for ` v ` ."""
    return f"( {IX} = {v} \\/ {IX} ( t* ` {TD} ) {v} )"


tmfnfun = thm(
    "tmfnfun",
    "The function computed by a Turing machine is a function:  the halting "
    "configuration reached from the initial one is unique.",
    f"Fun {F}",
    [
        ("t1", "tmfnbr", "", imp("D e. _V", f"( x {F} y <-> "
                                 f"{phi('D', 'x', 'y')} )")),
        ("t2", "biimpa", "t1"),
        ("t3", "simprd", "t2"),
        ("u1", "tmfnbr", "", imp("D e. _V", f"( x {F} z <-> "
                                 f"{phi('D', 'x', 'z')} )")),
        ("u2", "biimpa", "u1"),
        ("u3", "simprd", "u2"),
        ("r1", "eleq1", "", f"|- ( c = b -> ( c e. dom {TD} <-> "
         f"b e. dom {TD} ) )"),
        ("r2", "notbid", "r1"),
        ("r3", "fveq2", "", "|- ( c = b -> ( 2nd ` c ) = ( 2nd ` b ) )"),
        ("r4", "cnveqd", "r3"),
        ("r5", "imaeq1d", "r4", "|- ( c = b -> ( `' ( 2nd ` c ) \" { 1 } ) "
         "= ( `' ( 2nd ` b ) \" { 1 } ) )"),
        ("r6", "fveq2d", "r5", f"|- ( c = b -> {ones('c')} = {ones('b')} )"),
        ("r7", "eqeq2d", "r6", f"|- ( c = b -> ( z = {ones('c')} <-> "
         f"z = {ones('b')} ) )"),
        ("r8", "anbi12d", "r2 r7"),
        ("r9", "cbvrexvw", "r8", f"|- ( {ex('D', 'x', 'z')} <-> {EXB} )"),
        ("u4", "sylib", "u3 r9"),
        ("v1", "adantrr", "t3", imp(Q, ex("D", "x", "y"))),
        ("v2", "adantrl", "u4", imp(Q, EXB)),
        ("v3", "reeanv", "", f"|- ( {EE} <-> ( {ex('D', 'x', 'y')} /\\ "
         f"{EXB} ) )"),
        ("v4", "jca", "v1 v2"),
        ("v5", "sylibr", "v4 v3"),
        ("ox", "opex", "", f"|- {IX} e. _V"),
        ("vc", "vex", "", "|- c e. _V"),
        ("vb", "vex", "", "|- b e. _V"),
        ("k1", "elrtrclun", "", imp(f"( {IX} e. _V /\\ c e. _V )",
                                    f"( c e. {RCH} <-> {orc('c')} )")),
        ("k2", "mp2an", "ox vc k1"),
        ("k3", "biimpi", "k2"),
        ("l1", "elrtrclun", "", imp(f"( {IX} e. _V /\\ b e. _V )",
                                    f"( b e. {RCH} <-> {orc('b')} )")),
        ("l2", "mp2an", "ox vb l1"),
        ("l3", "biimpi", "l2"),
        ("k4", "simplrl", "", imp(K, f"c e. {RCH}")),
        ("l4", "simplrr", "", imp(K, f"b e. {RCH}")),
        ("k5", "syl", "k4 k3"),
        ("l5", "syl", "l4 l3"),
        ("hc", "simprl", "", imp(K, HY)),
        ("hb", "simprr", "", imp(K, HZ)),
        ("nc", "simpld", "hc"),
        ("yc", "simprd", "hc"),
        ("nb", "simpld", "hb"),
        ("zb", "simprd", "hb"),
        ("k6", "jca", "k5 nc"),
        ("l6", "jca", "l5 nb"),
        ("fx", "fvex", "", f"|- {TD} e. _V"),
        ("sf", "tmstepfun", "", f"|- Fun {TD}"),
        ("fv", "pm3.2i", "fx sf", f"|- ( {TD} e. _V /\\ Fun {TD} )"),
        ("fv2", "a1i", "fv", imp(K, f"( {TD} e. _V /\\ Fun {TD} )")),
        ("k7", "rtrclfunhalt2", "", imp(
            f"( ( {TD} e. _V /\\ Fun {TD} ) /\\ ( {orc('c')} /\\ -. c e. "
            f"dom {TD} ) /\\ ( {orc('b')} /\\ -. b e. dom {TD} ) )",
            "c = b")),
        ("k8", "syl3anc", "fv2 k6 l6 k7"),
        ("k9", "syl", "k8 r6"),
        ("k10", "eqtrd", "yc k9"),
        ("k11", "eqtr4d", "k10 zb"),
        ("k12", "ex", "k11"),
        ("w", "rexlimdvva", "k12", imp("D e. _V", f"( {EE} -> y = z )")),
        ("v6", "adantr", "w", imp(Q, f"( {EE} -> y = z )")),
        ("v7", "mpd", "v5 v6"),
        ("v8", "ex", "v7"),
        ("v9", "alrimiv", "v8", imp("D e. _V", f"A. z ( ( x {F} y /\\ "
                                    f"x {F} z ) -> y = z )")),
        ("v10", "alrimivv", "v9", imp("D e. _V", f"A. x A. y A. z ( ( x {F} "
                                      f"y /\\ x {F} z ) -> y = z )")),
        ("s1", "relxp", "", f"|- Rel {NN}"),
        ("s2", "relss", "", f"|- ( {F} C_ {NN} -> ( Rel {NN} -> Rel {F} ) )"),
        ("s0", "tmfnss", "", f"|- {F} C_ {NN}"),
        ("s3", "mp2", "s0 s1 s2"),
        ("s4", "a1i", "s3", imp("D e. _V", f"Rel {F}")),
        ("df", "dffun2", "", f"|- ( Fun {F} <-> ( Rel {F} /\\ A. x A. y "
         f"A. z ( ( x {F} y /\\ x {F} z ) -> y = z ) ) )"),
        ("a", "sylanbrc", "s4 v10 df"),
        ("n1", "fvprc", "", f"|- ( -. D e. _V -> {F} = (/) )"),
        ("n2", "funeq", "", f"|- ( {F} = (/) -> ( Fun {F} <-> Fun (/) ) )"),
        ("n3", "syl", "n1 n2"),
        ("b", "mpbiri", "fun0 n3"),
        ("qed", "pm2.61i", "a b"),
    ],
    ["D"],
)

PM0 = "( NN0 ^pm NN0 )"

tmfnpm = thm(
    "tmfnpm",
    "The function computed by a Turing machine is a partial function on the "
    "nonnegative integers.",
    f"{F} e. {PM0}",
    [
        ("a", "elpmg", "", imp("( NN0 e. _V /\\ NN0 e. _V )",
                               f"( {F} e. {PM0} <-> ( Fun {F} /\\ "
                               f"{F} C_ {NN} ) )")),
        ("b", "mp2an", "nn0ex nn0ex a"),
        ("f", "tmfnfun", "", f"|- Fun {F}"),
        ("s", "tmfnss", "", f"|- {F} C_ {NN}"),
        ("qed", "mpbir2an", "f s b"),
    ],
)

tmcompss = thm(
    "tmcompss",
    "Turing computable functions are partial functions on the nonnegative "
    "integers.",
    f"TMComp C_ {PM0}",
    [
        ("a", "tmfnpm", "", f"|- ( TMFn ` x ) e. {PM0}"),
        ("b", "rgenw", "a", f"|- A. x e. _V ( TMFn ` x ) e. {PM0}"),
        ("c", "fnfvrnss", "", f"|- ( ( TMFn Fn _V /\\ A. x e. _V ( TMFn ` x ) "
         f"e. {PM0} ) -> ran TMFn C_ {PM0} )"),
        ("d", "mp2an", "tmfnfn b c"),
        ("e", "imassrn", "", "|- ( TMFn \" TM ) C_ ran TMFn"),
        ("f", "sstri", "e d"),
        ("qed", "eqsstri", "df-tmcomp f"),
    ],
)

tmstepbr = thm(
    "tmstepbr",
    "One step of a machine in relation form, see ~ tmstepfv .",
    f"( {P3} -> {QT} {TD} {NEW} )",
    [
        ("a", "tmstepfv", "", imp(P3, f"( {TD} ` {QT} ) = {NEW}")),
        ("b1", "simp1", "", imp(P3, A3)),
        ("b2", "tmstepdmel", "", imp(A3, f"( {QT} e. dom {TD} <-> "
                                         f"{KQ} e. dom D )")),
        ("b3", "syl", "b1 b2"),
        ("b4", "simp3", "", imp(P3, f"( {KQ} e. dom D /\\ ( D ` {KQ} ) = "
                                    "<. <. R , S >. , M >. )")),
        ("b5", "simpld", "b4"),
        ("b", "mpbird", "b5 b3"),
        ("f", "tmstepfun", "", f"|- Fun {TD}"),
        ("f1", "a1i", "f", imp(P3, f"Fun {TD}")),
        ("c", "funbrfvb", "", imp(f"( Fun {TD} /\\ {QT} e. dom {TD} )",
                                  f"( ( {TD} ` {QT} ) = {NEW} <-> "
                                  f"{QT} {TD} {NEW} )")),
        ("d", "syl2anc", "f1 b c"),
        ("qed", "mpbid", "a d"),
    ],
    ["D", "Q", "T", "R", "S", "M", "V"],
)

IN = init("N")
RN = reach("D", "N")
OC = f"( {IN} = C \\/ {IN} ( t* ` {TD} ) C )"
HA = f"( D e. V /\\ N e. NN0 /\\ C e. {CONF} )"
HB = f"( {OC} /\\ -. C e. dom {TD} )"
MC = ones("C")
PP = f"( {HA} /\\ {HB} /\\ {MC} e. NN0 )"
EXN = f"E. c e. {RN} {halt('D', MC, 'c')}"

tmfnbrhalt = thm(
    "tmfnbrhalt",
    "A machine started on input ` N ` that reaches a halting configuration "
    "` C ` relates ` N ` to the number of ones on the tape of ` C ` .",
    f"( {PP} -> N {F} {MC} )",
    [
        ("p1", "simp1", "", imp(PP, HA)),
        ("d0", "simp1", "", imp(HA, "D e. V")),
        ("d", "syl", "p1 d0"),
        ("n0", "simp2", "", imp(HA, "N e. NN0")),
        ("n", "syl", "p1 n0"),
        ("c0", "simp3", "", imp(HA, f"C e. {CONF}")),
        ("c", "syl", "p1 c0"),
        ("hb", "simp2", "", imp(PP, HB)),
        ("or", "simpld", "hb"),
        ("nd", "simprd", "hb"),
        ("m", "simp3", "", imp(PP, f"{MC} e. NN0")),
        ("ox", "opex", "", f"|- {IN} e. _V"),
        ("ox1", "a1i", "ox", imp(PP, f"{IN} e. _V")),
        ("e1", "elrtrclun", "", imp(f"( {IN} e. _V /\\ C e. {CONF} )",
                                    f"( C e. {RN} <-> {OC} )")),
        ("e2", "syl2anc", "ox1 c e1"),
        ("e3", "mpbird", "or e2"),
        ("eq", "eqid", "", f"|- {MC} = {MC}"),
        ("eqa", "a1i", "eq", imp(PP, f"{MC} = {MC}")),
        ("h", "jca", "nd eqa"),
        ("s1", "eleq1", "", f"|- ( c = C -> ( c e. dom {TD} <-> "
         f"C e. dom {TD} ) )"),
        ("s2", "notbid", "s1"),
        ("s3", "fveq2", "", "|- ( c = C -> ( 2nd ` c ) = ( 2nd ` C ) )"),
        ("s4", "cnveqd", "s3"),
        ("s5", "imaeq1d", "s4", "|- ( c = C -> ( `' ( 2nd ` c ) \" { 1 } ) "
         "= ( `' ( 2nd ` C ) \" { 1 } ) )"),
        ("s6", "fveq2d", "s5", f"|- ( c = C -> {ones('c')} = {MC} )"),
        ("s7", "eqeq2d", "s6", f"|- ( c = C -> ( {MC} = {ones('c')} <-> "
         f"{MC} = {MC} ) )"),
        ("s8", "anbi12d", "s2 s7"),
        ("r", "rspcev", "s8", imp(f"( C e. {RN} /\\ {halt('D', MC, 'C')} )",
                                  EXN)),
        ("rr", "syl2anc", "e3 h r"),
        ("nm", "jca", "n m"),
        ("all", "jca", "nm rr"),
        ("t", "tmfnbr", "", imp("D e. V", f"( N {F} {MC} <-> "
                                f"{phi('D', 'N', MC)} )")),
        ("t2", "syl", "d t"),
        ("qed", "mpbird", "all t2"),
    ],
    ["C", "D", "N", "V"],
)

tmfnhalt = thm(
    "tmfnhalt",
    "The value of the function computed by a machine on input ` N ` when "
    "the machine started on ` N ` reaches the halting configuration ` C ` .",
    f"( {PP} -> ( {F} ` N ) = {MC} )",
    [
        ("a", "tmfnbrhalt", "", imp(PP, f"N {F} {MC}")),
        ("f", "tmfnfun", "", f"|- Fun {F}"),
        ("b", "funbrfv", "", imp(f"Fun {F}", f"( N {F} {MC} -> "
                                 f"( {F} ` N ) = {MC} )")),
        ("c", "ax-mp", "f b"),
        ("qed", "syl", "a c"),
    ],
    ["C", "D", "N", "V"],
)

LQ = f"( F Fn NN0 /\\ A. n e. NN0 n {F} ( F ` n ) )"

tmfneq = thm(
    "tmfneq",
    "A machine computes the function ` F ` on the nonnegative integers if it "
    "relates every ` n ` to its value ` ( F `` n ) ` .",
    f"( {LQ} -> {F} = F )",
    [
        ("a1", "tmfnfun", "", f"|- Fun {F}"),
        ("a2", "funfn", "", f"|- ( Fun {F} <-> {F} Fn dom {F} )"),
        ("a3", "mpbi", "a1 a2"),
        ("b1", "tmfnss", "", f"|- {F} C_ {NN}"),
        ("b2", "dmss", "", f"|- ( {F} C_ {NN} -> dom {F} C_ dom {NN} )"),
        ("b3", "ax-mp", "b1 b2"),
        ("b4", "dmxpss", "", f"|- dom {NN} C_ NN0"),
        ("b5", "sstri", "b3 b4"),
        ("b6", "a1i", "b5", imp(LQ, f"dom {F} C_ NN0")),
        ("r1", "funrel", "", f"|- ( Fun {F} -> Rel {F} )"),
        ("r2", "ax-mp", "a1 r1"),
        ("r3", "releldm", "", imp(f"( Rel {F} /\\ n {F} ( F ` n ) )",
                                  f"n e. dom {F}")),
        ("c1", "mpan", "r2 r3"),
        ("c2", "ralimi", "c1", imp(f"A. n e. NN0 n {F} ( F ` n )",
                                   f"A. n e. NN0 n e. dom {F}")),
        ("c3", "dfss3", "", f"|- ( NN0 C_ dom {F} <-> "
         f"A. n e. NN0 n e. dom {F} )"),
        ("c4", "sylibr", "c2 c3"),
        ("l2", "simpr", "", imp(LQ, f"A. n e. NN0 n {F} ( F ` n )")),
        ("c5", "syl", "l2 c4"),
        ("d1", "eqssd", "b6 c5"),
        ("d2", "fneq2", "", imp(f"dom {F} = NN0", f"( {F} Fn dom {F} <-> "
                                f"{F} Fn NN0 )")),
        ("d3", "syl", "d1 d2"),
        ("d4", "mpbii", "a3 d3"),
        ("l1", "simpl", "", imp(LQ, "F Fn NN0")),
        ("v1", "funbrfv", "", imp(f"Fun {F}", f"( n {F} ( F ` n ) -> "
                                  f"( {F} ` n ) = ( F ` n ) )")),
        ("v2", "ax-mp", "a1 v1"),
        ("v3", "ralimi", "v2", imp(f"A. n e. NN0 n {F} ( F ` n )",
                                   f"A. n e. NN0 ( {F} ` n ) = ( F ` n )")),
        ("v4", "syl", "l2 v3"),
        ("e", "eqfnfv", "", imp(f"( {F} Fn NN0 /\\ F Fn NN0 )",
                                f"( {F} = F <-> A. n e. NN0 ( {F} ` n ) = "
                                "( F ` n ) )")),
        ("e2", "syl2anc", "d4 l1 e"),
        ("qed", "mpbird", "v4 e2"),
    ],
    ["D", "F"],
)


def vsteps():
    """Steps ` o ` ( OUT e. _V ) and ` n ` ( NN e. _V ) ."""
    return [
        ("n", "xpex", "nn0ex nn0ex"),
        ("t", "tpex", "", f"|- {TP} e. _V"),
        ("o", "xpex", "n t"),
        ("vv", "pm3.2i", "o n"),
    ]


def pmsteps(m, dm, rn, f, k, fin):
    """Final steps from step ` f ` ( m : dm --> rn ), step ` k `
    ( dm C_ NN ) and step ` fin ` ( m e. Fin ) ."""
    return vsteps() + [
        ("g0", "fss", "", f"|- ( ( {m} : {dm} --> {rn} /\\ {rn} C_ {OUT} ) "
         f"-> {m} : {dm} --> {OUT} )"),
        ("g", "mp2an", f"{f} s2 g0"),
        ("gk", "pm3.2i", f"g {k}"),
        ("p0", "elpm2r", "", f"|- ( ( ( {OUT} e. _V /\\ {NN} e. _V ) /\\ ( "
         f"{m} : {dm} --> {OUT} /\\ {dm} C_ {NN} ) ) -> {m} e. {PM} )"),
        ("p", "mp2an", "vv gk p0"),
        ("e", "eltm", "", f"|- ( {m} e. TM <-> ( {m} e. {PM} /\\ "
         f"{m} e. Fin ) )"),
        ("qed", "mpbir2an", f"p {fin} e"),
    ]


MTP = "{ <. A , D >. , <. B , E >. , <. C , F >. }"
DTP = "{ A , B , C }"
RTP = "{ D , E , F }"

tmtp = thm(
    "tmtp",
    "A machine with three transitions given as an unordered triple of "
    "ordered pairs is a Turing machine.",
    f"{MTP} e. TM",
    [
        ("xa", "elexi", "1", "|- A e. _V"),
        ("xb", "elexi", "2", "|- B e. _V"),
        ("xc", "elexi", "3", "|- C e. _V"),
        ("xd", "elexi", "4", "|- D e. _V"),
        ("xe", "elexi", "5", "|- E e. _V"),
        ("xf", "elexi", "6", "|- F e. _V"),
        ("f", "ftp", "xa xb xc xd xe xf 7 8 9"),
        ("s0", "tpssi", "", f"|- ( ( D e. {OUT} /\\ E e. {OUT} /\\ F e. {OUT} "
         f") -> {RTP} C_ {OUT} )"),
        ("s2", "mp3an", "4 5 6 s0"),
        ("k0", "tpssi", "", f"|- ( ( A e. {NN} /\\ B e. {NN} /\\ C e. {NN} ) "
         f"-> {DTP} C_ {NN} )"),
        ("k", "mp3an", "1 2 3 k0"),
        ("fin", "tpfi", "", f"|- {MTP} e. Fin"),
    ] + pmsteps(MTP, DTP, RTP, "f", "k", "fin"),
    hyps=[
        ("1", f"|- A e. {NN}"), ("2", f"|- B e. {NN}"), ("3", f"|- C e. {NN}"),
        ("4", f"|- D e. {OUT}"), ("5", f"|- E e. {OUT}"),
        ("6", f"|- F e. {OUT}"), ("7", "|- A =/= B"), ("8", "|- A =/= C"),
        ("9", "|- B =/= C"),
    ],
)

MPR = "{ <. A , C >. , <. B , D >. }"

tmpr = thm(
    "tmpr",
    "A machine with two transitions given as an unordered pair of ordered "
    "pairs is a Turing machine.",
    f"{MPR} e. TM",
    [
        ("xa", "elexi", "1", "|- A e. _V"),
        ("xb", "elexi", "2", "|- B e. _V"),
        ("xc", "elexi", "3", "|- C e. _V"),
        ("xd", "elexi", "4", "|- D e. _V"),
        ("f0", "fpr", "xa xb xc xd"),
        ("f", "ax-mp", "5 f0"),
        ("s0", "prssi", "", f"|- ( ( C e. {OUT} /\\ D e. {OUT} ) -> "
         f"{{ C , D }} C_ {OUT} )"),
        ("s2", "mp2an", "3 4 s0"),
        ("k0", "prssi", "", f"|- ( ( A e. {NN} /\\ B e. {NN} ) -> "
         f"{{ A , B }} C_ {NN} )"),
        ("k", "mp2an", "1 2 k0"),
        ("fin", "prfi", "", f"|- {MPR} e. Fin"),
    ] + pmsteps(MPR, "{ A , B }", "{ C , D }", "f", "k", "fin"),
    hyps=[
        ("1", f"|- A e. {NN}"), ("2", f"|- B e. {NN}"),
        ("3", f"|- C e. {OUT}"), ("4", f"|- D e. {OUT}"),
        ("5", "|- A =/= B"),
    ],
)

MSN = "{ <. A , B >. }"

tmsn = thm(
    "tmsn",
    "A machine with one transition is a Turing machine.",
    f"{MSN} e. TM",
    [
        ("xa", "elexi", "1", "|- A e. _V"),
        ("xb", "elexi", "2", "|- B e. _V"),
        ("f0", "fsn", "xa xb", f"|- ( {MSN} : {{ A }} --> {{ B }} <-> "
         f"{MSN} = {MSN} )"),
        ("f1", "eqid", "", f"|- {MSN} = {MSN}"),
        ("f", "mpbir", "f1 f0"),
        ("s0", "snssi", "", f"|- ( B e. {OUT} -> {{ B }} C_ {OUT} )"),
        ("s2", "ax-mp", "2 s0"),
        ("k0", "snssi", "", f"|- ( A e. {NN} -> {{ A }} C_ {NN} )"),
        ("k", "ax-mp", "1 k0"),
        ("fin", "snfi", "", f"|- {MSN} e. Fin"),
    ] + pmsteps(MSN, "{ A }", "{ B }", "f", "k", "fin"),
    hyps=[("1", f"|- A e. {NN}"), ("2", f"|- B e. {OUT}")],
)


def tpf(x, v="i"):
    """Returns the tape with ones exactly on the set ` x ` ."""
    return f"( {v} e. ZZ |-> if ( {v} e. {x} , 1 , 0 ) )"


TX = tpf("X")
IFX = "if ( i e. X , 1 , 0 )"

tmtapecl = thm(
    "tmtapecl",
    "The tape with ones exactly on the integers in ` X ` is a tape, see "
    "~ tminitcl .",
    f"{TX} e. {TAPES}",
    [
        ("c", "ifcli", "1nn0 0nn0", f"|- {IFX} e. NN0"),
        ("a", "a1i", "c", imp("i e. ZZ", f"{IFX} e. NN0")),
        ("eq", "eqid", "", f"|- {TX} = {TX}"),
        ("f", "fmpti", "eq a"),
        ("e", "elmap", "nn0ex zex", f"|- ( {TX} e. {TAPES} <-> "
         f"{TX} : ZZ --> NN0 )"),
        ("qed", "mpbir", "f e"),
    ],
    ["X"],
)

tmtapefv = thm(
    "tmtapefv",
    "The symbol at cell ` A ` of the tape with ones exactly on ` X ` .",
    f"( A e. ZZ -> ( {TX} ` A ) = if ( A e. X , 1 , 0 ) )",
    [
        ("s1", "eleq1", "", "|- ( i = A -> ( i e. X <-> A e. X ) )"),
        ("s2", "ifbid", "s1", f"|- ( i = A -> {IFX} = "
         "if ( A e. X , 1 , 0 ) )"),
        ("eq", "eqid", "", f"|- {TX} = {TX}"),
        ("ie", "ifex", "1ex c0ex", "|- if ( A e. X , 1 , 0 ) e. _V"),
        ("qed", "fvmpt", "s2 eq ie"),
    ],
    ["A", "X"],
)

PRX = f"( `' {TX} \" {{ 1 }} )"

tmtapeones = thm(
    "tmtapeones",
    "The cells with a one on the tape with ones exactly on a set ` X ` of "
    "integers, see ~ tminitones .",
    f"( X C_ ZZ -> {PRX} = X )",
    [
        ("eq", "eqid", "", f"|- {TX} = {TX}"),
        ("p", "mptpreima", "eq", f"|- {PRX} = {{ i e. ZZ | {IFX} e. "
         "{ 1 } }"),
        ("q1", "elsn2", "1ex", f"|- ( {IFX} e. {{ 1 }} <-> {IFX} = 1 )"),
        ("q2", "eqcom", "", f"|- ( {IFX} = 1 <-> 1 = {IFX} )"),
        ("q3", "eqif", "", f"|- ( 1 = {IFX} <-> ( ( i e. X /\\ 1 = 1 ) \\/ "
         "( -. i e. X /\\ 1 = 0 ) ) )"),
        ("q4", "eqid", "", "|- 1 = 1"),
        ("q5", "biantru", "q4", "|- ( i e. X <-> ( i e. X /\\ 1 = 1 ) )"),
        ("q7", "neii", "ax-1ne0"),
        ("q8", "intnan", "q7", "|- -. ( -. i e. X /\\ 1 = 0 )"),
        ("q9", "biorfri", "q8", "|- ( ( i e. X /\\ 1 = 1 ) <-> ( ( i e. X /\\ "
         "1 = 1 ) \\/ ( -. i e. X /\\ 1 = 0 ) ) )"),
        ("q10", "bitri", "q5 q9"),
        ("q11", "3bitri", "q1 q2 q3"),
        ("q", "bitr4i", "q11 q10"),
        ("r", "rabbii", "q", f"|- {{ i e. ZZ | {IFX} e. {{ 1 }} }} = "
         "{ i e. ZZ | i e. X }"),
        ("w", "eqtri", "p r"),
        ("s", "dfin5", "", "|- ( ZZ i^i X ) = { i e. ZZ | i e. X }"),
        ("u", "eqtr4i", "w s"),
        ("t0", "sseqin2", "", "|- ( X C_ ZZ <-> ( ZZ i^i X ) = X )"),
        ("t", "biimpi", "t0"),
        ("qed", "eqtrid", "u t"),
    ],
    ["X"],
)


def lhs(s, x, m):
    """Returns the tape after writing ` s ` and shifting by ` m ` ."""
    return (f"( j e. ZZ |-> if ( ( j + {m} ) = 0 , {s} , "
            f"( {tpf(x)} ` ( j + {m} ) ) ) )")


def ys(x, m, w):
    """Returns the set of ones after writing ` w ` and shifting by ` m ` ."""
    op = "u." if w == "1" else "\\"
    return f"{{ k e. ZZ | ( k + {m} ) e. ( {x} {op} {{ 0 }} ) }}"


def tapestep(w):
    """Returns the steps of ~ tmtapestep1 or ~ tmtapestep0 ."""
    c = "( M e. ZZ /\\ j e. ZZ )"
    a = "( j + M ) = 0"
    b = "( j + M ) e. X"
    y = ys("X", "M", w)
    z = "( X u. { 0 } )" if w == "1" else "( X \\ { 0 } )"
    ibx = f"if ( {b} , 1 , 0 )"
    if w == "1":
        cond = f"( {a} \\/ {b} )"
        mid = [
            ("a7", "ifor", "", f"|- if ( {cond} , 1 , 0 ) = "
             f"if ( {a} , 1 , {ibx} )"),
            ("a8", "eqtr4di", "a6 a7"),
        ]
        sets = [
            ("b2", "elun", "", f"|- ( ( j + M ) e. {z} <-> ( {b} \\/ "
             "( j + M ) e. { 0 } ) )"),
            ("b3", "elsn2", "c0ex", f"|- ( ( j + M ) e. {{ 0 }} <-> {a} )"),
            ("b4", "orbi2i", "b3", f"|- ( ( {b} \\/ ( j + M ) e. {{ 0 }} ) "
             f"<-> ( {b} \\/ {a} ) )"),
            ("b5", "orcom", "", f"|- ( ( {b} \\/ {a} ) <-> {cond} )"),
            ("b6", "3bitri", "b2 b4 b5"),
        ]
    else:
        cond = f"( -. {a} /\\ {b} )"
        mid = [
            ("a7", "ifnot", "", f"|- if ( -. {a} , {ibx} , 0 ) = "
             f"if ( {a} , 0 , {ibx} )"),
            ("a7b", "eqtr4di", "a6 a7"),
            ("a7c", "ifan", "", f"|- if ( {cond} , 1 , 0 ) = "
             f"if ( -. {a} , {ibx} , 0 )"),
            ("a8", "eqtr4di", "a7b a7c"),
        ]
        sets = [
            ("b2", "eldif", "", f"|- ( ( j + M ) e. {z} <-> ( {b} /\\ "
             "-. ( j + M ) e. { 0 } ) )"),
            ("b3", "elsn2", "c0ex", f"|- ( ( j + M ) e. {{ 0 }} <-> {a} )"),
            ("b3n", "notbii", "b3"),
            ("b4", "anbi2i", "b3n", f"|- ( ( {b} /\\ -. ( j + M ) e. {{ 0 }} "
             f") <-> ( {b} /\\ -. {a} ) )"),
            ("b5", "ancom", "", f"|- ( ( {b} /\\ -. {a} ) <-> {cond} )"),
            ("b6", "3bitri", "b2 b4 b5"),
        ]
    return [
        ("a1", "simpr", "", imp(c, "j e. ZZ")),
        ("a2", "simpl", "", imp(c, "M e. ZZ")),
        ("a3", "zaddcld", "a1 a2"),
        ("a4", "tmtapefv", "", imp("( j + M ) e. ZZ", f"( {TX} ` ( j + M ) ) "
                                   f"= {ibx}")),
        ("a5", "syl", "a3 a4"),
        ("a6", "ifeq2d", "a5", imp(c, f"if ( {a} , {w} , ( {TX} ` "
                                      f"( j + M ) ) ) = if ( {a} , {w} , "
                                      f"{ibx} )")),
    ] + mid + [
        ("b0", "oveq1", "", "|- ( k = j -> ( k + M ) = ( j + M ) )"),
        ("b0b", "eleq1d", "b0", f"|- ( k = j -> ( ( k + M ) e. {z} <-> "
         f"( j + M ) e. {z} ) )"),
        ("b1", "elrab3", "b0b", imp("j e. ZZ", f"( j e. {y} <-> "
                                    f"( j + M ) e. {z} )")),
    ] + sets + [
        ("b7", "bitrdi", "b1 b6"),
        ("b8", "syl", "a1 b7"),
        ("b9", "ifbid", "b8", imp(c, f"if ( j e. {y} , 1 , 0 ) = "
                                     f"if ( {cond} , 1 , 0 )")),
        ("a9", "eqtr4d", "a8 b9"),
        ("a10", "mpteq2dva", "a9", imp("M e. ZZ", f"{lhs(w, 'X', 'M')} = "
                                       f"{tpf(y, 'j')}")),
        ("c1", "eleq1", "", f"|- ( j = i -> ( j e. {y} <-> i e. {y} ) )"),
        ("c2", "ifbid", "c1", f"|- ( j = i -> if ( j e. {y} , 1 , 0 ) = "
         f"if ( i e. {y} , 1 , 0 ) )"),
        ("c3", "cbvmptv", "c2", f"|- {tpf(y, 'j')} = {tpf(y)}"),
        ("qed", "eqtrdi", "a10 c3"),
    ]


tmtapestep1 = thm(
    "tmtapestep1",
    "Writing a one at the head and shifting by ` M ` the tape with ones "
    "exactly on ` X ` , in the form of ~ tmstepfv .",
    f"( M e. ZZ -> {lhs('1', 'X', 'M')} = {tpf(ys('X', 'M', '1'))} )",
    tapestep("1"),
    ["M", "X"],
)

tmtapestep0 = thm(
    "tmtapestep0",
    "Writing a zero at the head and shifting by ` M ` the tape with ones "
    "exactly on ` X ` , in the form of ~ tmstepfv .",
    f"( M e. ZZ -> {lhs('0', 'X', 'M')} = {tpf(ys('X', 'M', '0'))} )",
    tapestep("0"),
    ["M", "X"],
)


def p3(d, q, t, r, s, m):
    """Returns the antecedent of ~ tmstepbr for a machine that is a set."""
    k = f"<. {q} , ( {t} ` 0 ) >."
    return (f"( ( {d} e. _V /\\ {q} e. NN0 /\\ {t} e. {TAPES} ) /\\ ( {r} e. "
            f"NN0 /\\ {s} e. NN0 /\\ {m} e. ZZ ) /\\ ( {k} e. dom {d} /\\ "
            f"( {d} ` {k} ) = <. <. {r} , {s} >. , {m} >. ) )")


def newc(t, r, s, m):
    """Returns the configuration after one step, with bound variable j."""
    return (f"<. {r} , ( j e. ZZ |-> if ( ( j + {m} ) = 0 , {s} , "
            f"( {t} ` ( j + {m} ) ) ) ) >.")


def pp(d, n, c):
    """Returns the antecedent of ~ tmfnbrhalt for a machine that is a set."""
    td = f"( TMStep ` {d} )"
    return (f"( ( {d} e. _V /\\ {n} e. NN0 /\\ {c} e. {CONF} ) /\\ ( ( "
            f"{init(n)} = {c} \\/ {init(n)} ( t* ` {td} ) {c} ) /\\ -. {c} "
            f"e. dom {td} ) /\\ {ones(c)} e. NN0 )")


Z = "( X u. { 0 } )"
Y0X = ys("X", "0", "1")

tmsuclem1 = thm(
    "tmsuclem1",
    "Lemma for ~ tmcompsuc :  writing a one without moving adds the head "
    "cell to the set of ones.",
    f"( X C_ ZZ -> {Y0X} = {Z} )",
    [
        ("r1", "zcn", "", imp("k e. ZZ", "k e. CC")),
        ("r2", "addrid", "", imp("k e. CC", "( k + 0 ) = k")),
        ("r3", "syl", "r1 r2"),
        ("r4", "eleq1d", "r3", imp("k e. ZZ", f"( ( k + 0 ) e. {Z} <-> "
                                   f"k e. {Z} )")),
        ("r5", "rabbiia", "r4", f"|- {Y0X} = {{ k e. ZZ | k e. {Z} }}"),
        ("r6", "dfin5", "", f"|- ( ZZ i^i {Z} ) = {{ k e. ZZ | k e. {Z} }}"),
        ("r7", "eqtr4i", "r5 r6"),
        ("s1", "snssi", "", imp("0 e. ZZ", "{ 0 } C_ ZZ")),
        ("s2", "ax-mp", "0z s1"),
        ("s3", "unss", "", f"|- ( ( X C_ ZZ /\\ {{ 0 }} C_ ZZ ) <-> "
         f"{Z} C_ ZZ )"),
        ("s4", "biimpi", "s3"),
        ("s5", "mpan2", "s2 s4"),
        ("s6", "sseqin2", "", f"|- ( {Z} C_ ZZ <-> ( ZZ i^i {Z} ) = {Z} )"),
        ("s7", "sylib", "s5 s6"),
        ("qed", "eqtrid", "r7 s7"),
    ],
    ["X"],
)

L2 = "( X C_ ZZ /\\ X e. Fin /\\ -. 0 e. X )"
OY = f"( # ` ( `' {tpf(Y0X)} \" {{ 1 }} ) )"

tmsuclem2 = thm(
    "tmsuclem2",
    "Lemma for ~ tmcompsuc :  the number of ones after writing a one "
    "without moving on a cell that held a zero.",
    f"( {L2} -> {OY} = ( ( # ` X ) + 1 ) )",
    [
        ("a0", "tmtapeones", "", imp(f"{Y0X} C_ ZZ", f"( `' {tpf(Y0X)} \" "
                                     f"{{ 1 }} ) = {Y0X}")),
        ("a1", "ssrab2", "", f"|- {Y0X} C_ ZZ"),
        ("a2", "ax-mp", "a1 a0"),
        ("a", "fveq2i", "a2", f"|- {OY} = ( # ` {Y0X} )"),
        ("b0", "tmsuclem1", "", imp("X C_ ZZ", f"{Y0X} = {Z}")),
        ("b1", "simp1", "", imp(L2, "X C_ ZZ")),
        ("b2", "syl", "b1 b0"),
        ("b", "fveq2d", "b2", imp(L2, f"( # ` {Y0X} ) = ( # ` {Z} )")),
        ("c0", "hashunsng", "", imp("0 e. _V", "( ( X e. Fin /\\ -. 0 e. X ) "
                                    f"-> ( # ` {Z} ) = ( ( # ` X ) + 1 ) )")),
        ("c1", "ax-mp", "c0ex c0"),
        ("c2", "3simpc", "", imp(L2, "( X e. Fin /\\ -. 0 e. X )")),
        ("c", "syl", "c2 c1"),
        ("d", "eqtrd", "b c"),
        ("qed", "eqtrid", "a d"),
    ],
    ["X"],
)

XN = "( 0 ..^ N )"
IN1 = "( 1 ..^ ( N + 1 ) )"
IP = "( ( 0 - -u 1 ) ..^ ( N - -u 1 ) )"
UN = f"( {XN} u. {{ 0 }} )"
Y1 = ys(XN, "-u 1", "1")
CN = "( N e. NN /\\ k e. ZZ )"

tmsuclem3 = thm(
    "tmsuclem3",
    "Lemma for ~ tmcompsuc :  the ones after the first step on a positive "
    "input.",
    f"( N e. NN -> {Y1} = {IN1} )",
    [
        ("u0", "lbfzo0", "", f"|- ( 0 e. {XN} <-> N e. NN )"),
        ("u1", "biimpri", "u0"),
        ("u2", "snssi", "", imp(f"0 e. {XN}", f"{{ 0 }} C_ {XN}")),
        ("u3", "syl", "u1 u2"),
        ("u4", "ssequn2", "", f"|- ( {{ 0 }} C_ {XN} <-> {UN} = {XN} )"),
        ("u5", "sylib", "u3 u4"),
        ("u6", "eleq2d", "u5", imp("N e. NN", f"( ( k + -u 1 ) e. {UN} <-> "
                                   f"( k + -u 1 ) e. {XN} )")),
        ("u7", "adantr", "u6", imp(CN, f"( ( k + -u 1 ) e. {UN} <-> "
                                       f"( k + -u 1 ) e. {XN} )")),
        ("e0", "elfzomelpfzo", "", imp("( ( 0 e. ZZ /\\ N e. ZZ ) /\\ ( k e. "
                                       "ZZ /\\ -u 1 e. ZZ ) )",
                                       f"( k e. {IP} <-> ( k + -u 1 ) e. "
                                       f"{XN} )")),
        ("z0", "a1i", "0z", imp(CN, "0 e. ZZ")),
        ("z1", "nnz", "", imp("N e. NN", "N e. ZZ")),
        ("z2", "adantr", "z1", imp(CN, "N e. ZZ")),
        ("z3", "jca", "z0 z2"),
        ("z4", "simpr", "", imp(CN, "k e. ZZ")),
        ("z5", "a1i", "neg1z", imp(CN, "-u 1 e. ZZ")),
        ("z6", "jca", "z4 z5"),
        ("z7", "jca", "z3 z6"),
        ("e1", "syl", "z7 e0"),
        ("w0", "subneg", "", imp("( 0 e. CC /\\ 1 e. CC )",
                                 "( 0 - -u 1 ) = ( 0 + 1 )")),
        ("w1", "mp2an", "0cn ax-1cn w0"),
        ("w2", "eqtri", "w1 0p1e1"),
        ("w3", "subneg", "", imp("( N e. CC /\\ 1 e. CC )",
                                 "( N - -u 1 ) = ( N + 1 )")),
        ("w4", "mpan2", "ax-1cn w3"),
        ("w5", "nncn", "", imp("N e. NN", "N e. CC")),
        ("w6", "syl", "w5 w4"),
        ("w7", "a1i", "w2", imp("N e. NN", "( 0 - -u 1 ) = 1")),
        ("w8", "oveq12d", "w7 w6", imp("N e. NN", f"{IP} = {IN1}")),
        ("w9", "eleq2d", "w8", imp("N e. NN", f"( k e. {IP} <-> "
                                   f"k e. {IN1} )")),
        ("w10", "adantr", "w9", imp(CN, f"( k e. {IP} <-> k e. {IN1} )")),
        ("f1", "bitr4d", "u7 e1"),
        ("f2", "bitrd", "f1 w10"),
        ("f3", "rabbidva", "f2", imp("N e. NN", f"{Y1} = "
                                     f"{{ k e. ZZ | k e. {IN1} }}")),
        ("g1", "dfin5", "", f"|- ( ZZ i^i {IN1} ) = "
         f"{{ k e. ZZ | k e. {IN1} }}"),
        ("g2", "sseqin2", "", f"|- ( {IN1} C_ ZZ <-> ( ZZ i^i {IN1} ) = "
         f"{IN1} )"),
        ("g2a", "fzossz", "", f"|- {IN1} C_ ZZ"),
        ("g3", "mpbi", "g2a g2"),
        ("g4", "eqtr3i", "g1 g3"),
        ("qed", "eqtrdi", "f3 g4"),
    ],
    ["N"],
)

K1 = "<. 0 , 0 >."
K2 = "<. 0 , 1 >."
K3 = "<. 1 , 0 >."
V1 = "<. <. 2 , 1 >. , 0 >."
V2 = "<. <. 1 , 1 >. , -u 1 >."
DS = f"{{ <. {K1} , {V1} >. , <. {K2} , {V2} >. , <. {K3} , {V1} >. }}"
TDS = f"( TMStep ` {DS} )"
TFS = f"( TMFn ` {DS} )"
DTS = f"{{ {K1} , {K2} , {K3} }}"


def neqsteps():
    """Steps ` e12 ` , ` e13 ` , ` e23 ` : the keys are distinct."""
    return [
        ("d12", "opthne", "c0ex c0ex", f"|- ( {K1} =/= {K2} <-> "
         "( 0 =/= 0 \\/ 0 =/= 1 ) )"),
        ("o12", "olci", "0ne1", "|- ( 0 =/= 0 \\/ 0 =/= 1 )"),
        ("e12", "mpbir", "o12 d12"),
        ("d13", "opthne", "c0ex c0ex", f"|- ( {K1} =/= {K3} <-> "
         "( 0 =/= 1 \\/ 0 =/= 0 ) )"),
        ("o13", "orci", "0ne1", "|- ( 0 =/= 1 \\/ 0 =/= 0 )"),
        ("e13", "mpbir", "o13 d13"),
        ("d23", "opthne", "c0ex 1ex", f"|- ( {K2} =/= {K3} <-> "
         "( 0 =/= 1 \\/ 1 =/= 0 ) )"),
        ("o23", "orci", "0ne1", "|- ( 0 =/= 1 \\/ 1 =/= 0 )"),
        ("e23", "mpbir", "o23 d23"),
    ]


def dmsteps():
    """Steps ` ov1 ` , ` ov2 ` and ` dm ` : the domain of the machine."""
    return [
        ("ov1", "opex", "", f"|- {V1} e. _V"),
        ("ov2", "opex", "", f"|- {V2} e. _V"),
        ("dm", "dmtpop", "ov1 ov2 ov1", f"|- dom {DS} = {DTS}"),
    ]


tmsuc = thm(
    "tmsuc",
    "The machine of ~ tmcompsuc is a Turing machine:  in state 0 reading 0 "
    "it writes 1 and halts in state 2, in state 0 reading 1 it moves left "
    "to state 1, and in state 1 reading 0 it writes 1 and halts in "
    "state 2.",
    f"{DS} e. TM",
    [
        ("nk1", "opelxpi", "", imp("( 0 e. NN0 /\\ 0 e. NN0 )",
                                   f"{K1} e. {NN}")),
        ("k1", "mp2an", "0nn0 0nn0 nk1"),
        ("nk2", "opelxpi", "", imp("( 0 e. NN0 /\\ 1 e. NN0 )",
                                   f"{K2} e. {NN}")),
        ("k2", "mp2an", "0nn0 1nn0 nk2"),
        ("nk3", "opelxpi", "", imp("( 1 e. NN0 /\\ 0 e. NN0 )",
                                   f"{K3} e. {NN}")),
        ("k3", "mp2an", "1nn0 0nn0 nk3"),
        ("n21", "opelxpi", "", imp("( 2 e. NN0 /\\ 1 e. NN0 )",
                                   f"<. 2 , 1 >. e. {NN}")),
        ("p21", "mp2an", "2nn0 1nn0 n21"),
        ("n11", "opelxpi", "", imp("( 1 e. NN0 /\\ 1 e. NN0 )",
                                   f"<. 1 , 1 >. e. {NN}")),
        ("p11", "mp2an", "1nn0 1nn0 n11"),
        ("t0", "tpid2", "c0ex", f"|- 0 e. {TP}"),
        ("xn", "negex", "", "|- -u 1 e. _V"),
        ("tm", "tpid1", "xn", f"|- -u 1 e. {TP}"),
        ("nv1", "opelxpi", "", imp(f"( <. 2 , 1 >. e. {NN} /\\ 0 e. {TP} )",
                                   f"{V1} e. {OUT}")),
        ("v1", "mp2an", "p21 t0 nv1"),
        ("nv2", "opelxpi", "", imp(f"( <. 1 , 1 >. e. {NN} /\\ -u 1 e. {TP} )",
                                   f"{V2} e. {OUT}")),
        ("v2", "mp2an", "p11 tm nv2"),
    ] + neqsteps() + [
        ("qed", "tmtp", "k1 k2 k3 v1 v2 v1 e12 e13 e23"),
    ],
)

X2 = "<. 2 , ( T ` 0 ) >."

tmsucdm = thm(
    "tmsucdm",
    "The machine of ~ tmsuc has no transition in state 2.",
    f"-. {X2} e. dom {DS}",
    dmsteps() + [
        ("x", "opex", "", f"|- {X2} e. _V"),
        ("e", "eltp", "x", f"|- ( {X2} e. {DTS} <-> ( {X2} = {K1} \\/ "
         f"{X2} = {K2} \\/ {X2} = {K3} ) )"),
        ("fx", "fvex", "", "|- ( T ` 0 ) e. _V"),
        ("h1", "opth1", "2ex fx", imp(f"{X2} = {K1}", "2 = 0")),
        ("h2", "opth1", "2ex fx", imp(f"{X2} = {K2}", "2 = 0")),
        ("h3", "opth1", "2ex fx", imp(f"{X2} = {K3}", "2 = 1")),
        ("n20", "neii", "2ne0"),
        ("n21a", "necomi", "1ne2"),
        ("n21", "neii", "n21a"),
        ("m1", "mto", "n20 h1"),
        ("m2", "mto", "n20 h2"),
        ("m3", "mto", "n21 h3"),
        ("a", "3pm3.2i", "m1 m2 m3"),
        ("b", "3ioran", "", f"|- ( -. ( {X2} = {K1} \\/ {X2} = {K2} \\/ "
         f"{X2} = {K3} ) <-> ( -. {X2} = {K1} /\\ -. {X2} = {K2} /\\ "
         f"-. {X2} = {K3} ) )"),
        ("c", "mpbir", "a b"),
        ("f", "mtbir", "c e"),
        ("g", "eleq2i", "dm", f"|- ( {X2} e. dom {DS} <-> {X2} e. {DTS} )"),
        ("qed", "mtbir", "f g"),
    ],
)


def rrsteps(td=TDS):
    """Step ` rr ` : the step function of the machine is a set relation."""
    return [
        ("rr0", "fvex", "", f"|- {td} e. _V"),
        ("rr1", "tmstepfun", "", f"|- Fun {td}"),
        ("rr2", "funrel", "", f"|- ( Fun {td} -> Rel {td} )"),
        ("rr3", "ax-mp", "rr1 rr2"),
        ("rr", "pm3.2i", "rr0 rr3"),
    ]


def finsteps(n, y, ph):
    """Steps for the halting configuration ` <. 2 , tape y >. ` : ` cc2 `
    ( it is a configuration ) and ` nd ` ( it halts )."""
    t = tpf(y, "x")
    c = f"<. 2 , {t} >."
    return [
        ("cc", "tmtapecl", "", f"|- {t} e. {TAPES}"),
        ("cc1", "opelxpi", "", imp(f"( 2 e. NN0 /\\ {t} e. {TAPES} )",
                                   f"{c} e. {CONF}")),
        ("cc2", "mp2an", "2nn0 cc cc1"),
        ("nd0", "tmstepdmel", "", imp(f"( {DS} e. _V /\\ 2 e. NN0 /\\ {t} e. "
                                      f"{TAPES} )", f"( {c} e. dom {TDS} <-> "
                                      f"<. 2 , ( {t} ` 0 ) >. e. dom {DS} )")),
        ("nd1", "mp3an", "dsx 2nn0 cc nd0"),
        ("nd2", "tmsucdm", "", f"|- -. <. 2 , ( {t} ` 0 ) >. e. dom {DS}"),
        ("nd", "mtbir", "nd2 nd1"),
        ("tx", "mptex", "zex", f"|- {t} e. _V"),
        ("o2", "op2nd", "2ex tx", f"|- ( 2nd ` {c} ) = {t}"),
        ("o3", "cnveqi", "o2"),
        ("o4", "imaeq1i", "o3", f"|- ( `' ( 2nd ` {c} ) \" {{ 1 }} ) = "
         f"( `' {t} \" {{ 1 }} )"),
        ("o5", "fveq2i", "o4", f"|- {ones(c)} = ( # ` ( `' {t} \" "
         "{ 1 } ) )"),
    ]


X0 = "( 0 ..^ 0 )"
T0 = tpf(X0)
Y0 = ys(X0, "0", "1")
C0 = f"<. 2 , {tpf(Y0, 'x')} >."
I0 = init("0")

tmsuc0 = thm(
    "tmsuc0",
    "The machine of ~ tmsuc maps 0 to 1.",
    f"0 {TFS} ( 0 + 1 )",
    dmsteps() + neqsteps() + rrsteps() + [
        ("z1", "fzo0", "", f"|- {X0} = (/)"),
        ("n0a", "eleq2i", "z1", f"|- ( 0 e. {X0} <-> 0 e. (/) )"),
        ("n0b", "noel", "", "|- -. 0 e. (/)"),
        ("n0", "mtbir", "n0b n0a"),
        ("f0", "tmtapefv", "", imp("0 e. ZZ", f"( {T0} ` 0 ) = "
                                   f"if ( 0 e. {X0} , 1 , 0 )")),
        ("f1", "ax-mp", "0z f0"),
        ("f2", "iffalse", "", imp(f"-. 0 e. {X0}",
                                  f"if ( 0 e. {X0} , 1 , 0 ) = 0")),
        ("f3", "ax-mp", "n0 f2"),
        ("f4", "eqtri", "f1 f3"),
        ("ky", "opeq2i", "f4", f"|- <. 0 , ( {T0} ` 0 ) >. = {K1}"),
        ("ok1", "opex", "", f"|- {K1} e. _V"),
        ("tk1", "tpid1", "ok1", f"|- {K1} e. {DTS}"),
        ("ik1", "eleqtrri", "tk1 dm"),
        ("ik", "eqeltri", "ky ik1"),
        ("fv1", "fvtp1", "ok1 ov1", imp(f"( {K1} =/= {K2} /\\ {K1} =/= {K3} )",
                                        f"( {DS} ` {K1} ) = {V1}")),
        ("fv1b", "mp2an", "e12 e13 fv1"),
        ("kv", "fveq2i", "ky", f"|- ( {DS} ` <. 0 , ( {T0} ` 0 ) >. ) = "
         f"( {DS} ` {K1} )"),
        ("kv2", "eqtri", "kv fv1b"),
        ("dsx", "tpex", "", f"|- {DS} e. _V"),
        ("tc", "tminitcl", "", f"|- {T0} e. {TAPES}"),
        ("h1", "3pm3.2i", "dsx 0nn0 tc"),
        ("h2", "3pm3.2i", "2nn0 1nn0 0z"),
        ("h3", "pm3.2i", "ik kv2"),
        ("h", "3pm3.2i", "h1 h2 h3"),
        ("sb", "tmstepbr", "", imp(p3(DS, "0", T0, "2", "1", "0"),
                                   f"<. 0 , {T0} >. {TDS} "
                                   f"{newc(T0, '2', '1', '0')}")),
        ("s1", "ax-mp", "h sb"),
        ("ts", "tmtapestep1", "", imp("0 e. ZZ", f"{lhs('1', X0, '0')} = "
                                      f"{tpf(Y0)}")),
        ("vc1", "eleq1", "", f"|- ( i = x -> ( i e. {Y0} <-> x e. {Y0} ) )"),
        ("vc2", "ifbid", "vc1", f"|- ( i = x -> if ( i e. {Y0} , 1 , 0 ) "
         f"= if ( x e. {Y0} , 1 , 0 ) )"),
        ("vc3", "cbvmptv", "vc2", f"|- {tpf(Y0)} = {tpf(Y0, 'x')}"),
        ("ts1", "ax-mp", "0z ts"),
        ("ts1b", "eqtri", "ts1 vc3"),
        ("ts2", "opeq2i", "ts1b", f"|- {newc(T0, '2', '1', '0')} = {C0}"),
        ("s2", "breqtri", "s1 ts2"),
        ("t1", "rtrclbr1", "", imp(f"( ( {TDS} e. _V /\\ Rel {TDS} ) /\\ "
                                   f"{I0} {TDS} {C0} )",
                                   f"{I0} ( t* ` {TDS} ) {C0}")),
        ("t2", "mp2an", "rr s2 t1"),
        ("t3", "olci", "t2", f"|- ( {I0} = {C0} \\/ {I0} ( t* ` {TDS} ) "
         f"{C0} )"),
    ] + finsteps("0", Y0, None) + [
        ("hb", "pm3.2i", "t3 nd"),
        ("c0", "tmsuclem2", "", imp(f"( {X0} C_ ZZ /\\ {X0} e. Fin /\\ "
                                    f"-. 0 e. {X0} )", f"( # ` ( `' "
                                    f"{tpf(Y0, 'x')} \" {{ 1 }} ) ) = ( ( # ` "
                                    f"{X0} ) + 1 )")),
        ("fs", "fzossz", "", f"|- {X0} C_ ZZ"),
        ("ff", "fzofi", "", f"|- {X0} e. Fin"),
        ("c1", "mp3an", "fs ff n0 c0"),
        ("c2", "hashfzo0", "", imp("0 e. NN0", f"( # ` {X0} ) = 0")),
        ("c3", "ax-mp", "0nn0 c2"),
        ("c4", "oveq1i", "c3", f"|- ( ( # ` {X0} ) + 1 ) = ( 0 + 1 )"),
        ("c5", "3eqtri", "o5 c1 c4"),
        ("c6", "peano2nn0", "", imp("0 e. NN0", "( 0 + 1 ) e. NN0")),
        ("c7", "ax-mp", "0nn0 c6"),
        ("c8", "eqeltri", "c5 c7"),
        ("a1", "3pm3.2i", "dsx 0nn0 cc2"),
        ("all", "3pm3.2i", "a1 hb c8"),
        ("fb", "tmfnbrhalt", "", imp(pp(DS, "0", C0), f"0 {TFS} {ones(C0)}")),
        ("fb1", "ax-mp", "all fb"),
        ("qed", "breqtri", "fb1 c5"),
    ],
    [],
)

TN = itape("N")
INN = init("N")
Y2 = ys(IN1, "0", "1")
C1 = f"<. 1 , {tpf(IN1)} >."
CF = f"<. 2 , {tpf(Y2, 'x')} >."
PH = "N e. NN"

tmsucnn = thm(
    "tmsucnn",
    "The machine of ~ tmsuc maps a positive integer ` N ` to ` N + 1 ` .",
    f"( N e. NN -> N {TFS} ( N + 1 ) )",
    dmsteps() + neqsteps() + rrsteps() + [
        ("dsx", "tpex", "", f"|- {DS} e. _V"),
        ("f0", "tmtapefv", "", imp("0 e. ZZ", f"( {TN} ` 0 ) = "
                                   f"if ( 0 e. {XN} , 1 , 0 )")),
        ("f1", "ax-mp", "0z f0"),
        ("l0", "lbfzo0", "", f"|- ( 0 e. {XN} <-> N e. NN )"),
        ("l1", "biimpri", "l0"),
        ("f2", "iftrue", "", imp(f"0 e. {XN}",
                                 f"if ( 0 e. {XN} , 1 , 0 ) = 1")),
        ("f3", "syl", "l1 f2"),
        ("f4", "eqtrid", "f1 f3"),
        ("ky", "opeq2d", "f4", imp(PH, f"<. 0 , ( {TN} ` 0 ) >. = {K2}")),
        ("ok2", "opex", "", f"|- {K2} e. _V"),
        ("tk2", "tpid2", "ok2", f"|- {K2} e. {DTS}"),
        ("ik2", "eleqtrri", "tk2 dm"),
        ("ik2a", "a1i", "ik2", imp(PH, f"{K2} e. dom {DS}")),
        ("ik", "eqeltrd", "ky ik2a"),
        ("fv2", "fvtp2", "ok2 ov2", imp(f"( {K1} =/= {K2} /\\ {K2} =/= {K3} )",
                                        f"( {DS} ` {K2} ) = {V2}")),
        ("fv2b", "mp2an", "e12 e23 fv2"),
        ("kv", "fveq2d", "ky", imp(PH, f"( {DS} ` <. 0 , ( {TN} ` 0 ) >. ) = "
                                       f"( {DS} ` {K2} )")),
        ("fv2c", "a1i", "fv2b", imp(PH, f"( {DS} ` {K2} ) = {V2}")),
        ("kv2", "eqtrd", "kv fv2c"),
        ("tc", "tminitcl", "", f"|- {TN} e. {TAPES}"),
        ("h1", "3pm3.2i", "dsx 0nn0 tc"),
        ("h1a", "a1i", "h1", imp(PH, f"( {DS} e. _V /\\ 0 e. NN0 /\\ {TN} e. "
                                     f"{TAPES} )")),
        ("h2", "3pm3.2i", "1nn0 1nn0 neg1z"),
        ("h2a", "a1i", "h2", imp(PH, "( 1 e. NN0 /\\ 1 e. NN0 /\\ "
                                     "-u 1 e. ZZ )")),
        ("h3", "jca", "ik kv2"),
        ("h", "3jca", "h1a h2a h3"),
        ("sb", "tmstepbr", "", imp(p3(DS, "0", TN, "1", "1", "-u 1"),
                                   f"<. 0 , {TN} >. {TDS} "
                                   f"{newc(TN, '1', '1', '-u 1')}")),
        ("s1", "syl", "h sb"),
        ("ts", "tmtapestep1", "", imp("-u 1 e. ZZ", f"{lhs('1', XN, '-u 1')} "
                                      f"= {tpf(Y1)}")),
        ("ts1", "ax-mp", "neg1z ts"),
        ("y", "tmsuclem3", "", imp(PH, f"{Y1} = {IN1}")),
        ("y1", "eleq2d", "y", imp(PH, f"( i e. {Y1} <-> i e. {IN1} )")),
        ("y2", "ifbid", "y1", imp(PH, f"if ( i e. {Y1} , 1 , 0 ) = "
                                      f"if ( i e. {IN1} , 1 , 0 )")),
        ("y3", "mpteq2dv", "y2", imp(PH, f"{tpf(Y1)} = {tpf(IN1)}")),
        ("y4", "eqtrid", "ts1 y3"),
        ("y5", "opeq2d", "y4", imp(PH, f"{newc(TN, '1', '1', '-u 1')} = "
                                       f"{C1}")),
        ("s2", "breqtrd", "s1 y5"),
        ("g0", "tmtapefv", "", imp("0 e. ZZ", f"( {tpf(IN1)} ` 0 ) = "
                                   f"if ( 0 e. {IN1} , 1 , 0 )")),
        ("g0a", "ax-mp", "0z g0"),
        ("n1", "elfzole1", "", imp(f"0 e. {IN1}", "1 <_ 0")),
        ("n2", "ltnle", "", imp("( 0 e. RR /\\ 1 e. RR )",
                                "( 0 < 1 <-> -. 1 <_ 0 )")),
        ("n3", "mp2an", "0re 1re n2"),
        ("n4", "mpbi", "0lt1 n3"),
        ("n5", "mto", "n4 n1"),
        ("g1", "iffalse", "", imp(f"-. 0 e. {IN1}",
                                  f"if ( 0 e. {IN1} , 1 , 0 ) = 0")),
        ("g1a", "ax-mp", "n5 g1"),
        ("g2", "eqtri", "g0a g1a"),
        ("ky2", "opeq2i", "g2", f"|- <. 1 , ( {tpf(IN1)} ` 0 ) >. = {K3}"),
        ("ok3", "opex", "", f"|- {K3} e. _V"),
        ("tk3", "tpid3", "ok3", f"|- {K3} e. {DTS}"),
        ("ik3", "eleqtrri", "tk3 dm"),
        ("ikk", "eqeltri", "ky2 ik3"),
        ("fv3", "fvtp3", "ok3 ov1", imp(f"( {K1} =/= {K3} /\\ {K2} =/= {K3} )",
                                        f"( {DS} ` {K3} ) = {V1}")),
        ("fv3b", "mp2an", "e13 e23 fv3"),
        ("kv3", "fveq2i", "ky2", f"|- ( {DS} ` <. 1 , ( {tpf(IN1)} ` 0 ) >. "
         f") = ( {DS} ` {K3} )"),
        ("kv4", "eqtri", "kv3 fv3b"),
        ("tci", "tmtapecl", "", f"|- {tpf(IN1)} e. {TAPES}"),
        ("hh1", "3pm3.2i", "dsx 1nn0 tci"),
        ("hh2", "3pm3.2i", "2nn0 1nn0 0z"),
        ("hh3", "pm3.2i", "ikk kv4"),
        ("hh", "3pm3.2i", "hh1 hh2 hh3"),
        ("sb2", "tmstepbr", "", imp(p3(DS, "1", tpf(IN1), "2", "1", "0"),
                                    f"{C1} {TDS} "
                                    f"{newc(tpf(IN1), '2', '1', '0')}")),
        ("s3", "ax-mp", "hh sb2"),
        ("ts2", "tmtapestep1", "", imp("0 e. ZZ", f"{lhs('1', IN1, '0')} = "
                                       f"{tpf(Y2)}")),
        ("vc1", "eleq1", "", f"|- ( i = x -> ( i e. {Y2} <-> x e. {Y2} ) )"),
        ("vc2", "ifbid", "vc1", f"|- ( i = x -> if ( i e. {Y2} , 1 , 0 ) "
         f"= if ( x e. {Y2} , 1 , 0 ) )"),
        ("vc3", "cbvmptv", "vc2", f"|- {tpf(Y2)} = {tpf(Y2, 'x')}"),
        ("ts3a", "ax-mp", "0z ts2"),
        ("ts3", "eqtri", "ts3a vc3"),
        ("ts4", "opeq2i", "ts3", f"|- {newc(tpf(IN1), '2', '1', '0')} = "
         f"{CF}"),
        ("s4", "breqtri", "s3 ts4"),
        ("t1", "rtrclbr1", "", imp(f"( ( {TDS} e. _V /\\ Rel {TDS} ) /\\ "
                                   f"{INN} {TDS} {C1} )",
                                   f"{INN} ( t* ` {TDS} ) {C1}")),
        ("t2", "mpan", "rr t1"),
        ("t3", "syl", "s2 t2"),
        ("t4", "rtrclstepr", "", imp(f"( ( {TDS} e. _V /\\ Rel {TDS} ) /\\ "
                                     f"{INN} ( t* ` {TDS} ) {C1} /\\ {C1} "
                                     f"{TDS} {CF} )",
                                     f"{INN} ( t* ` {TDS} ) {CF}")),
        ("rra", "a1i", "rr", imp(PH, f"( {TDS} e. _V /\\ Rel {TDS} )")),
        ("s4a", "a1i", "s4", imp(PH, f"{C1} {TDS} {CF}")),
        ("t5", "syl3anc", "rra t3 s4a t4"),
        ("t6", "olcd", "t5", imp(PH, f"( {INN} = {CF} \\/ {INN} ( t* ` "
                                     f"{TDS} ) {CF} )")),
    ] + finsteps("N", Y2, PH) + [
        ("nda", "a1i", "nd", imp(PH, f"-. {CF} e. dom {TDS}")),
        ("hb", "jca", "t6 nda"),
        ("c0", "tmsuclem2", "", imp(f"( {IN1} C_ ZZ /\\ {IN1} e. Fin /\\ "
                                    f"-. 0 e. {IN1} )", f"( # ` ( `' "
                                    f"{tpf(Y2, 'x')} \" {{ 1 }} ) ) = ( ( # ` "
                                    f"{IN1} ) + 1 )")),
        ("fs", "fzossz", "", f"|- {IN1} C_ ZZ"),
        ("ff", "fzofi", "", f"|- {IN1} e. Fin"),
        ("c1", "mp3an", "fs ff n5 c0"),
        ("c1b", "eqtri", "o5 c1"),
        ("hz0", "peano2nn", "", imp(PH, "( N + 1 ) e. NN")),
        ("hz1", "elnnuz", "", "|- ( ( N + 1 ) e. NN <-> ( N + 1 ) e. "
         "( ZZ>= ` 1 ) )"),
        ("hz2", "sylib", "hz0 hz1"),
        ("hz3", "hashfzo", "", imp("( N + 1 ) e. ( ZZ>= ` 1 )",
                                   f"( # ` {IN1} ) = ( ( N + 1 ) - 1 )")),
        ("hz4", "syl", "hz2 hz3"),
        ("hz5", "pncan", "", imp("( N e. CC /\\ 1 e. CC )",
                                 "( ( N + 1 ) - 1 ) = N")),
        ("hz6", "mpan2", "ax-1cn hz5"),
        ("hz6a", "nncn", "", imp(PH, "N e. CC")),
        ("hz7", "syl", "hz6a hz6"),
        ("hz8", "eqtrd", "hz4 hz7"),
        ("c2", "oveq1d", "hz8", imp(PH, f"( ( # ` {IN1} ) + 1 ) = "
                                        "( N + 1 )")),
        ("c3", "eqtrid", "c1b c2"),
        ("c4", "nnnn0", "", imp(PH, "N e. NN0")),
        ("c5", "peano2nn0", "", imp("N e. NN0", "( N + 1 ) e. NN0")),
        ("c6", "syl", "c4 c5"),
        ("c7", "eqeltrd", "c3 c6"),
        ("dsa", "a1i", "dsx", imp(PH, f"{DS} e. _V")),
        ("cca", "a1i", "cc2", imp(PH, f"{CF} e. {CONF}")),
        ("a1", "3jca", "dsa c4 cca"),
        ("all", "3jca", "a1 hb c7"),
        ("fb", "tmfnbrhalt", "", imp(pp(DS, "N", CF), f"N {TFS} {ones(CF)}")),
        ("fb1", "syl", "all fb"),
        ("qed", "breqtrd", "fb1 c3"),
    ],
    ["N"],
)

GX = "( x e. NN0 |-> ( x + 1 ) )"
GN = "( n e. NN0 |-> ( n + 1 ) )"

tmcompsuc = thm(
    "tmcompsuc",
    "The successor function on the nonnegative integers is Turing "
    "computable, by the machine of ~ tmsuc .",
    f"{GN} e. TMComp",
    [
        ("a", "tmsucnn", "", imp("n e. NN", f"n {TFS} ( n + 1 )")),
        ("b0", "tmsuc0", "", f"|- 0 {TFS} ( 0 + 1 )"),
        ("b1a", "id", "", imp("n = 0", "n = 0")),
        ("b1b", "oveq1", "", imp("n = 0", "( n + 1 ) = ( 0 + 1 )")),
        ("b1c", "breq12d", "b1a b1b", imp("n = 0", f"( n {TFS} ( n + 1 ) <-> "
                                          f"0 {TFS} ( 0 + 1 ) )")),
        ("b2", "mpbiri", "b0 b1c"),
        ("c", "jaoi", "a b2"),
        ("el", "elnn0", "", "|- ( n e. NN0 <-> ( n e. NN \\/ n = 0 ) )"),
        ("c1", "sylbi", "el c"),
        ("g0", "eqid", "", f"|- {GX} = {GX}"),
        ("gx", "oveq1", "", imp("x = n", "( x + 1 ) = ( n + 1 )")),
        ("g2", "ovex", "", "|- ( n + 1 ) e. _V"),
        ("g3", "fvmpt", "gx g0 g2", imp("n e. NN0", f"( {GX} ` n ) = "
                                        "( n + 1 )")),
        ("g4", "breq2d", "g3", imp("n e. NN0", f"( n {TFS} ( {GX} ` n ) <-> "
                                   f"n {TFS} ( n + 1 ) )")),
        ("g5", "mpbird", "c1 g4"),
        ("g6", "rgen", "g5"),
        ("g7", "ovex", "", "|- ( x + 1 ) e. _V"),
        ("fn", "fnmpti", "g7 g0"),
        ("q", "tmfneq", "", imp(f"( {GX} Fn NN0 /\\ A. n e. NN0 n {TFS} "
                                f"( {GX} ` n ) )", f"{TFS} = {GX}")),
        ("q1", "mp2an", "fn g6 q"),
        ("tm", "tmsuc", "", f"|- {DS} e. TM"),
        ("ssv", "ssv", "", "|- TM C_ _V"),
        ("p", "3pm3.2i", "tmfnfn ssv tm"),
        ("f0", "fnfvima", "", f"|- ( ( TMFn Fn _V /\\ TM C_ _V /\\ {DS} e. "
         f"TM ) -> {TFS} e. ( TMFn \" TM ) )"),
        ("f", "ax-mp", "p f0"),
        ("gq2", "eqeltrri", "q1 f"),
        ("h", "eleqtrri", "gq2 df-tmcomp"),
        ("cb", "cbvmptv", "gx", f"|- {GX} = {GN}"),
        ("qed", "eqeltrri", "cb h"),
    ],
    [],
)

def nlt():
    """Step ` n5 ` : ` 0 ` is not in ` ( 1 ..^ ( N + 1 ) ) ` ."""
    return [
        ("n1", "elfzole1", "", imp(f"0 e. {IN1}", "1 <_ 0")),
        ("n2", "ltnle", "", imp("( 0 e. RR /\\ 1 e. RR )",
                                "( 0 < 1 <-> -. 1 <_ 0 )")),
        ("n3", "mp2an", "0re 1re n2"),
        ("n4", "mpbi", "0lt1 n3"),
        ("n5", "mto", "n4 n1"),
    ]


XS = "( 0 ..^ ( N + 1 ) )"
WS = f"( {XS} \\ {{ 0 }} )"
YZ = ys(XS, "1", "0")
CZ = "( N e. NN0 /\\ k e. ZZ )"
IQ = "( ( 1 - 1 ) ..^ ( ( N + 1 ) - 1 ) )"

tmzerolem1 = thm(
    "tmzerolem1",
    "Lemma for ~ tmcomp0 :  erasing the one at the head and moving right "
    "turns the tape with ` N + 1 ` ones into the tape with ` N ` ones.",
    f"( N e. NN0 -> {YZ} = ( 0 ..^ N ) )",
    nlt() + [
        ("a0", "nn0p1nn", "", imp("N e. NN0", "( N + 1 ) e. NN")),
        ("a1", "fzo0sn0fzo1", "", imp("( N + 1 ) e. NN", f"{XS} = "
                                      f"( {{ 0 }} u. {IN1} )")),
        ("a2", "syl", "a0 a1"),
        ("a3", "difeq1d", "a2", imp("N e. NN0", f"{WS} = ( ( {{ 0 }} u. "
                                    f"{IN1} ) \\ {{ 0 }} )")),
        ("a4", "uncom", "", f"|- ( {{ 0 }} u. {IN1} ) = ( {IN1} u. "
         "{ 0 } )"),
        ("a5", "difeq1i", "a4", f"|- ( ( {{ 0 }} u. {IN1} ) \\ {{ 0 }} ) = "
         f"( ( {IN1} u. {{ 0 }} ) \\ {{ 0 }} )"),
        ("a6", "difun2", "", f"|- ( ( {IN1} u. {{ 0 }} ) \\ {{ 0 }} ) = "
         f"( {IN1} \\ {{ 0 }} )"),
        ("a7", "difsn", "", imp(f"-. 0 e. {IN1}", f"( {IN1} \\ {{ 0 }} ) = "
                                f"{IN1}")),
        ("a8", "ax-mp", "n5 a7"),
        ("a9", "3eqtri", "a5 a6 a8"),
        ("a10", "eqtrdi", "a3 a9"),
        ("b0", "eleq2d", "a10", imp("N e. NN0", f"( ( k + 1 ) e. {WS} <-> "
                                    f"( k + 1 ) e. {IN1} )")),
        ("b1", "adantr", "b0", imp(CZ, f"( ( k + 1 ) e. {WS} <-> "
                                       f"( k + 1 ) e. {IN1} )")),
        ("e0", "elfzomelpfzo", "", imp("( ( 1 e. ZZ /\\ ( N + 1 ) e. ZZ ) /\\ "
                                       "( k e. ZZ /\\ 1 e. ZZ ) )",
                                       f"( k e. {IQ} <-> ( k + 1 ) e. "
                                       f"{IN1} )")),
        ("z0", "a1i", "1z", imp(CZ, "1 e. ZZ")),
        ("z1a", "nnz", "", imp("( N + 1 ) e. NN", "( N + 1 ) e. ZZ")),
        ("z1", "syl", "a0 z1a"),
        ("z2", "adantr", "z1", imp(CZ, "( N + 1 ) e. ZZ")),
        ("z3", "jca", "z0 z2"),
        ("z4", "simpr", "", imp(CZ, "k e. ZZ")),
        ("z6", "jca", "z4 z0"),
        ("z7", "jca", "z3 z6"),
        ("e1", "syl", "z7 e0"),
        ("w3", "pncan", "", imp("( N e. CC /\\ 1 e. CC )",
                                "( ( N + 1 ) - 1 ) = N")),
        ("w4", "mpan2", "ax-1cn w3"),
        ("w5", "nn0cn", "", imp("N e. NN0", "N e. CC")),
        ("w6", "syl", "w5 w4"),
        ("w7", "a1i", "1m1e0", imp("N e. NN0", "( 1 - 1 ) = 0")),
        ("w8", "oveq12d", "w7 w6", imp("N e. NN0", f"{IQ} = ( 0 ..^ N )")),
        ("w9", "eleq2d", "w8", imp("N e. NN0", f"( k e. {IQ} <-> "
                                   "k e. ( 0 ..^ N ) )")),
        ("w10", "adantr", "w9", imp(CZ, f"( k e. {IQ} <-> "
                                        "k e. ( 0 ..^ N ) )")),
        ("f1", "bitr4d", "b1 e1"),
        ("f2", "bitrd", "f1 w10"),
        ("f3", "rabbidva", "f2", imp("N e. NN0", f"{YZ} = "
                                     "{ k e. ZZ | k e. ( 0 ..^ N ) }")),
        ("g1", "dfin5", "", "|- ( ZZ i^i ( 0 ..^ N ) ) = "
         "{ k e. ZZ | k e. ( 0 ..^ N ) }"),
        ("g2", "sseqin2", "", "|- ( ( 0 ..^ N ) C_ ZZ <-> ( ZZ i^i "
         "( 0 ..^ N ) ) = ( 0 ..^ N ) )"),
        ("g2a", "fzossz", "", "|- ( 0 ..^ N ) C_ ZZ"),
        ("g3", "mpbi", "g2a g2"),
        ("g4", "eqtr3i", "g1 g3"),
        ("qed", "eqtrdi", "f3 g4"),
    ],
    ["N"],
)

KZ = "<. 0 , 1 >."
VZ = "<. <. 0 , 0 >. , 1 >."
DZ = f"{{ <. {KZ} , {VZ} >. }}"
TDZ = f"( TMStep ` {DZ} )"
TFZ = f"( TMFn ` {DZ} )"

tmzero = thm(
    "tmzero",
    "The machine of ~ tmcomp0 is a Turing machine:  in state 0 reading 1 it "
    "writes 0 and moves right.",
    f"{DZ} e. TM",
    [
        ("nk", "opelxpi", "", imp("( 0 e. NN0 /\\ 1 e. NN0 )",
                                  f"{KZ} e. {NN}")),
        ("k", "mp2an", "0nn0 1nn0 nk"),
        ("n00", "opelxpi", "", imp("( 0 e. NN0 /\\ 0 e. NN0 )",
                                   f"<. 0 , 0 >. e. {NN}")),
        ("p00", "mp2an", "0nn0 0nn0 n00"),
        ("t1", "tpid3", "1ex", f"|- 1 e. {TP}"),
        ("nv", "opelxpi", "", imp(f"( <. 0 , 0 >. e. {NN} /\\ 1 e. {TP} )",
                                  f"{VZ} e. {OUT}")),
        ("v", "mp2an", "p00 t1 nv"),
        ("qed", "tmsn", "k v"),
    ],
)


def zdm():
    """Steps ` ov ` , ` okk ` and ` dm ` : the domain of the machine."""
    return [
        ("ov", "opex", "", f"|- {VZ} e. _V"),
        ("okk", "opex", "", f"|- {KZ} e. _V"),
        ("dm", "dmsnop", "ov", f"|- dom {DZ} = {{ {KZ} }}"),
    ]


TS1 = itape("( N + 1 )")
PZ = "N e. NN0"

tmzerolem2 = thm(
    "tmzerolem2",
    "Lemma for ~ tmcomp0 :  one step of the machine of ~ tmzero on the tape "
    "with ` N + 1 ` ones gives the tape with ` N ` ones.",
    f"( N e. NN0 -> {init('( N + 1 )')} {TDZ} {init('N')} )",
    zdm() + [
        ("dsx", "snex", "", f"|- {DZ} e. _V"),
        ("f0", "tmtapefv", "", imp("0 e. ZZ", f"( {TS1} ` 0 ) = "
                                   f"if ( 0 e. {XS} , 1 , 0 )")),
        ("f1", "ax-mp", "0z f0"),
        ("l0", "lbfzo0", "", f"|- ( 0 e. {XS} <-> ( N + 1 ) e. NN )"),
        ("l1", "biimpri", "l0"),
        ("l2", "nn0p1nn", "", imp(PZ, "( N + 1 ) e. NN")),
        ("l3", "syl", "l2 l1"),
        ("f2", "iftrue", "", imp(f"0 e. {XS}",
                                 f"if ( 0 e. {XS} , 1 , 0 ) = 1")),
        ("f3", "syl", "l3 f2"),
        ("f4", "eqtrid", "f1 f3"),
        ("ky", "opeq2d", "f4", imp(PZ, f"<. 0 , ( {TS1} ` 0 ) >. = {KZ}")),
        ("sk", "snid", "okk", f"|- {KZ} e. {{ {KZ} }}"),
        ("ik0", "eleqtrri", "sk dm"),
        ("ik1", "a1i", "ik0", imp(PZ, f"{KZ} e. dom {DZ}")),
        ("ik", "eqeltrd", "ky ik1"),
        ("fv", "fvsn", "okk ov", f"|- ( {DZ} ` {KZ} ) = {VZ}"),
        ("fva", "a1i", "fv", imp(PZ, f"( {DZ} ` {KZ} ) = {VZ}")),
        ("kv", "fveq2d", "ky", imp(PZ, f"( {DZ} ` <. 0 , ( {TS1} ` 0 ) >. ) "
                                       f"= ( {DZ} ` {KZ} )")),
        ("kv2", "eqtrd", "kv fva"),
        ("tc", "tminitcl", "", f"|- {TS1} e. {TAPES}"),
        ("h1", "3pm3.2i", "dsx 0nn0 tc"),
        ("h1a", "a1i", "h1", imp(PZ, f"( {DZ} e. _V /\\ 0 e. NN0 /\\ {TS1} "
                                     f"e. {TAPES} )")),
        ("h2", "3pm3.2i", "0nn0 0nn0 1z"),
        ("h2a", "a1i", "h2", imp(PZ, "( 0 e. NN0 /\\ 0 e. NN0 /\\ "
                                     "1 e. ZZ )")),
        ("h3", "jca", "ik kv2"),
        ("h", "3jca", "h1a h2a h3"),
        ("sb", "tmstepbr", "", imp(p3(DZ, "0", TS1, "0", "0", "1"),
                                   f"<. 0 , {TS1} >. {TDZ} "
                                   f"{newc(TS1, '0', '0', '1')}")),
        ("s1", "syl", "h sb"),
        ("ts", "tmtapestep0", "", imp("1 e. ZZ", f"{lhs('0', XS, '1')} = "
                                      f"{tpf(YZ)}")),
        ("ts1", "ax-mp", "1z ts"),
        ("y", "tmzerolem1", "", imp(PZ, f"{YZ} = ( 0 ..^ N )")),
        ("y1", "eleq2d", "y", imp(PZ, f"( i e. {YZ} <-> "
                                      "i e. ( 0 ..^ N ) )")),
        ("y2", "ifbid", "y1", imp(PZ, f"if ( i e. {YZ} , 1 , 0 ) = "
                                      "if ( i e. ( 0 ..^ N ) , 1 , 0 )")),
        ("y3", "mpteq2dv", "y2", imp(PZ, f"{tpf(YZ)} = {itape('N')}")),
        ("y4", "eqtrid", "ts1 y3"),
        ("y5", "opeq2d", "y4", imp(PZ, f"{newc(TS1, '0', '0', '1')} = "
                                       f"{init('N')}")),
        ("qed", "breqtrd", "s1 y5"),
    ],
    ["N"],
)

T0X = tpf(X0, "x")
I0X = f"<. 0 , {T0X} >."


def zphi(v):
    """Returns the claim of ~ tmzerolem3 for input ` v ` ."""
    return f"( {init(v)} = {I0X} \\/ {init(v)} ( t* ` {TDZ} ) {I0X} )"


def zsub(p, v):
    """Steps ` p+8 ` : ( m = v -> ( zphi m <-> zphi v ) ) ."""
    return [
        (p + "1", "oveq2", "", imp(f"m = {v}", f"( 0 ..^ m ) = "
                                   f"( 0 ..^ {v} )")),
        (p + "2", "eleq2d", p + "1", imp(f"m = {v}", f"( i e. ( 0 ..^ m ) "
                                         f"<-> i e. ( 0 ..^ {v} ) )")),
        (p + "3", "ifbid", p + "2", imp(f"m = {v}", f"if ( i e. ( 0 ..^ m ) "
                                        f", 1 , 0 ) = if ( i e. ( 0 ..^ {v} "
                                        ") , 1 , 0 )")),
        (p + "4", "mpteq2dv", p + "3", imp(f"m = {v}", f"{itape('m')} = "
                                           f"{itape(v)}")),
        (p + "5", "opeq2d", p + "4", imp(f"m = {v}", f"{init('m')} = "
                                         f"{init(v)}")),
        (p + "6", "eqeq1d", p + "5", imp(f"m = {v}", f"( {init('m')} = {I0X} "
                                         f"<-> {init(v)} = {I0X} )")),
        (p + "7", "breq1d", p + "5", imp(f"m = {v}", f"( {init('m')} ( t* ` "
                                         f"{TDZ} ) {I0X} <-> {init(v)} ( t* "
                                         f"` {TDZ} ) {I0X} )")),
        (p + "8", "orbi12d", f"{p}6 {p}7"),
    ]


A1 = init("( y + 1 )")
A0 = init("y")
RZ = f"( {TDZ} e. _V /\\ Rel {TDZ} )"

tmzerolem3 = thm(
    "tmzerolem3",
    "Lemma for ~ tmcomp0 :  the machine of ~ tmzero started on ` N ` ones "
    "reaches the blank tape.",
    f"( N e. NN0 -> {zphi('N')} )",
    rrsteps(TDZ) + zsub("p", "0") + zsub("q", "y") + zsub("r", "( y + 1 )")
    + zsub("s", "N") + [
        ("b1", "eleq1", "", "|- ( i = x -> ( i e. ( 0 ..^ 0 ) <-> "
         "x e. ( 0 ..^ 0 ) ) )"),
        ("b2", "ifbid", "b1", "|- ( i = x -> if ( i e. ( 0 ..^ 0 ) , 1 , 0 ) "
         "= if ( x e. ( 0 ..^ 0 ) , 1 , 0 ) )"),
        ("b3", "cbvmptv", "b2", f"|- {itape('0')} = {T0X}"),
        ("b4", "opeq2i", "b3", f"|- {init('0')} = {I0X}"),
        ("base", "orci", "b4", f"|- {zphi('0')}"),
        ("st", "tmzerolem2", "", imp("y e. NN0", f"{A1} {TDZ} {A0}")),
        ("c1a", "adantr", "st", imp(f"( y e. NN0 /\\ {A0} = {I0X} )",
                                    f"{A1} {TDZ} {A0}")),
        ("c1b", "simpr", "", imp(f"( y e. NN0 /\\ {A0} = {I0X} )",
                                 f"{A0} = {I0X}")),
        ("c1c", "breqtrd", "c1a c1b"),
        ("c1d", "rtrclbr1", "", imp(f"( {RZ} /\\ {A1} {TDZ} {I0X} )",
                                    f"{A1} ( t* ` {TDZ} ) {I0X}")),
        ("c1e", "mpan", "rr c1d"),
        ("c1", "syl", "c1c c1e"),
        ("c2", "rtrclstepl", "", imp(f"( {RZ} /\\ {A1} {TDZ} {A0} /\\ {A0} "
                                     f"( t* ` {TDZ} ) {I0X} )",
                                     f"{A1} ( t* ` {TDZ} ) {I0X}")),
        ("c2a", "a1i", "rr", imp(f"( y e. NN0 /\\ {A0} ( t* ` {TDZ} ) "
                                 f"{I0X} )", RZ)),
        ("c2b", "adantr", "st", imp(f"( y e. NN0 /\\ {A0} ( t* ` {TDZ} ) "
                                    f"{I0X} )", f"{A1} {TDZ} {A0}")),
        ("c2c", "simpr", "", imp(f"( y e. NN0 /\\ {A0} ( t* ` {TDZ} ) "
                                 f"{I0X} )", f"{A0} ( t* ` {TDZ} ) {I0X}")),
        ("c2d", "syl3anc", "c2a c2b c2c c2"),
        ("j", "jaodan", "c1 c2d"),
        ("j2", "olcd", "j", imp(f"( y e. NN0 /\\ {zphi('y')} )",
                                zphi("( y + 1 )"))),
        ("step", "ex", "j2"),
        ("qed", "nn0ind", "p8 q8 r8 s8 base step"),
    ],
    ["N"],
)

FZ = "( NN0 X. { 0 } )"
PN = "n e. NN0"

tmcomp0 = thm(
    "tmcomp0",
    "The zero function on the nonnegative integers is Turing computable, by "
    "the machine of ~ tmzero that erases the input.",
    f"{FZ} e. TMComp",
    zdm() + [
        ("dsx", "snex", "", f"|- {DZ} e. _V"),
        ("ind", "tmzerolem3", "", imp(PN, zphi("n"))),
        ("z1", "fzo0", "", f"|- {X0} = (/)"),
        ("n0a", "eleq2i", "z1", f"|- ( 0 e. {X0} <-> 0 e. (/) )"),
        ("n0b", "noel", "", "|- -. 0 e. (/)"),
        ("n0", "mtbir", "n0b n0a"),
        ("f0", "tmtapefv", "", imp("0 e. ZZ", f"( {T0X} ` 0 ) = "
                                   f"if ( 0 e. {X0} , 1 , 0 )")),
        ("f1", "ax-mp", "0z f0"),
        ("f2", "iffalse", "", imp(f"-. 0 e. {X0}",
                                  f"if ( 0 e. {X0} , 1 , 0 ) = 0")),
        ("f3", "ax-mp", "n0 f2"),
        ("f4", "eqtri", "f1 f3"),
        ("ky", "opeq2i", "f4", f"|- <. 0 , ( {T0X} ` 0 ) >. = <. 0 , 0 >."),
        ("o", "opth", "c0ex c0ex", f"|- ( <. 0 , 0 >. = {KZ} <-> ( 0 = 0 /\\ "
         "0 = 1 ) )"),
        ("o1", "simprbi", "o"),
        ("n01", "neii", "0ne1"),
        ("o2", "mto", "n01 o1"),
        ("o3", "elsn2", "okk", f"|- ( <. 0 , 0 >. e. {{ {KZ} }} <-> "
         f"<. 0 , 0 >. = {KZ} )"),
        ("o4", "mtbir", "o2 o3"),
        ("o5", "eleq2i", "dm", f"|- ( <. 0 , 0 >. e. dom {DZ} <-> "
         f"<. 0 , 0 >. e. {{ {KZ} }} )"),
        ("o6", "mtbir", "o4 o5"),
        ("o7", "eleq1i", "ky", f"|- ( <. 0 , ( {T0X} ` 0 ) >. e. dom {DZ} "
         f"<-> <. 0 , 0 >. e. dom {DZ} )"),
        ("o8", "mtbir", "o6 o7"),
        ("tc", "tminitcl", "", f"|- {T0X} e. {TAPES}"),
        ("nd0", "tmstepdmel", "", imp(f"( {DZ} e. _V /\\ 0 e. NN0 /\\ {T0X} "
                                      f"e. {TAPES} )", f"( {I0X} e. dom "
                                      f"{TDZ} <-> <. 0 , ( {T0X} ` 0 ) >. e. "
                                      f"dom {DZ} )")),
        ("nd1", "mp3an", "dsx 0nn0 tc nd0"),
        ("nd", "mtbir", "o8 nd1"),
        ("cc0", "opelxpi", "", imp(f"( 0 e. NN0 /\\ {T0X} e. {TAPES} )",
                                   f"{I0X} e. {CONF}")),
        ("cc", "mp2an", "0nn0 tc cc0"),
        ("tx", "mptex", "zex", f"|- {T0X} e. _V"),
        ("w1", "op2nd", "c0ex tx", f"|- ( 2nd ` {I0X} ) = {T0X}"),
        ("w2", "cnveqi", "w1"),
        ("w3", "imaeq1i", "w2", f"|- ( `' ( 2nd ` {I0X} ) \" {{ 1 }} ) = "
         f"( `' {T0X} \" {{ 1 }} )"),
        ("w4", "fveq2i", "w3", f"|- {ones(I0X)} = ( # ` ( `' {T0X} \" "
         "{ 1 } ) )"),
        ("w5", "tminitones", "", imp("0 e. NN0", f"( # ` ( `' {T0X} \" "
                                     "{ 1 } ) ) = 0")),
        ("w6", "ax-mp", "0nn0 w5"),
        ("w7", "eqtri", "w4 w6"),
        ("w8", "eqeltri", "w7 0nn0"),
        ("a1", "a1i", "dsx", imp(PN, f"{DZ} e. _V")),
        ("a2", "id", "", imp(PN, PN)),
        ("a3", "a1i", "cc", imp(PN, f"{I0X} e. {CONF}")),
        ("a", "3jca", "a1 a2 a3"),
        ("nda", "a1i", "nd", imp(PN, f"-. {I0X} e. dom {TDZ}")),
        ("hb", "jca", "ind nda"),
        ("w8a", "a1i", "w8", imp(PN, f"{ones(I0X)} e. NN0")),
        ("all", "3jca", "a hb w8a"),
        ("fb", "tmfnbrhalt", "", imp(pp(DZ, "n", I0X), f"n {TFZ} "
                                     f"{ones(I0X)}")),
        ("fb1", "syl", "all fb"),
        ("w7a", "a1i", "w7", imp(PN, f"{ones(I0X)} = 0")),
        ("fb2", "breqtrd", "fb1 w7a"),
        ("fc", "fvconst2", "c0ex", imp(PN, f"( {FZ} ` n ) = 0")),
        ("fd", "breq2d", "fc", imp(PN, f"( n {TFZ} ( {FZ} ` n ) <-> "
                                       f"n {TFZ} 0 )")),
        ("fe", "mpbird", "fb2 fd"),
        ("ff", "rgen", "fe"),
        ("fn0", "fconst", "c0ex", f"|- {FZ} : NN0 --> {{ 0 }}"),
        ("fn1", "ffn", "", imp(f"{FZ} : NN0 --> {{ 0 }}", f"{FZ} Fn NN0")),
        ("fn", "ax-mp", "fn0 fn1"),
        ("q", "tmfneq", "", imp(f"( {FZ} Fn NN0 /\\ A. n e. NN0 n {TFZ} "
                                f"( {FZ} ` n ) )", f"{TFZ} = {FZ}")),
        ("q1", "mp2an", "fn ff q"),
        ("tm", "tmzero", "", f"|- {DZ} e. TM"),
        ("ssv", "ssv", "", "|- TM C_ _V"),
        ("p", "3pm3.2i", "tmfnfn ssv tm"),
        ("g0", "fnfvima", "", f"|- ( ( TMFn Fn _V /\\ TM C_ _V /\\ {DZ} e. "
         f"TM ) -> {TFZ} e. ( TMFn \" TM ) )"),
        ("g", "ax-mp", "p g0"),
        ("h", "eqeltrri", "q1 g"),
        ("qed", "eleqtrri", "h df-tmcomp"),
    ],
    [],
)
ALL = [
    elrtrclun, rtrclfunhalt2, tmfnfun, tmfnpm, tmcompss, tmstepbr,
    tmfnbrhalt, tmfnhalt, tmfneq, tmtp, tmpr, tmsn, tmtapecl, tmtapefv,
    tmtapeones, tmtapestep1, tmtapestep0, tmsuclem1, tmsuclem2, tmsuclem3,
    tmsuc, tmsucdm, tmsuc0, tmsucnn, tmcompsuc, tmzerolem1, tmzero,
    tmzerolem2, tmzerolem3, tmcomp0,
]
