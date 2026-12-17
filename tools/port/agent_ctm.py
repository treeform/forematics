"""Turing machines:  the class ` TM ` , the step function ` TMStep ` , the
computed function ` TMFn ` and the computable functions ` TMComp ` ."""
AUTHOR = "opus"
MOD = None

TP = "{ -u 1 , 0 , 1 }"
NN = "( NN0 X. NN0 )"
OUT = f"( {NN} X. {TP} )"
PM = f"( {OUT} ^pm {NN} )"
TAPES = "( NN0 ^m ZZ )"
CONF = f"( NN0 X. {TAPES} )"
BV = "a c d e i m n"


def key(c):
    """Returns the state and scanned symbol of configuration ` c ` ."""
    return f"<. ( 1st ` {c} ) , ( ( 2nd ` {c} ) ` 0 ) >."


def doms(d):
    """Returns the domain of the step function of machine ` d ` ."""
    return "{ e e. " + CONF + " | " + key("e") + " e. dom " + d + " }"


def X(d, c):
    """Returns the transition applied to configuration ` c ` ."""
    return f"( {d} ` {key(c)} )"


def tape(a, c):
    """Returns the tape after transition ` a ` on configuration ` c ` ."""
    return (
        f"( i e. ZZ |-> if ( ( i + ( 2nd ` {a} ) ) = 0 , "
        f"( 2nd ` ( 1st ` {a} ) ) , ( ( 2nd ` {c} ) ` "
        f"( i + ( 2nd ` {a} ) ) ) ) )"
    )


def Y(a, c):
    """Returns the configuration after transition ` a ` on ` c ` ."""
    return f"<. ( 1st ` ( 1st ` {a} ) ) , {tape(a, c)} >."


def body(d, c):
    """Returns the body of the step function mapping."""
    return f"[_ {X(d, c)} / a ]_ {Y('a', c)}"


def step(d):
    """Returns the step function of ` d ` as a mapping."""
    return f"( c e. {doms(d)} |-> {body(d, 'c')} )"


def itape(n):
    """Returns the initial tape with ` n ` ones."""
    return f"( i e. ZZ |-> if ( i e. ( 0 ..^ {n} ) , 1 , 0 ) )"


def init(n):
    """Returns the initial configuration for input ` n ` ."""
    return f"<. 0 , {itape(n)} >."


def sng(x):
    """Returns a singleton."""
    return "{ " + x + " }"


def reach(d, n):
    """Returns the configurations reachable from the initial one."""
    s = sng(init(n))
    return f"( {s} u. ( ( t* ` ( TMStep ` {d} ) ) \" {s} ) )"


def ones(c):
    """Returns the number of ones on the tape of ` c ` ."""
    return f"( # ` ( `' ( 2nd ` {c} ) \" {{ 1 }} ) )"


def halt(d, m, c):
    """Returns the halting condition with output ` m ` ."""
    return f"( -. {c} e. dom ( TMStep ` {d} ) /\\ {m} = {ones(c)} )"


def ex(d, n, m):
    """Returns the existence of a halting reachable configuration."""
    return f"E. c e. {reach(d, n)} {halt(d, m, 'c')}"


def phi(d, n, m):
    """Returns the defining condition of ` TMFn ` ."""
    return f"( ( {n} e. NN0 /\\ {m} e. NN0 ) /\\ {ex(d, n, m)} )"


def fn(d):
    """Returns the function computed by ` d ` as a class abstraction."""
    return "{ <. n , m >. | " + phi(d, "n", "m") + " }"


def dvs(*vs):
    """Returns distinct variable lines of the bound variables."""
    return [f"$d {BV} $."] + [f"$d {BV} {v} $." for v in vs]


def thm(label, text, concl, steps, dv=None):
    """Packs one theorem, with bound variable lines when ` dv ` is given.

    A hypothesis name that is not an earlier step is taken to be a closed
    set.mm theorem and gets a step of its own.
    """
    names = set()
    full = []
    for st in steps:
        for r in st[2].split():
            if r not in names:
                full.append((r, r, ""))
                names.add(r)
        full.append(st)
        names.add(st[0])
    steps = full
    return dict(
        label=label, lean=None, module=MOD, text=text, hyps=[],
        concl=f"|- {concl}", steps=steps,
        dvlines=[] if dv is None else dvs(*dv),
    )


def imp(a, b):
    """Returns an implication."""
    return f"|- ( {a} -> {b} )"


eltm = thm(
    "eltm",
    "Membership in the class of Turing machines of ~ df-tm .",
    f"( D e. TM <-> ( D e. {PM} /\\ D e. Fin ) )",
    [
        ("df", "df-tm", "", f"|- TM = ( {PM} i^i Fin )"),
        ("a", "eleq2i", "df", f"|- ( D e. TM <-> D e. ( {PM} i^i Fin ) )"),
        ("b", "elin", "", f"|- ( D e. ( {PM} i^i Fin ) <-> "
         f"( D e. {PM} /\\ D e. Fin ) )"),
        ("qed", "bitri", "a b"),
    ],
)

tmfun = thm(
    "tmfun",
    "A Turing machine is a function.",
    "( D e. TM -> Fun D )",
    [
        ("a", "eltm", "", f"|- ( D e. TM <-> ( D e. {PM} /\\ D e. Fin ) )"),
        ("b", "simplbi", "a"),
        ("c", "pmfun", "", f"|- ( D e. {PM} -> Fun D )"),
        ("qed", "syl", "b c"),
    ],
)


def pmsteps():
    """Returns steps proving the partial function form of a machine."""
    return [
        ("a", "eltm", "", f"|- ( D e. TM <-> ( D e. {PM} /\\ D e. Fin ) )"),
        ("b", "simplbi", "a"),
        ("c", "elpmi", "", f"|- ( D e. {PM} -> ( D : dom D --> {OUT} /\\ "
         f"dom D C_ {NN} ) )"),
        ("d", "syl", "b c"),
    ]


tmdmss = thm(
    "tmdmss",
    "The transitions of a Turing machine are defined on pairs of a state "
    "and a symbol.",
    f"( D e. TM -> dom D C_ {NN} )",
    pmsteps() + [("qed", "simprd", "d")],
)

tmf = thm(
    "tmf",
    "A Turing machine maps a state and a symbol to a new state, a symbol and "
    "a head move.",
    f"( D e. TM -> D : dom D --> {OUT} )",
    pmsteps() + [("qed", "simpld", "d")],
)

tm0 = thm(
    "tm0",
    "The empty set is a Turing machine, the machine without transitions.",
    "(/) e. TM",
    [
        ("n", "xpex", "nn0ex nn0ex"),
        ("t", "tpex", "", f"|- {TP} e. _V"),
        ("o", "xpex", "n t"),
        ("s", "pm3.2i", "o n"),
        ("f", "f0", "", f"|- (/) : (/) --> {OUT}"),
        ("z", "0ss", "", f"|- (/) C_ {NN}"),
        ("u", "pm3.2i", "f z"),
        ("v", "pm3.2i", "s u"),
        ("w", "elpm2r", "", f"|- ( ( ( {OUT} e. _V /\\ {NN} e. _V ) /\\ "
         f"( (/) : (/) --> {OUT} /\\ (/) C_ {NN} ) ) -> (/) e. {PM} )"),
        ("p", "ax-mp", "v w"),
        ("e", "eltm", "", f"|- ( (/) e. TM <-> ( (/) e. {PM} /\\ "
         "(/) e. Fin ) )"),
        ("qed", "mpbir2an", "p 0fi e"),
    ],
)

tmstepval = thm(
    "tmstepval",
    "Value of the step function ` TMStep ` of ~ df-tmstep at a machine.",
    imp("D e. V", f"( TMStep ` D ) = {step('D')}")[3:],
    [
        ("d1", "dmeq", "", "|- ( d = D -> dom d = dom D )"),
        ("d2", "eleq2d", "d1", f"|- ( d = D -> ( {key('e')} e. dom d <-> "
         f"{key('e')} e. dom D ) )"),
        ("d3", "rabbidv", "d2", f"|- ( d = D -> {doms('d')} = {doms('D')} )"),
        ("b1", "fveq1", "", f"|- ( d = D -> {X('d', 'c')} = {X('D', 'c')} )"),
        ("b2", "csbeq1d", "b1", f"|- ( d = D -> {body('d', 'c')} = "
         f"{body('D', 'c')} )"),
        ("m", "mpteq12dv", "d3 b2", f"|- ( d = D -> {step('d')} = "
         f"{step('D')} )"),
        ("df", "df-tmstep", "", f"|- TMStep = ( d e. _V |-> {step('d')} )"),
        ("ov", "ovex", "", f"|- {TAPES} e. _V"),
        ("c1", "xpex", "nn0ex ov"),
        ("c2", "rabex", "c1", f"|- {doms('D')} e. _V"),
        ("c3", "mptex", "c2", f"|- {step('D')} e. _V"),
        ("v", "fvmpt", "m df c3"),
        ("e", "elex", "", "|- ( D e. V -> D e. _V )"),
        ("qed", "syl", "e v"),
    ],
    ["D"],
)


def stepval(d, v):
    """Returns a step using ~ tmstepval ."""
    return imp(f"{d} e. {v}", f"( TMStep ` {d} ) = {step(d)}")


tmstepfun = thm(
    "tmstepfun",
    "The step function of a Turing machine is a function.  This also holds "
    "when ` D ` is not a set, since then the value is empty.",
    "Fun ( TMStep ` D )",
    [
        ("v", "tmstepval", "", stepval("D", "_V")),
        ("f", "funeq", "", f"|- ( ( TMStep ` D ) = {step('D')} -> "
         f"( Fun ( TMStep ` D ) <-> Fun {step('D')} ) )"),
        ("g", "syl", "v f"),
        ("h", "funmpt", "", f"|- Fun {step('D')}"),
        ("a", "mpbiri", "h g"),
        ("n", "fvprc", "", "|- ( -. D e. _V -> ( TMStep ` D ) = (/) )"),
        ("p", "funeq", "", "|- ( ( TMStep ` D ) = (/) -> "
         "( Fun ( TMStep ` D ) <-> Fun (/) ) )"),
        ("q", "syl", "n p"),
        ("b", "mpbiri", "fun0 q"),
        ("qed", "pm2.61i", "a b"),
    ],
    ["D"],
)

tmstepdm = thm(
    "tmstepdm",
    "The domain of the step function of a machine:  the configurations "
    "whose state and scanned symbol have a transition.",
    imp("D e. V", f"dom ( TMStep ` D ) = {doms('D')}")[3:],
    [
        ("v", "tmstepval", "", stepval("D", "V")),
        ("a", "dmeqd", "v"),
        ("o", "opex", "", f"|- {Y('a', 'c')} e. _V"),
        ("b", "csbex", "o", f"|- {body('D', 'c')} e. _V"),
        ("r", "rgenw", "b", f"|- A. c e. {doms('D')} {body('D', 'c')} "
         "e. _V"),
        ("m", "dmmptg", "", f"|- ( A. c e. {doms('D')} {body('D', 'c')} "
         f"e. _V -> dom {step('D')} = {doms('D')} )"),
        ("d", "ax-mp", "r m"),
        ("qed", "eqtrdi", "a d"),
    ],
    ["D"],
)

QT = "<. Q , T >."
A3 = f"( D e. V /\\ Q e. NN0 /\\ T e. {TAPES} )"


def domsub(c):
    """Returns steps of ` ( e = c -> ( key e e. dom D <-> key c ... ) ) ` ."""
    return [
        ("u1", "fveq2", "", f"|- ( e = {c} -> ( 1st ` e ) = ( 1st ` {c} ) )"),
        ("u2", "fveq2", "", f"|- ( e = {c} -> ( 2nd ` e ) = ( 2nd ` {c} ) )"),
        ("u3", "fveq1d", "u2", f"|- ( e = {c} -> ( ( 2nd ` e ) ` 0 ) = "
         f"( ( 2nd ` {c} ) ` 0 ) )"),
        ("u4", "opeq12d", "u1 u3"),
        ("u5", "eleq1d", "u4", f"|- ( e = {c} -> ( {key('e')} e. dom D <-> "
         f"{key(c)} e. dom D ) )"),
    ]


tmstepdmel = thm(
    "tmstepdmel",
    "A configuration is in the domain of the step function if and only if "
    "its state and scanned symbol have a transition.",
    f"( {A3} -> ( {QT} e. dom ( TMStep ` D ) <-> "
    "<. Q , ( T ` 0 ) >. e. dom D ) )",
    [
        ("s1", "simp1", "", imp(A3, "D e. V")),
        ("s2", "simp2", "", imp(A3, "Q e. NN0")),
        ("s3", "simp3", "", imp(A3, f"T e. {TAPES}")),
        ("dm", "tmstepdm", "", imp("D e. V",
                                   f"dom ( TMStep ` D ) = {doms('D')}")),
        ("d", "syl", "s1 dm"),
        ("e1", "eleq2d", "d", imp(A3, f"( {QT} e. dom ( TMStep ` D ) <-> "
                                      f"{QT} e. {doms('D')} )")),
        ("o1", "opelxpi", "", imp(f"( Q e. NN0 /\\ T e. {TAPES} )",
                                  f"{QT} e. {CONF}")),
        ("o", "syl2anc", "s2 s3 o1"),
    ] + domsub(QT) + [
        ("r", "elrab3", "u5", imp(f"{QT} e. {CONF}", f"( {QT} e. "
                                  f"{doms('D')} <-> {key(QT)} e. dom D )")),
        ("r2", "syl", "o r"),
        ("p0", "op1stg", "", imp(f"( Q e. NN0 /\\ T e. {TAPES} )",
                                 f"( 1st ` {QT} ) = Q")),
        ("p1", "syl2anc", "s2 s3 p0"),
        ("q0", "op2ndg", "", imp(f"( Q e. NN0 /\\ T e. {TAPES} )",
                                 f"( 2nd ` {QT} ) = T")),
        ("p2", "syl2anc", "s2 s3 q0"),
        ("p3", "fveq1d", "p2", imp(A3, f"( ( 2nd ` {QT} ) ` 0 ) = "
                                       "( T ` 0 )")),
        ("p4", "opeq12d", "p1 p3"),
        ("p5", "eleq1d", "p4", imp(A3, f"( {key(QT)} e. dom D <-> "
                                       "<. Q , ( T ` 0 ) >. e. dom D )")),
        ("qed", "3bitrd", "e1 r2 p5"),
    ],
    ["D", "Q", "T", "V"],
)

XC = X("D", "C")
RHS = Y(XC, "C")
P2 = "( D e. V /\\ C e. dom ( TMStep ` D ) )"

tmstepfv2 = thm(
    "tmstepfv2",
    "Value of the step function of a machine at a configuration in its "
    "domain, written with the transition "
    "` ( D ` <. ( 1st ` C ) , ( ( 2nd ` C ) ` 0 ) >. ) ` .",
    f"( {P2} -> ( ( TMStep ` D ) ` C ) = {RHS} )",
    [
        ("k1", "fveq2", "", "|- ( c = C -> ( 1st ` c ) = ( 1st ` C ) )"),
        ("k2", "fveq2", "", "|- ( c = C -> ( 2nd ` c ) = ( 2nd ` C ) )"),
        ("k3", "fveq1d", "k2", "|- ( c = C -> ( ( 2nd ` c ) ` 0 ) = "
         "( ( 2nd ` C ) ` 0 ) )"),
        ("k4", "opeq12d", "k1 k3"),
        ("k5", "fveq2d", "k4", f"|- ( c = C -> {X('D', 'c')} = {XC} )"),
        ("k6", "csbeq1d", "k5", f"|- ( c = C -> {body('D', 'c')} = "
         f"[_ {XC} / a ]_ {Y('a', 'c')} )"),
        ("k7", "fveq1d", "k2", "|- ( c = C -> ( ( 2nd ` c ) ` "
         "( i + ( 2nd ` a ) ) ) = ( ( 2nd ` C ) ` ( i + ( 2nd ` a ) ) ) )"),
        ("k8", "ifeq2d", "k7", "|- ( c = C -> if ( ( i + ( 2nd ` a ) ) = 0 "
         ", ( 2nd ` ( 1st ` a ) ) , ( ( 2nd ` c ) ` ( i + ( 2nd ` a ) ) ) ) "
         "= if ( ( i + ( 2nd ` a ) ) = 0 , ( 2nd ` ( 1st ` a ) ) , "
         "( ( 2nd ` C ) ` ( i + ( 2nd ` a ) ) ) ) )"),
        ("k9", "mpteq2dv", "k8", f"|- ( c = C -> {tape('a', 'c')} = "
         f"{tape('a', 'C')} )"),
        ("k10", "opeq2d", "k9", f"|- ( c = C -> {Y('a', 'c')} = "
         f"{Y('a', 'C')} )"),
        ("k11", "csbeq2dv", "k10", f"|- ( c = C -> [_ {XC} / a ]_ "
         f"{Y('a', 'c')} = [_ {XC} / a ]_ {Y('a', 'C')} )"),
        ("k12", "eqtrd", "k6 k11"),
        ("j1", "fveq2", "", f"|- ( a = {XC} -> ( 1st ` a ) = "
         f"( 1st ` {XC} ) )"),
        ("j2", "fveq2d", "j1", f"|- ( a = {XC} -> ( 1st ` ( 1st ` a ) ) = "
         f"( 1st ` ( 1st ` {XC} ) ) )"),
        ("j3", "fveq2", "", f"|- ( a = {XC} -> ( 2nd ` a ) = "
         f"( 2nd ` {XC} ) )"),
        ("j4", "oveq2d", "j3", f"|- ( a = {XC} -> ( i + ( 2nd ` a ) ) = "
         f"( i + ( 2nd ` {XC} ) ) )"),
        ("j5", "eqeq1d", "j4", f"|- ( a = {XC} -> ( ( i + ( 2nd ` a ) ) = 0 "
         f"<-> ( i + ( 2nd ` {XC} ) ) = 0 ) )"),
        ("j6", "fveq2d", "j1", f"|- ( a = {XC} -> ( 2nd ` ( 1st ` a ) ) = "
         f"( 2nd ` ( 1st ` {XC} ) ) )"),
        ("j7", "fveq2d", "j4", f"|- ( a = {XC} -> ( ( 2nd ` C ) ` "
         f"( i + ( 2nd ` a ) ) ) = ( ( 2nd ` C ) ` "
         f"( i + ( 2nd ` {XC} ) ) ) )"),
        ("j8", "ifbieq12d", "j5 j6 j7"),
        ("j9", "mpteq2dv", "j8", f"|- ( a = {XC} -> {tape('a', 'C')} = "
         f"{tape(XC, 'C')} )"),
        ("j10", "opeq12d", "j2 j9"),
        ("fx", "fvex", "", f"|- {XC} e. _V"),
        ("cs", "csbie", "fx j10"),
        ("k13", "eqtrdi", "k12 cs"),
        ("eq", "eqid", "", f"|- {step('D')} = {step('D')}"),
        ("ox", "opex", "", f"|- {RHS} e. _V"),
        ("fv", "fvmpt", "k13 eq ox"),
        ("a1", "simpl", "", imp(P2, "D e. V")),
        ("a2", "simpr", "", imp(P2, "C e. dom ( TMStep ` D )")),
        ("dm", "tmstepdm", "", imp("D e. V",
                                   f"dom ( TMStep ` D ) = {doms('D')}")),
        ("a3", "syl", "a1 dm"),
        ("a4", "eleqtrd", "a2 a3"),
        ("a5", "syl", "a4 fv"),
        ("sv", "tmstepval", "", stepval("D", "V")),
        ("a6", "syl", "a1 sv"),
        ("a7", "fveq1d", "a6", imp(P2, f"( ( TMStep ` D ) ` C ) = "
                                       f"( {step('D')} ` C )")),
        ("qed", "eqtrd", "a7 a5"),
    ],
    ["C", "D", "V"],
)

RSM = "( R e. NN0 /\\ S e. NN0 /\\ M e. ZZ )"
TR = "<. <. R , S >. , M >."
K0 = "<. Q , ( T ` 0 ) >."
HYP3 = f"( {K0} e. dom D /\\ ( D ` {K0} ) = {TR} )"
P3 = f"( {A3} /\\ {RSM} /\\ {HYP3} )"
NEW = f"<. R , ( i e. ZZ |-> if ( ( i + M ) = 0 , S , ( T ` ( i + M ) ) ) ) >."
XQ = X("D", QT)


def pick(name, outer, inner, label, part, what):
    """Returns two steps extracting a conjunct of a conjunct."""
    return [
        (name + "o", outer, "", imp(P3, label)),
        (name + "i", inner, "", imp(label, what)),
        (name, "syl", f"{name}o {name}i"),
    ]


tmstepfv = thm(
    "tmstepfv",
    "Value of the step function of a machine at a configuration ` <. Q , T "
    ">. ` whose state and scanned symbol have the transition "
    "` <. <. R , S >. , M >. ` :  the new state is ` R ` , the symbol ` S ` "
    "is written at cell zero and the tape is shifted by ` M ` .",
    f"( {P3} -> ( ( TMStep ` D ) ` {QT} ) = {NEW} )",
    pick("d", "simp1", "simp1", A3, 0, "D e. V")
    + pick("q", "simp1", "simp2", A3, 0, "Q e. NN0")
    + pick("t", "simp1", "simp3", A3, 0, f"T e. {TAPES}")
    + pick("r", "simp2", "simp1", RSM, 0, "R e. NN0")
    + pick("s", "simp2", "simp2", RSM, 0, "S e. NN0")
    + pick("m", "simp2", "simp3", RSM, 0, "M e. ZZ")
    + pick("h", "simp3", "simpl", HYP3, 0, f"{K0} e. dom D")
    + pick("g", "simp3", "simpr", HYP3, 0, f"( D ` {K0} ) = {TR}")
    + [
        ("e0", "tmstepdmel", "", imp(A3, f"( {QT} e. dom ( TMStep ` D ) "
                                         f"<-> {K0} e. dom D )")),
        ("e1", "simp1", "", imp(P3, A3)),
        ("e2", "syl", "e1 e0"),
        ("e3", "mpbird", "h e2"),
        ("f0", "tmstepfv2", "", imp(f"( D e. V /\\ {QT} e. dom ( TMStep ` "
                                    "D ) )", f"( ( TMStep ` D ) ` {QT} ) = "
                                    f"{Y(XQ, QT)}")),
        ("f1", "syl2anc", "d e3 f0"),
        ("p0", "op1stg", "", imp(f"( Q e. NN0 /\\ T e. {TAPES} )",
                                 f"( 1st ` {QT} ) = Q")),
        ("p1", "syl2anc", "q t p0"),
        ("o0", "op2ndg", "", imp(f"( Q e. NN0 /\\ T e. {TAPES} )",
                                 f"( 2nd ` {QT} ) = T")),
        ("p2", "syl2anc", "q t o0"),
        ("p3", "fveq1d", "p2", imp(P3, f"( ( 2nd ` {QT} ) ` 0 ) = "
                                       "( T ` 0 )")),
        ("p4", "opeq12d", "p1 p3"),
        ("p5", "fveq2d", "p4", imp(P3, f"{XQ} = ( D ` {K0} )")),
        ("p6", "eqtrd", "p5 g"),
        ("rs", "opex", "", "|- <. R , S >. e. _V"),
        ("rs1", "a1i", "rs", imp(P3, "<. R , S >. e. _V")),
        ("w1", "fveq2d", "p6", imp(P3, f"( 1st ` {XQ} ) = ( 1st ` {TR} )")),
        ("w2a", "op1stg", "", imp("( <. R , S >. e. _V /\\ M e. ZZ )",
                                  f"( 1st ` {TR} ) = <. R , S >.")),
        ("w2", "syl2anc", "rs1 m w2a"),
        ("w3", "eqtrd", "w1 w2"),
        ("w4", "fveq2d", "w3", imp(P3, f"( 1st ` ( 1st ` {XQ} ) ) = "
                                       "( 1st ` <. R , S >. )")),
        ("w5a", "op1stg", "", imp("( R e. NN0 /\\ S e. NN0 )",
                                  "( 1st ` <. R , S >. ) = R")),
        ("w5", "syl2anc", "r s w5a"),
        ("w6", "eqtrd", "w4 w5"),
        ("w7", "fveq2d", "w3", imp(P3, f"( 2nd ` ( 1st ` {XQ} ) ) = "
                                       "( 2nd ` <. R , S >. )")),
        ("w8a", "op2ndg", "", imp("( R e. NN0 /\\ S e. NN0 )",
                                  "( 2nd ` <. R , S >. ) = S")),
        ("w8", "syl2anc", "r s w8a"),
        ("w9", "eqtrd", "w7 w8"),
        ("w10", "fveq2d", "p6", imp(P3, f"( 2nd ` {XQ} ) = "
                                        f"( 2nd ` {TR} )")),
        ("w11a", "op2ndg", "", imp("( <. R , S >. e. _V /\\ M e. ZZ )",
                                   f"( 2nd ` {TR} ) = M")),
        ("w11", "syl2anc", "rs1 m w11a"),
        ("w12", "eqtrd", "w10 w11"),
        ("w13", "oveq2d", "w12", imp(P3, f"( i + ( 2nd ` {XQ} ) ) = "
                                         "( i + M )")),
        ("w14", "eqeq1d", "w13", imp(P3, f"( ( i + ( 2nd ` {XQ} ) ) = 0 "
                                         "<-> ( i + M ) = 0 )")),
        ("w15", "fveq12d", "p2 w13"),
        ("w16", "ifbieq12d", "w14 w9 w15"),
        ("w17", "mpteq2dv", "w16", imp(P3, f"{tape(XQ, QT)} = ( i e. ZZ |-> "
                                           "if ( ( i + M ) = 0 , S , "
                                           "( T ` ( i + M ) ) ) )")),
        ("w18", "opeq12d", "w6 w17"),
        ("qed", "eqtrd", "f1 w18"),
    ],
    ["D", "Q", "T", "R", "S", "M", "V"],
)

P4 = "( D e. TM /\\ C e. dom ( TMStep ` D ) )"
KC = key("C")

tmstepcl = thm(
    "tmstepcl",
    "The step function of a Turing machine maps configurations to "
    "configurations.",
    f"( {P4} -> ( ( TMStep ` D ) ` C ) e. {CONF} )",
    [
        ("a1", "simpl", "", imp(P4, "D e. TM")),
        ("a2", "simpr", "", imp(P4, "C e. dom ( TMStep ` D )")),
        ("v", "tmstepfv2", "", imp(P4, f"( ( TMStep ` D ) ` C ) = {RHS}")),
        ("dm", "tmstepdm", "", imp("D e. TM",
                                   f"dom ( TMStep ` D ) = {doms('D')}")),
        ("a3", "syl", "a1 dm"),
        ("a4", "eleqtrd", "a2 a3"),
    ] + domsub("C") + [
        ("el", "elrab", "u5", f"|- ( C e. {doms('D')} <-> ( C e. {CONF} "
         f"/\\ {KC} e. dom D ) )"),
        ("a5", "sylib", "a4 el"),
        ("a6", "simpld", "a5"),
        ("a7", "simprd", "a5"),
        ("f0", "tmf", "", imp("D e. TM", f"D : dom D --> {OUT}")),
        ("f", "syl", "a1 f0"),
        ("x", "ffvelcdmd", "f a7"),
        ("x1a", "xp1st", "", imp(f"{XC} e. {OUT}", f"( 1st ` {XC} ) e. {NN}")),
        ("x1", "syl", "x x1a"),
        ("x11a", "xp1st", "", imp(f"( 1st ` {XC} ) e. {NN}",
                                  f"( 1st ` ( 1st ` {XC} ) ) e. NN0")),
        ("x11", "syl", "x1 x11a"),
        ("x12a", "xp2nd", "", imp(f"( 1st ` {XC} ) e. {NN}",
                                  f"( 2nd ` ( 1st ` {XC} ) ) e. NN0")),
        ("x12", "syl", "x1 x12a"),
        ("x2a", "xp2nd", "", imp(f"{XC} e. {OUT}", f"( 2nd ` {XC} ) e. {TP}")),
        ("x2", "syl", "x x2a"),
        ("n1", "negex", "", "|- -u 1 e. _V"),
        ("tz", "tpss", "n1 c0ex 1ex", f"|- ( ( -u 1 e. ZZ /\\ 0 e. ZZ /\\ "
         f"1 e. ZZ ) <-> {TP} C_ ZZ )"),
        ("tz1", "3pm3.2i", "neg1z 0z 1z"),
        ("tz2", "mpbi", "tz1 tz"),
        ("x3", "sselid", "tz2 x2"),
        ("c2a", "xp2nd", "", imp(f"C e. {CONF}", f"( 2nd ` C ) e. {TAPES}")),
        ("c2", "syl", "a6 c2a"),
        ("c3a", "elmapi", "", imp(f"( 2nd ` C ) e. {TAPES}",
                                  "( 2nd ` C ) : ZZ --> NN0")),
        ("c3", "syl", "c2 c3a"),
        ("i1", "simpr", "", imp(f"( {P4} /\\ i e. ZZ )", "i e. ZZ")),
        ("i2", "adantr", "x3", imp(f"( {P4} /\\ i e. ZZ )",
                                   f"( 2nd ` {XC} ) e. ZZ")),
        ("i3", "zaddcld", "i1 i2"),
        ("i4", "adantr", "c3", imp(f"( {P4} /\\ i e. ZZ )",
                                   "( 2nd ` C ) : ZZ --> NN0")),
        ("i5", "ffvelcdmd", "i4 i3"),
        ("i6", "adantr", "x12", imp(f"( {P4} /\\ i e. ZZ )",
                                    f"( 2nd ` ( 1st ` {XC} ) ) e. NN0")),
        ("i7", "ifcld", "i6 i5", imp(
            f"( {P4} /\\ i e. ZZ )",
            f"if ( ( i + ( 2nd ` {XC} ) ) = 0 , ( 2nd ` ( 1st ` {XC} ) ) , "
            f"( ( 2nd ` C ) ` ( i + ( 2nd ` {XC} ) ) ) ) e. NN0")),
        ("eq", "eqid", "", f"|- {tape(XC, 'C')} = {tape(XC, 'C')}"),
        ("fm", "fmptd", "i7 eq"),
        ("me", "elmap", "nn0ex zex", f"|- ( {tape(XC, 'C')} e. {TAPES} <-> "
         f"{tape(XC, 'C')} : ZZ --> NN0 )"),
        ("mm", "sylibr", "fm me"),
        ("opa", "opelxpi", "", imp(
            f"( ( 1st ` ( 1st ` {XC} ) ) e. NN0 /\\ {tape(XC, 'C')} e. "
            f"{TAPES} )", f"{RHS} e. {CONF}")),
        ("op", "syl2anc", "x11 mm opa"),
        ("qed", "eqeltrd", "v op"),
    ],
    ["C", "D"],
)

TD = "( TMStep ` D )"

tmstepf = thm(
    "tmstepf",
    "The step function of a Turing machine is a function from its domain "
    "to the configurations.",
    f"( D e. TM -> {TD} : dom {TD} --> {CONF} )",
    [
        ("f0", "tmstepfun", "", f"|- Fun {TD}"),
        ("f1", "funfn", "", f"|- ( Fun {TD} <-> {TD} Fn dom {TD} )"),
        ("f2", "mpbi", "f0 f1"),
        ("f3", "a1i", "f2", imp("D e. TM", f"{TD} Fn dom {TD}")),
        ("c", "tmstepcl", "", imp(f"( D e. TM /\\ x e. dom {TD} )",
                                  f"( {TD} ` x ) e. {CONF}")),
        ("r", "ralrimiva", "c", imp("D e. TM", f"A. x e. dom {TD} "
                                         f"( {TD} ` x ) e. {CONF}")),
        ("e", "ffnfv", "", f"|- ( {TD} : dom {TD} --> {CONF} <-> ( {TD} Fn "
         f"dom {TD} /\\ A. x e. dom {TD} ( {TD} ` x ) e. {CONF} ) )"),
        ("qed", "sylanbrc", "f3 r e"),
    ],
)
tmstepf["dvlines"] = ["$d x D $."]

tmsteprel = thm(
    "tmsteprel",
    "The step function of a Turing machine is a relation between "
    "configurations.",
    f"( D e. TM -> {TD} C_ ( {CONF} X. {CONF} ) )",
    [
        ("f", "tmstepf", "", f"|- ( D e. TM -> {TD} : dom {TD} --> {CONF} )"),
        ("g", "fssxp", "", f"|- ( {TD} : dom {TD} --> {CONF} -> {TD} C_ "
         f"( dom {TD} X. {CONF} ) )"),
        ("s", "syl", "f g"),
        ("d", "tmstepdm", "", imp("D e. TM", f"dom {TD} = {doms('D')}")),
        ("r", "ssrab2", "", f"|- {doms('D')} C_ {CONF}"),
        ("d2", "eqsstrdi", "d r"),
        ("x", "xpss1", "", f"|- ( dom {TD} C_ {CONF} -> ( dom {TD} X. "
         f"{CONF} ) C_ ( {CONF} X. {CONF} ) )"),
        ("x2", "syl", "d2 x"),
        ("qed", "sstrd", "s x2"),
    ],
    ["D"],
)

tmstep0 = thm(
    "tmstep0",
    "The machine without transitions never steps:  its step function is "
    "empty.",
    "( TMStep ` (/) ) = (/)",
    [
        ("v0", "tmstepval", "", stepval("(/)", "_V")),
        ("v", "ax-mp", "0ex v0"),
        ("n2", "eleq2i", "dm0", f"|- ( {key('e')} e. dom (/) <-> "
         f"{key('e')} e. (/) )"),
        ("n3", "noel", "", f"|- -. {key('e')} e. (/)"),
        ("n4", "mtbir", "n3 n2"),
        ("n5", "rgenw", "n4", f"|- A. e e. {CONF} -. {key('e')} e. dom (/)"),
        ("n6a", "rabeq0", "", f"|- ( {doms('(/)')} = (/) <-> "
         f"A. e e. {CONF} -. {key('e')} e. dom (/) )"),
        ("n6", "mpbir", "n5 n6a"),
        ("n7a", "mpteq1", "", f"|- ( {doms('(/)')} = (/) -> {step('(/)')} = "
         f"( c e. (/) |-> {body('(/)', 'c')} ) )"),
        ("n7", "ax-mp", "n6 n7a"),
        ("n8", "mpt0", "", f"|- ( c e. (/) |-> {body('(/)', 'c')} ) = (/)"),
        ("qed", "3eqtri", "v n7 n8"),
    ],
    [],
)

tmfnval = thm(
    "tmfnval",
    "Value of ` TMFn ` of ~ df-tmfn at a machine:  the relation between "
    "inputs and outputs of the machine.",
    f"( D e. V -> ( TMFn ` D ) = {fn('D')} )",
    [
        ("t1", "fveq2", "", "|- ( d = D -> ( TMStep ` d ) = ( TMStep ` D ) )"),
        ("t2", "fveq2d", "t1", "|- ( d = D -> ( t* ` ( TMStep ` d ) ) = "
         "( t* ` ( TMStep ` D ) ) )"),
        ("t3", "imaeq1d", "t2", f"|- ( d = D -> ( ( t* ` ( TMStep ` d ) ) "
         f"\" {sng(init('n'))} ) = ( ( t* ` ( TMStep ` D ) ) \" "
         f"{sng(init('n'))} ) )"),
        ("t4", "uneq2d", "t3", f"|- ( d = D -> {reach('d', 'n')} = "
         f"{reach('D', 'n')} )"),
        ("t5", "dmeqd", "t1"),
        ("t6", "eleq2d", "t5", "|- ( d = D -> ( c e. dom ( TMStep ` d ) <-> "
         "c e. dom ( TMStep ` D ) ) )"),
        ("t7", "notbid", "t6"),
        ("t8", "anbi1d", "t7", f"|- ( d = D -> ( {halt('d', 'm', 'c')} <-> "
         f"{halt('D', 'm', 'c')} ) )"),
        ("t9", "rexeqbidv", "t4 t8", f"|- ( d = D -> ( {ex('d', 'n', 'm')} "
         f"<-> {ex('D', 'n', 'm')} ) )"),
        ("t10", "anbi2d", "t9", f"|- ( d = D -> ( {phi('d', 'n', 'm')} <-> "
         f"{phi('D', 'n', 'm')} ) )"),
        ("t11", "opabbidv", "t10", f"|- ( d = D -> {fn('d')} = {fn('D')} )"),
        ("df", "df-tmfn", "", f"|- TMFn = ( d e. _V |-> {fn('d')} )"),
        ("sx", "opabssxp", "", f"|- {fn('D')} C_ {NN}"),
        ("xe", "xpex", "nn0ex nn0ex"),
        ("se", "ssexi", "xe sx"),
        ("v", "fvmpt", "t11 df se"),
        ("e", "elex", "", "|- ( D e. V -> D e. _V )"),
        ("qed", "syl", "e v"),
    ],
    ["D"],
)

tmfnss = thm(
    "tmfnss",
    "The function computed by a Turing machine is a relation on the "
    "nonnegative integers.",
    f"( TMFn ` D ) C_ {NN}",
    [
        ("sx", "opabssxp", "", f"|- {fn('d')} C_ {NN}"),
        ("r", "rgenw", "sx", f"|- A. d e. _V {fn('d')} C_ {NN}"),
        ("df", "df-tmfn", "", f"|- TMFn = ( d e. _V |-> {fn('d')} )"),
        ("f", "fvmptss", "df", f"|- ( A. d e. _V {fn('d')} C_ {NN} -> "
         f"( TMFn ` D ) C_ {NN} )"),
        ("qed", "ax-mp", "r f"),
    ],
    ["D"],
)

NM = "( n = N /\\ m = M )"

tmfnbr = thm(
    "tmfnbr",
    "The function computed by a Turing machine relates ` N ` to ` M ` if "
    "and only if the machine started on ` N ` ones reaches a halting "
    "configuration with ` M ` ones.",
    f"( D e. V -> ( N ( TMFn ` D ) M <-> {phi('D', 'N', 'M')} ) )",
    [
        ("s1", "simpl", "", imp(NM, "n = N")),
        ("s2", "simpr", "", imp(NM, "m = M")),
        ("u1", "oveq2d", "s1", imp(NM, "( 0 ..^ n ) = ( 0 ..^ N )")),
        ("u2", "eleq2d", "u1", imp(NM, "( i e. ( 0 ..^ n ) <-> "
                                       "i e. ( 0 ..^ N ) )")),
        ("u3", "ifbid", "u2", imp(NM, "if ( i e. ( 0 ..^ n ) , 1 , 0 ) = "
                                      "if ( i e. ( 0 ..^ N ) , 1 , 0 )")),
        ("u4", "mpteq2dv", "u3", imp(NM, f"{itape('n')} = {itape('N')}")),
        ("u5", "opeq2d", "u4", imp(NM, f"{init('n')} = {init('N')}")),
        ("u6", "sneqd", "u5"),
        ("u7", "imaeq2d", "u6", imp(NM, f"( ( t* ` {TD} ) \" "
                                        f"{sng(init('n'))} ) = ( ( t* ` "
                                        f"{TD} ) \" {sng(init('N'))} )")),
        ("u8", "uneq12d", "u6 u7"),
        ("w1", "eqeq1d", "s2", imp(NM, f"( m = {ones('c')} <-> "
                                       f"M = {ones('c')} )")),
        ("w2", "anbi2d", "w1", imp(NM, f"( {halt('D', 'm', 'c')} <-> "
                                       f"{halt('D', 'M', 'c')} )")),
        ("u9", "rexeqbidv", "u8 w2", imp(NM, f"( {ex('D', 'n', 'm')} <-> "
                                             f"{ex('D', 'N', 'M')} )")),
        ("eq", "eqid", "", f"|- {fn('D')} = {fn('D')}"),
        ("br", "brab2a", "u9 eq", f"|- ( N {fn('D')} M <-> "
         f"{phi('D', 'N', 'M')} )"),
        ("v", "tmfnval", "", imp("D e. V", f"( TMFn ` D ) = {fn('D')}")),
        ("b", "breqd", "v", imp("D e. V", f"( N ( TMFn ` D ) M <-> "
                                          f"N {fn('D')} M )")),
        ("qed", "bitrdi", "b br"),
    ],
    ["D", "N", "M", "V"],
)

IFN = "if ( i e. ( 0 ..^ N ) , 1 , 0 )"

tminitcl = thm(
    "tminitcl",
    "The initial tape of a Turing machine with ` N ` ones is a tape.",
    f"{itape('N')} e. {TAPES}",
    [
        ("c", "ifcli", "1nn0 0nn0", f"|- {IFN} e. NN0"),
        ("a", "a1i", "c", imp("i e. ZZ", f"{IFN} e. NN0")),
        ("eq", "eqid", "", f"|- {itape('N')} = {itape('N')}"),
        ("f", "fmpti", "eq a"),
        ("e", "elmap", "nn0ex zex", f"|- ( {itape('N')} e. {TAPES} <-> "
         f"{itape('N')} : ZZ --> NN0 )"),
        ("qed", "mpbir", "f e"),
    ],
    ["N"],
)

PS = "i e. ( 0 ..^ N )"
PRE = f"( `' {itape('N')} \" {{ 1 }} )"

tminitones = thm(
    "tminitones",
    "The initial tape for input ` N ` has ` N ` ones.",
    f"( N e. NN0 -> ( # ` {PRE} ) = N )",
    [
        ("eq", "eqid", "", f"|- {itape('N')} = {itape('N')}"),
        ("p", "mptpreima", "eq", f"|- {PRE} = {{ i e. ZZ | {IFN} e. "
         "{ 1 } }"),
        ("q1", "elsn2", "1ex", f"|- ( {IFN} e. {{ 1 }} <-> {IFN} = 1 )"),
        ("q2", "eqcom", "", f"|- ( {IFN} = 1 <-> 1 = {IFN} )"),
        ("q3", "eqif", "", f"|- ( 1 = {IFN} <-> ( ( {PS} /\\ 1 = 1 ) \\/ "
         f"( -. {PS} /\\ 1 = 0 ) ) )"),
        ("q4", "eqid", "", "|- 1 = 1"),
        ("q5", "biantru", "q4", f"|- ( {PS} <-> ( {PS} /\\ 1 = 1 ) )"),
        ("q7", "neii", "ax-1ne0"),
        ("q8", "intnan", "q7", f"|- -. ( -. {PS} /\\ 1 = 0 )"),
        ("q9", "biorfri", "q8", f"|- ( ( {PS} /\\ 1 = 1 ) <-> ( ( {PS} /\\ "
         f"1 = 1 ) \\/ ( -. {PS} /\\ 1 = 0 ) ) )"),
        ("q10", "bitri", "q5 q9"),
        ("q11", "3bitri", "q1 q2 q3"),
        ("q", "bitr4i", "q11 q10"),
        ("r", "rabbii", "q", f"|- {{ i e. ZZ | {IFN} e. {{ 1 }} }} = "
         f"{{ i e. ZZ | {PS} }}"),
        ("s", "dfin5", "", f"|- ( ZZ i^i ( 0 ..^ N ) ) = {{ i e. ZZ | {PS} }}"),
        ("t0", "sseqin2", "", "|- ( ( 0 ..^ N ) C_ ZZ <-> ( ZZ i^i "
         "( 0 ..^ N ) ) = ( 0 ..^ N ) )"),
        ("t1", "fzossz", "", "|- ( 0 ..^ N ) C_ ZZ"),
        ("t", "mpbi", "t1 t0"),
        ("u", "eqtr3i", "s t"),
        ("w", "3eqtri", "p r u"),
        ("x", "fveq2i", "w", f"|- ( # ` {PRE} ) = ( # ` ( 0 ..^ N ) )"),
        ("h", "hashfzo0", "", "|- ( N e. NN0 -> ( # ` ( 0 ..^ N ) ) = N )"),
        ("qed", "eqtrid", "x h"),
    ],
    ["N"],
)

T0 = "( TMStep ` (/) )"
IN = init("n")

tmfn0 = thm(
    "tmfn0",
    "The machine without transitions halts at once, so it computes the "
    "identity function on the nonnegative integers.",
    "( TMFn ` (/) ) = ( _I |` NN0 )",
    [
        ("r1", "pm3.2i", "0ex rel0"),
        ("r2a", "uneq12i", "dm0 rn0"),
        ("un0", "un0", "", "|- ( (/) u. (/) ) = (/)"),
        ("r2b", "eqtri", "r2a un0", "|- ( dom (/) u. ran (/) ) = (/)"),
        ("r2c", "reseq2i", "r2b", "|- ( _I |` ( dom (/) u. ran (/) ) ) = "
         "( _I |` (/) )"),
        ("res0", "res0", "", "|- ( _I |` (/) ) = (/)"),
        ("r2d", "eqtri", "r2c res0"),
        ("r2", "eqimssi", "r2d"),
        ("co01", "co01", "", "|- ( (/) o. (/) ) = (/)"),
        ("r3", "eqimssi", "co01", "|- ( (/) o. (/) ) C_ (/)"),
        ("r4", "pm3.2i", "r2 r3"),
        ("r5", "pm3.2i", "r1 r4"),
        ("rt0", "cotrrtrclfv", "", "|- ( ( ( (/) e. _V /\\ Rel (/) ) /\\ "
         "( ( _I |` ( dom (/) u. ran (/) ) ) C_ (/) /\\ ( (/) o. (/) ) C_ "
         "(/) ) ) -> ( t* ` (/) ) = (/) )"),
        ("rt", "ax-mp", "r5 rt0"),
        ("z2", "fveq2i", "tmstep0", f"|- ( t* ` {T0} ) = ( t* ` (/) )"),
        ("z3", "eqtri", "z2 rt"),
        ("z4", "imaeq1i", "z3", f"|- ( ( t* ` {T0} ) \" {sng(IN)} ) = "
         f"( (/) \" {sng(IN)} )"),
        ("z5", "0ima", "", f"|- ( (/) \" {sng(IN)} ) = (/)"),
        ("z6", "eqtri", "z4 z5"),
        ("z7", "uneq2i", "z6", f"|- {reach('(/)', 'n')} = ( {sng(IN)} u. "
         "(/) )"),
        ("z8", "un0", "", f"|- ( {sng(IN)} u. (/) ) = {sng(IN)}"),
        ("z9", "eqtri", "z7 z8"),
        ("y1", "rexeqi", "z9", f"|- ( {ex('(/)', 'n', 'm')} <-> E. c e. "
         f"{sng(IN)} {halt('(/)', 'm', 'c')} )"),
        ("s1", "eleq1", "", f"|- ( c = {IN} -> ( c e. dom {T0} <-> "
         f"{IN} e. dom {T0} ) )"),
        ("s2", "notbid", "s1"),
        ("s3", "fveq2", "", f"|- ( c = {IN} -> ( 2nd ` c ) = "
         f"( 2nd ` {IN} ) )"),
        ("s4", "cnveqd", "s3"),
        ("s5", "imaeq1d", "s4", f"|- ( c = {IN} -> ( `' ( 2nd ` c ) \" "
         f"{{ 1 }} ) = ( `' ( 2nd ` {IN} ) \" {{ 1 }} ) )"),
        ("s6", "fveq2d", "s5", f"|- ( c = {IN} -> {ones('c')} = "
         f"{ones(IN)} )"),
        ("s7", "eqeq2d", "s6", f"|- ( c = {IN} -> ( m = {ones('c')} <-> "
         f"m = {ones(IN)} ) )"),
        ("s8", "anbi12d", "s2 s7"),
        ("ox", "opex", "", f"|- {IN} e. _V"),
        ("y2", "rexsn", "ox s8"),
        ("d1", "dmeqi", "tmstep0", f"|- dom {T0} = dom (/)"),
        ("d2", "eqtri", "d1 dm0"),
        ("d3", "eleq2i", "d2", f"|- ( {IN} e. dom {T0} <-> {IN} e. (/) )"),
        ("d4", "noel", "", f"|- -. {IN} e. (/)"),
        ("d5", "mtbir", "d4 d3"),
        ("d6", "biantrur", "d5", f"|- ( m = {ones(IN)} <-> "
         f"{halt('(/)', 'm', IN)} )"),
        ("y3", "bitri", "y1 y2"),
        ("y4", "bitr4i", "y3 d6"),
        ("tx", "mptex", "zex", f"|- {itape('n')} e. _V"),
        ("o1", "op2nd", "c0ex tx", f"|- ( 2nd ` {IN} ) = {itape('n')}"),
        ("o2", "cnveqi", "o1"),
        ("o3", "imaeq1i", "o2", f"|- ( `' ( 2nd ` {IN} ) \" {{ 1 }} ) = "
         f"( `' {itape('n')} \" {{ 1 }} )"),
        ("o4", "fveq2i", "o3", f"|- {ones(IN)} = ( # ` ( `' {itape('n')} "
         "\" { 1 } ) )"),
        ("y5", "tminitones", "", f"|- ( n e. NN0 -> ( # ` ( `' "
         f"{itape('n')} \" {{ 1 }} ) ) = n )"),
        ("y6", "eqtrid", "o4 y5"),
        ("y7", "eqeq2d", "y6", f"|- ( n e. NN0 -> ( m = {ones(IN)} <-> "
         "m = n ) )"),
        ("y9", "bitrid", "y4 y7"),
        ("y10", "adantr", "y9", f"|- ( ( n e. NN0 /\\ m e. NN0 ) -> "
         f"( {ex('(/)', 'n', 'm')} <-> m = n ) )"),
        ("y11", "pm5.32i", "y10"),
        ("y12", "anass", "", "|- ( ( ( n e. NN0 /\\ m e. NN0 ) /\\ m = n ) "
         "<-> ( n e. NN0 /\\ ( m e. NN0 /\\ m = n ) ) )"),
        ("y13", "eleq1", "", "|- ( m = n -> ( m e. NN0 <-> n e. NN0 ) )"),
        ("y14", "pm5.32ri", "y13"),
        ("y15", "anbi2i", "y14", "|- ( ( n e. NN0 /\\ ( m e. NN0 /\\ m = n ) "
         ") <-> ( n e. NN0 /\\ ( n e. NN0 /\\ m = n ) ) )"),
        ("y16", "anabs5", "", "|- ( ( n e. NN0 /\\ ( n e. NN0 /\\ m = n ) ) "
         "<-> ( n e. NN0 /\\ m = n ) )"),
        ("y17", "3bitri", "y12 y15 y16"),
        ("y18", "bitri", "y11 y17"),
        ("ob", "opabbii", "y18", f"|- {fn('(/)')} = {{ <. n , m >. | "
         "( n e. NN0 /\\ m = n ) }"),
        ("tv0", "tmfnval", "", f"|- ( (/) e. _V -> ( TMFn ` (/) ) = "
         f"{fn('(/)')} )"),
        ("tv", "ax-mp", "0ex tv0"),
        ("a", "eqtri", "tv ob"),
        ("id", "opabresid", "", "|- ( _I |` NN0 ) = { <. n , m >. | "
         "( n e. NN0 /\\ m = n ) }"),
        ("qed", "eqtr4i", "a id"),
    ],
    [],
)

tmfnfn = thm(
    "tmfnfn",
    "The operation ` TMFn ` is a function on the universe.",
    "TMFn Fn _V",
    [
        ("sx", "opabssxp", "", f"|- {fn('d')} C_ {NN}"),
        ("xe", "xpex", "nn0ex nn0ex"),
        ("se", "ssexi", "xe sx"),
        ("df", "df-tmfn", "", f"|- TMFn = ( d e. _V |-> {fn('d')} )"),
        ("qed", "fnmpti", "se df"),
    ],
    [],
)

eltmcomp = thm(
    "eltmcomp",
    "A function is Turing computable if and only if some Turing machine "
    "computes it.",
    "( F e. TMComp <-> E. d e. TM F = ( TMFn ` d ) )",
    [
        ("a", "eleq2i", "df-tmcomp", "|- ( F e. TMComp <-> "
         "F e. ( TMFn \" TM ) )"),
        ("ssv", "ssv", "", "|- TM C_ _V"),
        ("p", "pm3.2i", "tmfnfn ssv", "|- ( TMFn Fn _V /\\ TM C_ _V )"),
        ("b0", "fvelimab", "", "|- ( ( TMFn Fn _V /\\ TM C_ _V ) -> "
         "( F e. ( TMFn \" TM ) <-> E. d e. TM ( TMFn ` d ) = F ) )"),
        ("b", "ax-mp", "p b0"),
        ("c", "eqcom", "", "|- ( ( TMFn ` d ) = F <-> F = ( TMFn ` d ) )"),
        ("c2", "rexbii", "c", "|- ( E. d e. TM ( TMFn ` d ) = F <-> "
         "E. d e. TM F = ( TMFn ` d ) )"),
        ("qed", "3bitri", "a b c2"),
    ],
    ["F"],
)

tmcompid = thm(
    "tmcompid",
    "The identity function on the nonnegative integers is Turing "
    "computable, see ~ tmfn0 .",
    "( _I |` NN0 ) e. TMComp",
    [
        ("ssv", "ssv", "", "|- TM C_ _V"),
        ("p", "3pm3.2i", "tmfnfn ssv tm0", "|- ( TMFn Fn _V /\\ TM C_ _V /\\ "
         "(/) e. TM )"),
        ("f0", "fnfvima", "", "|- ( ( TMFn Fn _V /\\ TM C_ _V /\\ (/) e. TM ) "
         "-> ( TMFn ` (/) ) e. ( TMFn \" TM ) )"),
        ("f", "ax-mp", "p f0"),
        ("g", "eqeltrri", "tmfn0 f"),
        ("qed", "eleqtrri", "g df-tmcomp"),
    ],
)

ALL = [
    eltm, tmfun, tmdmss, tmf, tm0, tmstepval, tmstepfun, tmstepdm,
    tmstepdmel, tmstepfv2, tmstepfv, tmstepcl, tmstepf, tmsteprel, tmstep0,
    tmfnval, tmfnss, tmfnbr, tminitcl, tminitones, tmfn0, tmfnfn, eltmcomp,
    tmcompid,
]
