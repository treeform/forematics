"""Beta reduction: the closure rules of LBeta and its minimality."""
AUTHOR = "opus"


def thm(label, text, concl, steps, dv=None):
    """Packs one theorem without a Lean counterpart."""
    out = dict(
        label=label, lean=None, module=None, text=text, hyps=[],
        concl=concl, steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


def br(a, r, b):
    """Returns the relation formula ` a r b ` ."""
    return f"{a} {r} {b}"


def lb(a):
    """Returns the abstraction of ` a ` ."""
    return f"( LAbs ` {a} )"


def ap(a, b):
    """Returns the application of ` a ` to ` b ` ."""
    return f"( {a} LApp {b} )"


def sb(a, b):
    """Returns the substitution of ` b ` for index zero in ` a ` ."""
    return f"( 0 ( LSub ` {a} ) {b} )"


def p1(r, x, y):
    """Returns the beta rule clause."""
    return br(ap(lb(x), y), r, sb(x, y))


def p3(r, x, y):
    """Returns the abstraction rule clause."""
    return f"( {br(x, r, y)} -> {br(lb(x), r, lb(y))} )"


def q(r, x, y, z):
    """Returns the two application clauses for ` z ` ."""
    return f"( {br(ap(x, z), r, ap(y, z))} /\\ {br(ap(z, x), r, ap(z, y))} )"


def p4(r, x, y):
    """Returns the application rule clause."""
    return f"( {br(x, r, y)} -> A. z e. NN0 {q(r, x, y, 'z')} )"


def body(r):
    """Returns the body of the closure condition of ~ df-lbeta ."""
    return f"( {p1(r, 'x', 'y')} /\\ {p3(r, 'x', 'y')} /\\ {p4(r, 'x', 'y')} )"


def phi(r):
    """Returns the closure condition of ~ df-lbeta for the relation ` r ` ."""
    return f"A. x e. NN0 A. y e. NN0 {body(r)}"


def dvs(*names):
    """Distinct variable lines for the bound variables of ~ df-lbeta ."""
    return [f"$d r x y z {n} $." for n in names]


DF = f"|- LBeta = |^| {{ r | {phi('r')} }}"
OP = "<. A , B >."

brlbeta = thm(
    "brlbeta",
    "Two terms are related by one step beta reduction exactly when every "
    "relation that satisfies the closure condition of ~ df-lbeta relates "
    "them.",
    f"|- ( A LBeta B <-> A. r ( {phi('r')} -> A r B ) )",
    [
        ("b1", "df-br", "", f"|- ( A LBeta B <-> {OP} e. LBeta )"),
        ("d", "df-lbeta", "", DF),
        ("b2", "eleq2i", "d", f"|- ( {OP} e. LBeta <-> {OP} e. "
         f"|^| {{ r | {phi('r')} }} )"),
        ("b3", "bitri", "b1 b2"),
        ("ex", "opex", "", f"|- {OP} e. _V"),
        ("b4", "elintab", "ex", f"|- ( {OP} e. |^| {{ r | {phi('r')} }} "
         f"<-> A. r ( {phi('r')} -> {OP} e. r ) )"),
        ("b5", "bitri", "b3 b4"),
        ("c1", "df-br", "", f"|- ( A r B <-> {OP} e. r )"),
        ("c2", "imbi2i", "c1", f"|- ( ( {phi('r')} -> A r B ) <-> "
         f"( {phi('r')} -> {OP} e. r ) )"),
        ("c3", "albii", "c2", f"|- ( A. r ( {phi('r')} -> A r B ) <-> "
         f"A. r ( {phi('r')} -> {OP} e. r ) )"),
        ("qed", "bitr4i", "b5 c3"),
    ],
    dv=dvs("A", "B"),
)


def pick(name, ref, part):
    """Steps proving ` ( phi -> A. x e. NN0 A. y e. NN0 part ) ` ."""
    return [
        (name + "1", ref, "", f"|- ( {body('r')} -> {part} )"),
        (name + "2", "ralimi", name + "1", f"|- ( A. y e. NN0 {body('r')} "
         f"-> A. y e. NN0 {part} )"),
        (name, "ralimi", name + "2", f"|- ( {phi('r')} -> A. x e. NN0 "
         f"A. y e. NN0 {part} )"),
    ]


def back(name, a, b):
    """Steps proving ` ( X -> ( phi -> a r b ) ) ` from ` X -> a LBeta b ` .

    The step ` name + "h" ` must prove ` ( X -> a LBeta b ) ` .
    """
    return [
        (name + "b", "brlbeta", "", f"|- ( {a} LBeta {b} <-> "
         f"A. r ( {phi('r')} -> {a} r {b} ) )"),
        (name + "a", "sylib", f"{name}h {name}b"),
        (name + "s", "sp", "", f"|- ( A. r ( {phi('r')} -> {a} r {b} ) -> "
         f"( {phi('r')} -> {a} r {b} ) )"),
        (name, "syl", f"{name}a {name}s"),
    ]


def close(ph, a, b, name):
    """Steps turning ` ( ph -> ( phi -> a r b ) ) ` into ` a LBeta b ` ."""
    return [
        ("al", "alrimiv", name, f"|- ( {ph} -> A. r ( {phi('r')} -> "
         f"{a} r {b} ) )"),
        ("bb", "brlbeta", "", f"|- ( {a} LBeta {b} <-> "
         f"A. r ( {phi('r')} -> {a} r {b} ) )"),
        ("qed", "sylibr", "al bb"),
    ]


PAB = "( A e. NN0 /\\ B e. NN0 )"

lbetabeta = thm(
    "lbetabeta",
    "Beta rule:  an abstraction applied to a term reduces in one step to "
    "the body with the term substituted for index zero.",
    f"|- ( {PAB} -> {ap(lb('A'), 'B')} LBeta {sb('A', 'B')} )",
    pick("u", "simp1", p1("r", "x", "y")) + [
        ("ex1", "fveq2", "", f"|- ( x = A -> {lb('x')} = {lb('A')} )"),
        ("ex2", "oveq1d", "ex1", f"|- ( x = A -> {ap(lb('x'), 'y')} = "
         f"{ap(lb('A'), 'y')} )"),
        ("ex3", "fveq2", "", "|- ( x = A -> ( LSub ` x ) = ( LSub ` A ) )"),
        ("ex4", "oveqd", "ex3", f"|- ( x = A -> {sb('x', 'y')} = "
         f"{sb('A', 'y')} )"),
        ("ex", "breq12d", "ex2 ex4", f"|- ( x = A -> ( {p1('r', 'x', 'y')} "
         f"<-> {p1('r', 'A', 'y')} ) )"),
        ("ey1", "oveq2", "", f"|- ( y = B -> {ap(lb('A'), 'y')} = "
         f"{ap(lb('A'), 'B')} )"),
        ("ey2", "oveq2", "", f"|- ( y = B -> {sb('A', 'y')} = "
         f"{sb('A', 'B')} )"),
        ("ey", "breq12d", "ey1 ey2", f"|- ( y = B -> ( {p1('r', 'A', 'y')} "
         f"<-> {p1('r', 'A', 'B')} ) )"),
        ("i", "rspc2v", "ex ey", f"|- ( {PAB} -> ( A. x e. NN0 A. y e. NN0 "
         f"{p1('r', 'x', 'y')} -> {p1('r', 'A', 'B')} ) )"),
        ("j", "syl5", "u i"),
    ] + close(PAB, ap(lb("A"), "B"), sb("A", "B"), "j"),
    dv=dvs("A", "B"),
)

P3 = "( A e. NN0 /\\ B e. NN0 /\\ A LBeta B )"

lbetaabs = thm(
    "lbetaabs",
    "One step beta reduction is closed under abstraction.",
    f"|- ( {P3} -> {lb('A')} LBeta {lb('B')} )",
    pick("u", "simp2", p3("r", "x", "y")) + [
        ("ex1", "breq1", "", "|- ( x = A -> ( x r y <-> A r y ) )"),
        ("ex2", "fveq2", "", f"|- ( x = A -> {lb('x')} = {lb('A')} )"),
        ("ex3", "breq1d", "ex2", f"|- ( x = A -> ( {br(lb('x'), 'r', lb('y'))}"
         f" <-> {br(lb('A'), 'r', lb('y'))} ) )"),
        ("ex", "imbi12d", "ex1 ex3"),
        ("ey1", "breq2", "", "|- ( y = B -> ( A r y <-> A r B ) )"),
        ("ey2", "fveq2", "", f"|- ( y = B -> {lb('y')} = {lb('B')} )"),
        ("ey3", "breq2d", "ey2", f"|- ( y = B -> ( {br(lb('A'), 'r', lb('y'))}"
         f" <-> {br(lb('A'), 'r', lb('B'))} ) )"),
        ("ey", "imbi12d", "ey1 ey3"),
        ("i", "rspc2v", "ex ey", f"|- ( {PAB} -> ( A. x e. NN0 A. y e. NN0 "
         f"{p3('r', 'x', 'y')} -> {p3('r', 'A', 'B')} ) )"),
        ("i3", "3adant3", "i", f"|- ( {P3} -> ( A. x e. NN0 A. y e. NN0 "
         f"{p3('r', 'x', 'y')} -> {p3('r', 'A', 'B')} ) )"),
        ("j", "syl5", "u i3"),
        ("kh", "simp3", "", f"|- ( {P3} -> A LBeta B )"),
    ] + back("k", "A", "B") + [
        ("m", "mpdd", "k j"),
    ] + close(P3, lb("A"), lb("B"), "m"),
    dv=dvs("A", "B"),
)

P4 = f"( {P3} /\\ C e. NN0 )"


def appsteps(which):
    """Steps of the two application rules, ` which ` is simpl or simpr."""
    qx = q("r", "x", "y", "z")
    return pick("u", "simp3", p4("r", "x", "y")) + [
        ("ex1", "breq1", "", "|- ( x = A -> ( x r y <-> A r y ) )"),
        ("ex2", "oveq1", "", f"|- ( x = A -> {ap('x', 'z')} = "
         f"{ap('A', 'z')} )"),
        ("ex3", "breq1d", "ex2", f"|- ( x = A -> ( "
         f"{br(ap('x', 'z'), 'r', ap('y', 'z'))} <-> "
         f"{br(ap('A', 'z'), 'r', ap('y', 'z'))} ) )"),
        ("ex4", "oveq2", "", f"|- ( x = A -> {ap('z', 'x')} = "
         f"{ap('z', 'A')} )"),
        ("ex5", "breq1d", "ex4", f"|- ( x = A -> ( "
         f"{br(ap('z', 'x'), 'r', ap('z', 'y'))} <-> "
         f"{br(ap('z', 'A'), 'r', ap('z', 'y'))} ) )"),
        ("ex6", "anbi12d", "ex3 ex5"),
        ("ex7", "ralbidv", "ex6", f"|- ( x = A -> ( A. z e. NN0 {qx} <-> "
         f"A. z e. NN0 {q('r', 'A', 'y', 'z')} ) )"),
        ("ex", "imbi12d", "ex1 ex7"),
        ("ey1", "breq2", "", "|- ( y = B -> ( A r y <-> A r B ) )"),
        ("ey2", "oveq1", "", f"|- ( y = B -> {ap('y', 'z')} = "
         f"{ap('B', 'z')} )"),
        ("ey3", "breq2d", "ey2", f"|- ( y = B -> ( "
         f"{br(ap('A', 'z'), 'r', ap('y', 'z'))} <-> "
         f"{br(ap('A', 'z'), 'r', ap('B', 'z'))} ) )"),
        ("ey4", "oveq2", "", f"|- ( y = B -> {ap('z', 'y')} = "
         f"{ap('z', 'B')} )"),
        ("ey5", "breq2d", "ey4", f"|- ( y = B -> ( "
         f"{br(ap('z', 'A'), 'r', ap('z', 'y'))} <-> "
         f"{br(ap('z', 'A'), 'r', ap('z', 'B'))} ) )"),
        ("ey6", "anbi12d", "ey3 ey5"),
        ("ey7", "ralbidv", "ey6", f"|- ( y = B -> ( A. z e. NN0 "
         f"{q('r', 'A', 'y', 'z')} <-> A. z e. NN0 {q('r', 'A', 'B', 'z')}"
         " ) )"),
        ("ey", "imbi12d", "ey1 ey7"),
        ("i", "rspc2v", "ex ey", f"|- ( {PAB} -> ( A. x e. NN0 A. y e. NN0 "
         f"{p4('r', 'x', 'y')} -> {p4('r', 'A', 'B')} ) )"),
        ("a", "simpl1", "", f"|- ( {P4} -> A e. NN0 )"),
        ("b", "simpl2", "", f"|- ( {P4} -> B e. NN0 )"),
        ("c", "simpr", "", f"|- ( {P4} -> C e. NN0 )"),
        ("i4", "syl2anc", "a b i"),
        ("j", "syl5", "u i4"),
        ("kh", "simpl3", "", f"|- ( {P4} -> A LBeta B )"),
    ] + back("k", "A", "B") + [
        ("m", "mpdd", "k j"),
        ("ez1", "oveq2", "", f"|- ( z = C -> {ap('A', 'z')} = "
         f"{ap('A', 'C')} )"),
        ("ez2", "oveq2", "", f"|- ( z = C -> {ap('B', 'z')} = "
         f"{ap('B', 'C')} )"),
        ("ez3", "breq12d", "ez1 ez2", f"|- ( z = C -> ( "
         f"{br(ap('A', 'z'), 'r', ap('B', 'z'))} <-> "
         f"{br(ap('A', 'C'), 'r', ap('B', 'C'))} ) )"),
        ("ez4", "oveq1", "", f"|- ( z = C -> {ap('z', 'A')} = "
         f"{ap('C', 'A')} )"),
        ("ez5", "oveq1", "", f"|- ( z = C -> {ap('z', 'B')} = "
         f"{ap('C', 'B')} )"),
        ("ez6", "breq12d", "ez4 ez5", f"|- ( z = C -> ( "
         f"{br(ap('z', 'A'), 'r', ap('z', 'B'))} <-> "
         f"{br(ap('C', 'A'), 'r', ap('C', 'B'))} ) )"),
        ("ez", "anbi12d", "ez3 ez6"),
        ("n1", "rspcv", "ez", f"|- ( C e. NN0 -> ( A. z e. NN0 "
         f"{q('r', 'A', 'B', 'z')} -> {q('r', 'A', 'B', 'C')} ) )"),
        ("n", "syl", "c n1"),
        ("o", "syld", "m n"),
    ]


LC = br(ap("A", "C"), "r", ap("B", "C"))
RC = br(ap("C", "A"), "r", ap("C", "B"))

lbetaapp1 = thm(
    "lbetaapp1",
    "One step beta reduction is closed under application on the left:  "
    "if ` A ` reduces to ` B ` then ` A ` applied to ` C ` reduces to "
    "` B ` applied to ` C ` .",
    f"|- ( {P4} -> {ap('A', 'C')} LBeta {ap('B', 'C')} )",
    appsteps("simpl") + [
        ("w", "simpl", "", f"|- ( ( {LC} /\\ {RC} ) -> {LC} )"),
        ("p", "syl6", "o w"),
    ] + close(P4, ap("A", "C"), ap("B", "C"), "p"),
    dv=dvs("A", "B", "C"),
)

lbetaapp2 = thm(
    "lbetaapp2",
    "One step beta reduction is closed under application on the right:  "
    "if ` A ` reduces to ` B ` then ` C ` applied to ` A ` reduces to "
    "` C ` applied to ` B ` .",
    f"|- ( {P4} -> {ap('C', 'A')} LBeta {ap('C', 'B')} )",
    appsteps("simpr") + [
        ("w", "simpr", "", f"|- ( ( {LC} /\\ {RC} ) -> {RC} )"),
        ("p", "syl6", "o w"),
    ] + close(P4, ap("C", "A"), ap("C", "B"), "p"),
    dv=dvs("A", "B", "C"),
)


def eqb(tag, f, args):
    """Steps proving ` ( r = R -> ( f(r) <-> f(R) ) ) ` for a relation."""
    return [(tag, "breq", "", f"|- ( r = R -> ( {f('r', *args)} <-> "
             f"{f('R', *args)} ) )")]


def b2(r, a, b):
    """Returns ` a r b ` with the relation in the middle."""
    return br(a, r, b)


MIN = f"( R e. V /\\ {phi('R')} )"

lbetamin = thm(
    "lbetamin",
    "One step beta reduction is the smallest relation that satisfies the "
    "closure condition of ~ df-lbeta :  it is contained in every set "
    "relation ` R ` with the three closure properties.",
    f"|- ( {MIN} -> LBeta C_ R )",
    eqb("s1", p1, ("x", "y"))
    + eqb("s2", b2, ("x", "y"))
    + eqb("s3", b2, (lb("x"), lb("y")))
    + [("s4", "imbi12d", "s2 s3")]
    + eqb("s5", b2, (ap("x", "z"), ap("y", "z")))
    + eqb("s6", b2, (ap("z", "x"), ap("z", "y")))
    + [
        ("s7", "anbi12d", "s5 s6"),
        ("s8", "ralbidv", "s7", f"|- ( r = R -> ( A. z e. NN0 "
         f"{q('r', 'x', 'y', 'z')} <-> A. z e. NN0 {q('R', 'x', 'y', 'z')}"
         " ) )"),
        ("s9", "imbi12d", "s2 s8"),
        ("s10", "3anbi123d", "s1 s4 s9"),
        ("s11", "ralbidv", "s10", f"|- ( r = R -> ( A. y e. NN0 "
         f"{body('r')} <-> A. y e. NN0 {body('R')} ) )"),
        ("s", "ralbidv", "s11", f"|- ( r = R -> ( {phi('r')} <-> "
         f"{phi('R')} ) )"),
        ("e", "elabg", "s", f"|- ( R e. V -> ( R e. {{ r | {phi('r')} }} "
         f"<-> {phi('R')} ) )"),
        ("f", "biimpar", "e"),
        ("g", "intss1", "", f"|- ( R e. {{ r | {phi('r')} }} -> "
         f"|^| {{ r | {phi('r')} }} C_ R )"),
        ("h", "syl", "f g"),
        ("d", "df-lbeta", "", DF),
        ("k", "sseq1i", "d", f"|- ( LBeta C_ R <-> |^| {{ r | {phi('r')} }} "
         "C_ R )"),
        ("qed", "sylibr", "h k"),
    ],
    dv=dvs("R", "V"),
)

ALL = [brlbeta, lbetabeta, lbetaabs, lbetaapp1, lbetaapp2, lbetamin]
