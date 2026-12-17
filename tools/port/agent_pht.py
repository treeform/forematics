"""Homotopies, path reversal and joined points, from Mathlib.Topology."""
AUTHOR = "opus"
HBASIC = "Mathlib.Topology.Homotopy.Basic"
PATH = "Mathlib.Topology.Path"
PCONN = "Mathlib.Topology.Connected.PathConnected"

I = "( 0 [,] 1 )"
CNJ = "( II Cn J )"


def dvs(bound, classes):
    """Distinct variable lines for dummy or bound variables."""
    return [f"$d {bound} {c} $." for c in classes]


def endeq(v, val, a, b):
    """Steps for ( v = val -> ( ( ( v ` 0 ) = a /\\ ( v ` 1 ) = b ) <->
    ( ( val ` 0 ) = a /\\ ( val ` 1 ) = b ) ) ), last step named eqs."""
    return [
        ("a0", "fveq1", "", f"|- ( {v} = {val} -> ( {v} ` 0 ) = "
         f"( {val} ` 0 ) )"),
        ("b0", "eqeq1d", "a0", f"|- ( {v} = {val} -> ( ( {v} ` 0 ) = {a} "
         f"<-> ( {val} ` 0 ) = {a} ) )"),
        ("a1", "fveq1", "", f"|- ( {v} = {val} -> ( {v} ` 1 ) = "
         f"( {val} ` 1 ) )"),
        ("b1", "eqeq1d", "a1", f"|- ( {v} = {val} -> ( ( {v} ` 1 ) = {b} "
         f"<-> ( {val} ` 1 ) = {b} ) )"),
        ("eqs", "anbi12d", "b0 b1"),
    ]


def rename(old, new, a, b, cn, name):
    """Steps renaming the bound path variable of a joined statement."""
    steps = endeq(old, new, a, b)
    steps = [(f"{name}{s[0]}", s[1], " ".join(f"{name}{r}" for r in
              s[2].split()), *s[3:]) for s in steps]
    steps.append((name, "cbvrexvw", f"{name}eqs",
                  f"|- ( {joined(old, a, b, cn)} <-> "
                  f"{joined(new, a, b, cn)} )"))
    return steps


def joined(v, a, b, cn=CNJ):
    """The statement that a path ` v ` in ` cn ` joins ` a ` to ` b ` ."""
    return f"E. {v} e. {cn} ( ( {v} ` 0 ) = {a} /\\ ( {v} ` 1 ) = {b} )"


# Homotopic continuous maps.

JT = "|- ( ph -> J e. ( TopOn ` X ) )"
FC = "|- ( ph -> F e. ( J Cn K ) )"
GC = "|- ( ph -> G e. ( J Cn K ) )"
HC = "|- ( ph -> H e. ( J Cn K ) )"
FG = "( F ( J Htpy K ) G )"
GH = "( G ( J Htpy K ) H )"

G0 = "( x e. X , y e. ( 0 [,] 1 ) |-> ( F ` x ) )"
htpyidne0 = dict(
    label="htpyidne0", lean="ContinuousMap.Homotopic.refl", module=HBASIC,
    text="Every continuous function is homotopic to itself.  Compare "
    "~ htpyid .",
    hyps=[("j", JT), ("f", FC)],
    concl="|- ( ph -> ( F ( J Htpy K ) F ) =/= (/) )",
    steps=[
        ("g", "eqid", "", f"|- {G0} = {G0}"),
        ("h", "htpyid", "g j f"),
        ("qed", "ne0d", "h"),
    ],
    dvlines=["$d x y $."] + dvs("x y", "F J K X ph".split()),
)

CS = f"( ph /\\ h e. {FG} )"
MS = "( x e. X , y e. ( 0 [,] 1 ) |-> ( x h ( 1 - y ) ) )"
htpycomne0 = dict(
    label="htpycomne0", lean="ContinuousMap.Homotopic.symm", module=HBASIC,
    text="Being homotopic is a symmetric relation on continuous functions.  "
    "Compare ~ htpycom .",
    hyps=[("j", JT), ("f", FC), ("g", GC),
          ("n", f"|- ( ph -> {FG} =/= (/) )")],
    concl="|- ( ph -> ( G ( J Htpy K ) F ) =/= (/) )",
    steps=[
        ("n0", "n0", "", f"|- ( {FG} =/= (/) <-> E. h h e. {FG} )"),
        ("e", "sylib", "n n0"),
        ("j2", "adantr", "j", f"|- ( {CS} -> J e. ( TopOn ` X ) )"),
        ("f2", "adantr", "f", f"|- ( {CS} -> F e. ( J Cn K ) )"),
        ("g2", "adantr", "g", f"|- ( {CS} -> G e. ( J Cn K ) )"),
        ("hh", "simpr", "", f"|- ( {CS} -> h e. {FG} )"),
        ("m", "eqid", "", f"|- {MS} = {MS}"),
        ("c", "htpycom", "j2 f2 g2 m hh"),
        ("d", "ne0d", "c"),
        ("x", "ex", "d"),
        ("y", "exlimdv", "x", f"|- ( ph -> ( E. h h e. {FG} -> "
         "( G ( J Htpy K ) F ) =/= (/) ) )"),
        ("qed", "mpd", "e y"),
    ],
    dvlines=["$d h x y $."] + dvs("h x y", "F G J K X ph".split()),
)

C1 = f"( ph /\\ u e. {FG} )"
C2 = f"( {C1} /\\ v e. {GH} )"
NC = ("( x e. X , y e. ( 0 [,] 1 ) |-> if ( y <_ ( 1 / 2 ) , "
      "( x u ( 2 x. y ) ) , ( x v ( ( 2 x. y ) - 1 ) ) ) )")
htpyccne0 = dict(
    label="htpyccne0", lean="ContinuousMap.Homotopic.trans", module=HBASIC,
    text="Being homotopic is a transitive relation on continuous functions.  "
    "Compare ~ htpycc .",
    hyps=[("j", JT), ("f", FC), ("g", GC), ("k", HC),
          ("fg", f"|- ( ph -> {FG} =/= (/) )"),
          ("gh", f"|- ( ph -> {GH} =/= (/) )")],
    concl="|- ( ph -> ( F ( J Htpy K ) H ) =/= (/) )",
    steps=[
        ("n1", "n0", "", f"|- ( {FG} =/= (/) <-> E. u u e. {FG} )"),
        ("e1", "sylib", "fg n1"),
        ("n2", "n0", "", f"|- ( {GH} =/= (/) <-> E. v v e. {GH} )"),
        ("e2", "sylib", "gh n2"),
        ("j3", "ad2antrr", "j", f"|- ( {C2} -> J e. ( TopOn ` X ) )"),
        ("f3", "ad2antrr", "f", f"|- ( {C2} -> F e. ( J Cn K ) )"),
        ("g3", "ad2antrr", "g", f"|- ( {C2} -> G e. ( J Cn K ) )"),
        ("k3", "ad2antrr", "k", f"|- ( {C2} -> H e. ( J Cn K ) )"),
        ("uu", "simplr", "", f"|- ( {C2} -> u e. {FG} )"),
        ("vv", "simpr", "", f"|- ( {C2} -> v e. {GH} )"),
        ("nn", "eqid", "", f"|- {NC} = {NC}"),
        ("c", "htpycc", "nn j3 f3 g3 k3 uu vv"),
        ("d", "ne0d", "c"),
        ("x1", "ex", "d"),
        ("y1", "exlimdv", "x1", f"|- ( {C1} -> ( E. v v e. {GH} -> "
         "( F ( J Htpy K ) H ) =/= (/) ) )"),
        ("e2a", "adantr", "e2", f"|- ( {C1} -> E. v v e. {GH} )"),
        ("z1", "mpd", "e2a y1"),
        ("x2", "ex", "z1"),
        ("y2", "exlimdv", "x2", f"|- ( ph -> ( E. u u e. {FG} -> "
         "( F ( J Htpy K ) H ) =/= (/) ) )"),
        ("qed", "mpd", "e1 y2"),
    ],
    dvlines=["$d u v x y $."] + dvs("u v x y", "F G H J K X ph".split()),
)

PQ = "( P ( K Htpy L ) Q )"
D1 = f"( ph /\\ h e. {FG} )"
D2 = f"( ph /\\ h e. {PQ} )"
PFG = "( ( P o. F ) ( J Htpy L ) ( P o. G ) )"
PGQ = "( ( P o. G ) ( J Htpy L ) ( Q o. G ) )"
NG = "( x e. X , y e. ( 0 [,] 1 ) |-> ( ( G ` x ) h y ) )"
htpycone0 = dict(
    label="htpycone0", lean="ContinuousMap.Homotopic.comp", module=HBASIC,
    text="Composition of continuous functions respects homotopy: if ` F ` "
    "is homotopic to ` G ` and ` P ` to ` Q ` , then ` ( P o. F ) ` is "
    "homotopic to ` ( Q o. G ) ` .  Compare ~ htpyco1 and ~ htpyco2 .",
    hyps=[("j", JT), ("f", FC), ("g", GC),
          ("p", "|- ( ph -> P e. ( K Cn L ) )"),
          ("q", "|- ( ph -> Q e. ( K Cn L ) )"),
          ("fg", f"|- ( ph -> {FG} =/= (/) )"),
          ("pq", f"|- ( ph -> {PQ} =/= (/) )")],
    concl="|- ( ph -> ( ( P o. F ) ( J Htpy L ) ( Q o. G ) ) =/= (/) )",
    steps=[
        ("n1", "n0", "", f"|- ( {FG} =/= (/) <-> E. h h e. {FG} )"),
        ("e1", "sylib", "fg n1"),
        ("f2", "adantr", "f", f"|- ( {D1} -> F e. ( J Cn K ) )"),
        ("g2", "adantr", "g", f"|- ( {D1} -> G e. ( J Cn K ) )"),
        ("p2", "adantr", "p", f"|- ( {D1} -> P e. ( K Cn L ) )"),
        ("h2", "simpr", "", f"|- ( {D1} -> h e. {FG} )"),
        ("c1", "htpyco2", "f2 g2 p2 h2"),
        ("d1", "ne0d", "c1"),
        ("x1", "ex", "d1"),
        ("y1", "exlimdv", "x1", f"|- ( ph -> ( E. h h e. {FG} -> "
         f"{PFG} =/= (/) ) )"),
        ("a", "mpd", "e1 y1"),
        ("n2", "n0", "", f"|- ( {PQ} =/= (/) <-> E. h h e. {PQ} )"),
        ("e2", "sylib", "pq n2"),
        ("nn", "eqid", "", f"|- {NG} = {NG}"),
        ("j4", "adantr", "j", f"|- ( {D2} -> J e. ( TopOn ` X ) )"),
        ("g4", "adantr", "g", f"|- ( {D2} -> G e. ( J Cn K ) )"),
        ("p4", "adantr", "p", f"|- ( {D2} -> P e. ( K Cn L ) )"),
        ("q4", "adantr", "q", f"|- ( {D2} -> Q e. ( K Cn L ) )"),
        ("h4", "simpr", "", f"|- ( {D2} -> h e. {PQ} )"),
        ("c2", "htpyco1", "nn j4 g4 p4 q4 h4"),
        ("d2", "ne0d", "c2"),
        ("x2", "ex", "d2"),
        ("y2", "exlimdv", "x2", f"|- ( ph -> ( E. h h e. {PQ} -> "
         f"{PGQ} =/= (/) ) )"),
        ("b", "mpd", "e2 y2"),
        ("pfc", "cnco", "", "|- ( ( F e. ( J Cn K ) /\\ P e. ( K Cn L ) ) "
         "-> ( P o. F ) e. ( J Cn L ) )"),
        ("pf", "syl2anc", "f p pfc"),
        ("pgc", "cnco", "", "|- ( ( G e. ( J Cn K ) /\\ P e. ( K Cn L ) ) "
         "-> ( P o. G ) e. ( J Cn L ) )"),
        ("pg", "syl2anc", "g p pgc"),
        ("qgc", "cnco", "", "|- ( ( G e. ( J Cn K ) /\\ Q e. ( K Cn L ) ) "
         "-> ( Q o. G ) e. ( J Cn L ) )"),
        ("qg", "syl2anc", "g q qgc"),
        ("qed", "htpyccne0", "j pf pg qg a b"),
    ],
    dvlines=["$d h x y $."] + dvs("h x y",
                                  "F G J K L P Q X ph".split()),
)

# Points joined by a path.

HA = "( J e. ( TopOn ` X ) /\\ A e. X )"
PA = "( ( 0 [,] 1 ) X. { A } )"
pthjoinid = dict(
    label="pthjoinid", lean="Joined.refl", module=PCONN,
    text="Every point of a topological space is joined to itself by a "
    "path.  Compare ~ pcoptcl .",
    hyps=[],
    concl=f"|- ( {HA} -> {joined('f', 'A', 'A')} )",
    steps=[
        ("eq", "eqid", "", f"|- {PA} = {PA}"),
        ("p", "pcoptcl", "eq", f"|- ( {HA} -> ( {PA} e. {CNJ} /\\ "
         f"( {PA} ` 0 ) = A /\\ ( {PA} ` 1 ) = A ) )"),
        ("an", "3anass", "", f"|- ( ( {PA} e. {CNJ} /\\ ( {PA} ` 0 ) = A "
         f"/\\ ( {PA} ` 1 ) = A ) <-> ( {PA} e. {CNJ} /\\ "
         f"( ( {PA} ` 0 ) = A /\\ ( {PA} ` 1 ) = A ) ) )"),
        ("c", "sylib", "p an"),
    ] + endeq("f", PA, "A", "A") + [
        ("r", "rspcev", "eqs", f"|- ( ( {PA} e. {CNJ} /\\ "
         f"( ( {PA} ` 0 ) = A /\\ ( {PA} ` 1 ) = A ) ) -> "
         f"{joined('f', 'A', 'A')} )"),
        ("qed", "syl", "c r"),
    ],
    dvlines=["$d f A $.", "$d f J $."],
)

RV = "( x e. ( 0 [,] 1 ) |-> ( f ` ( 1 - x ) ) )"
CT = f"( f e. {CNJ} /\\ ( ( f ` 0 ) = A /\\ ( f ` 1 ) = B ) )"
pthjoincom = dict(
    label="pthjoincom", lean="Joined.symm", module=PCONN,
    text="Being joined by a path is a symmetric relation.  Compare "
    "~ pcorevcl .",
    hyps=[],
    concl=f"|- ( {joined('f', 'A', 'B')} -> {joined('f', 'B', 'A')} )",
    steps=[
        ("m", "eqid", "", f"|- {RV} = {RV}"),
        ("pc", "pcorevcl", "m", f"|- ( f e. {CNJ} -> ( {RV} e. {CNJ} /\\ "
         f"( {RV} ` 0 ) = ( f ` 1 ) /\\ ( {RV} ` 1 ) = ( f ` 0 ) ) )"),
        ("pa", "adantr", "pc", f"|- ( {CT} -> ( {RV} e. {CNJ} /\\ "
         f"( {RV} ` 0 ) = ( f ` 1 ) /\\ ( {RV} ` 1 ) = ( f ` 0 ) ) )"),
        ("r1", "simp1d", "pa"),
        ("r2", "simp2d", "pa"),
        ("r3", "simp3d", "pa"),
        ("h0", "simprl", "", f"|- ( {CT} -> ( f ` 0 ) = A )"),
        ("h1", "simprr", "", f"|- ( {CT} -> ( f ` 1 ) = B )"),
        ("e0", "eqtrd", "r2 h1"),
        ("e1", "eqtrd", "r3 h0"),
        ("an", "jca", "e0 e1"),
    ] + endeq("g", RV, "B", "A") + [
        ("sp", "rspcev", "eqs", f"|- ( ( {RV} e. {CNJ} /\\ "
         f"( ( {RV} ` 0 ) = B /\\ ( {RV} ` 1 ) = A ) ) -> "
         f"{joined('g', 'B', 'A')} )"),
        ("s", "syl2anc", "r1 an sp"),
        ("rl", "rexlimiva", "s"),
    ] + rename("g", "f", "B", "A", CNJ, "cb") + [
        ("qed", "sylib", "rl cb"),
    ],
    dvlines=["$d f g x $."] + dvs("f g x", "A B J".split()),
)

PFG2 = "( f ( *p ` J ) g )"
CF = ("( ( f e. ( II Cn J ) /\\ g e. ( II Cn J ) ) /\\ "
      "( ( ( f ` 0 ) = A /\\ ( f ` 1 ) = B ) /\\ "
      "( ( g ` 0 ) = B /\\ ( g ` 1 ) = C ) ) )")
pthjointr = dict(
    label="pthjointr", lean="Joined.trans", module=PCONN,
    text="Being joined by a path is a transitive relation.  Compare "
    "~ pcocn , ~ pco0 and ~ pco1 .",
    hyps=[],
    concl=f"|- ( ( {joined('f', 'A', 'B')} /\\ {joined('f', 'B', 'C')} ) "
    f"-> {joined('f', 'A', 'C')} )",
    steps=[
        ("fc", "simpll", "", f"|- ( {CF} -> f e. {CNJ} )"),
        ("gc", "simplr", "", f"|- ( {CF} -> g e. {CNJ} )"),
        ("fa", "simprll", "", f"|- ( {CF} -> ( f ` 0 ) = A )"),
        ("fb", "simprlr", "", f"|- ( {CF} -> ( f ` 1 ) = B )"),
        ("gb", "simprrl", "", f"|- ( {CF} -> ( g ` 0 ) = B )"),
        ("gcc", "simprrr", "", f"|- ( {CF} -> ( g ` 1 ) = C )"),
        ("m", "eqtr4d", "fb gb"),
        ("pc", "pcocn", "fc gc m"),
        ("p0", "pco0", "fc gc"),
        ("q0", "eqtrd", "p0 fa"),
        ("p1", "pco1", "fc gc"),
        ("q1", "eqtrd", "p1 gcc"),
        ("an", "jca", "q0 q1"),
    ] + endeq("h", PFG2, "A", "C") + [
        ("sp", "rspcev", "eqs", f"|- ( ( {PFG2} e. {CNJ} /\\ "
         f"( ( {PFG2} ` 0 ) = A /\\ ( {PFG2} ` 1 ) = C ) ) -> "
         f"{joined('h', 'A', 'C')} )"),
        ("s", "syl2anc", "pc an sp"),
        ("se", "ex", "s"),
        ("rv", "rexlimivv", "se"),
        ("re", "reeanv", "", f"|- ( E. f e. {CNJ} E. g e. {CNJ} "
         "( ( ( f ` 0 ) = A /\\ ( f ` 1 ) = B ) /\\ "
         "( ( g ` 0 ) = B /\\ ( g ` 1 ) = C ) ) <-> "
         f"( {joined('f', 'A', 'B')} /\\ {joined('g', 'B', 'C')} ) )"),
        ("t", "sylbir", "re rv"),
    ] + rename("f", "g", "B", "C", CNJ, "ca") + [
        ("cab", "anbi2i", "ca", f"|- ( ( {joined('f', 'A', 'B')} /\\ "
         f"{joined('f', 'B', 'C')} ) <-> ( {joined('f', 'A', 'B')} /\\ "
         f"{joined('g', 'B', 'C')} ) )"),
        ("u", "sylbi", "cab t"),
    ] + rename("h", "f", "A", "C", CNJ, "cb") + [
        ("qed", "sylib", "u cb"),
    ],
    dvlines=["$d f g h $."] + dvs("f g h", "A B C J".split()),
)

CK = "( II Cn K )"
FA = "( F ` A )"
FB = "( F ` B )"
CO = "( F o. f )"
Q0 = f"( F e. ( J Cn K ) /\\ f e. {CNJ} )"
QC = f"( {Q0} /\\ ( ( f ` 0 ) = A /\\ ( f ` 1 ) = B ) )"
pthjoinco = dict(
    label="pthjoinco", lean="Joined.map", module=PCONN,
    text="The image of two points joined by a path under a continuous "
    "function is joined by a path.  Compare ~ cnco .",
    hyps=[],
    concl=f"|- ( F e. ( J Cn K ) -> ( {joined('f', 'A', 'B')} -> "
    f"{joined('f', FA, FB, CK)} ) )",
    steps=[
        ("cc", "cnco", "", f"|- ( ( f e. {CNJ} /\\ F e. ( J Cn K ) ) -> "
         f"{CO} e. {CK} )"),
        ("fc", "simplr", "", f"|- ( {QC} -> f e. {CNJ} )"),
        ("kc", "simpll", "", f"|- ( {QC} -> F e. ( J Cn K ) )"),
        ("co", "syl2anc", "fc kc cc"),
        ("ii", "iiuni", ""),
        ("uj", "eqid", "", "|- U. J = U. J"),
        ("cf", "cnf", "ii uj", f"|- ( f e. {CNJ} -> f : {I} --> U. J )"),
        ("ff", "syl", "fc cf"),
        ("z", "0elunit", ""),
        ("za", "a1i", "z", f"|- ( {QC} -> 0 e. {I} )"),
        ("v0", "fvco3", "", f"|- ( ( f : {I} --> U. J /\\ 0 e. {I} ) -> "
         f"( {CO} ` 0 ) = ( F ` ( f ` 0 ) ) )"),
        ("w0", "syl2anc", "ff za v0"),
        ("h0", "simprl", "", f"|- ( {QC} -> ( f ` 0 ) = A )"),
        ("g0", "fveq2d", "h0", f"|- ( {QC} -> ( F ` ( f ` 0 ) ) = {FA} )"),
        ("q0", "eqtrd", "w0 g0"),
        ("o", "1elunit", ""),
        ("oa", "a1i", "o", f"|- ( {QC} -> 1 e. {I} )"),
        ("v1", "fvco3", "", f"|- ( ( f : {I} --> U. J /\\ 1 e. {I} ) -> "
         f"( {CO} ` 1 ) = ( F ` ( f ` 1 ) ) )"),
        ("w1", "syl2anc", "ff oa v1"),
        ("h1", "simprr", "", f"|- ( {QC} -> ( f ` 1 ) = B )"),
        ("g1", "fveq2d", "h1", f"|- ( {QC} -> ( F ` ( f ` 1 ) ) = {FB} )"),
        ("q1", "eqtrd", "w1 g1"),
        ("an", "jca", "q0 q1"),
    ] + endeq("g", CO, FA, FB) + [
        ("sp", "rspcev", "eqs", f"|- ( ( {CO} e. {CK} /\\ "
         f"( ( {CO} ` 0 ) = {FA} /\\ ( {CO} ` 1 ) = {FB} ) ) -> "
         f"{joined('g', FA, FB, CK)} )"),
        ("s", "syl2anc", "co an sp"),
        ("se", "ex", "s"),
        ("rl", "rexlimdva", "se"),
    ] + rename("g", "f", FA, FB, CK, "cb") + [
        ("qed", "imbitrdi", "rl cb"),
    ],
    dvlines=["$d f g $."] + dvs("f g", "A B F J K".split()),
)

# Reversal of paths.

GR = "|- G = ( x e. ( 0 [,] 1 ) |-> ( F ` ( 1 - x ) ) )"
YI = "y e. ( 0 [,] 1 )"


def revval(g):
    """Steps proving ( y e. I -> ( G ` ( 1 - y ) ) = ( F ` y ) ), named e2,
    from the hypothesis named g."""
    return [
        ("o1", "oveq2", "", "|- ( x = ( 1 - y ) -> ( 1 - x ) = "
         "( 1 - ( 1 - y ) ) )"),
        ("o2", "fveq2d", "o1", "|- ( x = ( 1 - y ) -> ( F ` ( 1 - x ) ) = "
         "( F ` ( 1 - ( 1 - y ) ) ) )"),
        ("fx", "fvex", "", "|- ( F ` ( 1 - ( 1 - y ) ) ) e. _V"),
        ("ev", "fvmpt", f"o2 {g} fx"),
        ("ir", "iirev", "", f"|- ( {YI} -> ( 1 - y ) e. {I} )"),
        ("e1", "syl", "ir ev"),
        ("yc", "elunitcn", "", f"|- ( {YI} -> y e. CC )"),
        ("one", "ax-1cn", ""),
        ("nc", "nncan", "", "|- ( ( 1 e. CC /\\ y e. CC ) -> "
         "( 1 - ( 1 - y ) ) = y )"),
        ("n1", "mpan", "one nc"),
        ("n2", "syl", "yc n1"),
        ("n3", "fveq2d", "n2", f"|- ( {YI} -> ( F ` ( 1 - ( 1 - y ) ) ) = "
         "( F ` y ) )"),
        ("e2", "eqtrd", "e1 n3"),
    ]


FNSTEPS = [
    ("ii", "iiuni", ""),
    ("uj", "eqid", "", "|- U. J = U. J"),
    ("cf", "cnf", "ii uj", f"|- ( F e. {CNJ} -> F : {I} --> U. J )"),
    ("fnf", "ffn", "", f"|- ( F : {I} --> U. J -> F Fn {I} )"),
    ("fnn", "syl", "cf fnf"),
]

FY = "( y e. ( 0 [,] 1 ) |-> ( F ` y ) )"
pcorevrev = dict(
    label="pcorevrev", lean="Path.symm__symm", module=PATH,
    text="Reversing a path twice gives back the original path.  Compare "
    "~ pcorevcl .",
    hyps=[("g", GR), ("h", "|- H = ( y e. ( 0 [,] 1 ) |-> "
                      "( G ` ( 1 - y ) ) )")],
    concl=f"|- ( F e. {CNJ} -> H = F )",
    steps=revval("g") + [
        ("mp", "mpteq2ia", "e2"),
        ("hm", "eqtri", "h mp"),
    ] + FNSTEPS + [
        ("d", "dffn5", "", f"|- ( F Fn {I} <-> F = {FY} )"),
        ("fd", "sylib", "fnn d"),
        ("qed", "eqtr4id", "hm fd"),
    ],
    dvlines=["$d x y F $."],
)

PY = "( ( 0 [,] 1 ) X. { Y } )"
CY = f"( Y e. V /\\ x e. {I} )"
pcorevpt = dict(
    label="pcorevpt", lean="Path.refl__symm", module=PATH,
    text="The reverse of a constant path is the same constant path.  "
    "Compare ~ pcoptcl .",
    hyps=[("p", f"|- P = {PY}"),
          ("g", "|- G = ( x e. ( 0 [,] 1 ) |-> ( P ` ( 1 - x ) ) )")],
    concl="|- ( Y e. V -> G = P )",
    steps=[
        ("yv", "simpl", "", f"|- ( {CY} -> Y e. V )"),
        ("xi", "simpr", "", f"|- ( {CY} -> x e. {I} )"),
        ("ir", "iirev", "", f"|- ( x e. {I} -> ( 1 - x ) e. {I} )"),
        ("xr", "syl", "xi ir"),
        ("fc", "fvconst2g", "", f"|- ( ( Y e. V /\\ ( 1 - x ) e. {I} ) -> "
         f"( {PY} ` ( 1 - x ) ) = Y )"),
        ("f1", "syl2anc", "yv xr fc"),
        ("pe", "fveq1", "", f"|- ( P = {PY} -> ( P ` ( 1 - x ) ) = "
         f"( {PY} ` ( 1 - x ) ) )"),
        ("pp", "ax-mp", "p pe"),
        ("f2", "eqtrid", "pp f1"),
        ("m", "mpteq2dva", "f2"),
        ("gm", "eqtrid", "g m"),
        ("fcm", "fconstmpt", "", f"|- {PY} = ( x e. {I} |-> Y )"),
        ("pm", "eqtri", "p fcm"),
        ("qed", "eqtr4di", "gm pm"),
    ],
    dvlines=["$d x Y $.", "$d x V $."],
)

CR = f"( F e. {CNJ} /\\ x e. {I} )"
pcorevrn = dict(
    label="pcorevrn", lean="Path.symm__range", module=PATH,
    text="A path and its reverse have the same range.  Compare "
    "~ pcorevcl .",
    hyps=[("g", GR)],
    concl=f"|- ( F e. {CNJ} -> ran G = ran F )",
    steps=FNSTEPS + [
        ("fa", "adantr", "fnn", f"|- ( {CR} -> F Fn {I} )"),
        ("xi", "simpr", "", f"|- ( {CR} -> x e. {I} )"),
        ("irx", "iirev", "", f"|- ( x e. {I} -> ( 1 - x ) e. {I} )"),
        ("xr", "syl", "xi irx"),
        ("fe", "fnfvelrn", "", f"|- ( ( F Fn {I} /\\ ( 1 - x ) e. {I} ) -> "
         "( F ` ( 1 - x ) ) e. ran F )"),
        ("a1", "syl2anc", "fa xr fe"),
        ("ra", "ralrimiva", "a1"),
        ("rs", "rnmptss", "g", f"|- ( A. x e. {I} ( F ` ( 1 - x ) ) e. "
         "ran F -> ran G C_ ran F )"),
        ("sa", "syl", "ra rs"),
        ("fvx", "fvex", "", "|- ( F ` ( 1 - x ) ) e. _V"),
        ("gfn", "fnmpti", "fvx g"),
    ] + revval("g") + [
        ("gr", "fnfvelrn", "", f"|- ( ( G Fn {I} /\\ ( 1 - y ) e. {I} ) -> "
         "( G ` ( 1 - y ) ) e. ran G )"),
        ("gr1", "mpan", "gfn gr"),
        ("gy", "syl", "ir gr1"),
        ("fy", "eqeltrrd", "e2 gy"),
        ("rg", "rgen", "fy"),
        ("fs", "fnfvrnss", "", f"|- ( ( F Fn {I} /\\ A. y e. {I} "
         "( F ` y ) e. ran G ) -> ran F C_ ran G )"),
        ("sb1", "mpan2", "rg fs"),
        ("sb", "syl", "fnn sb1"),
        ("qed", "eqssd", "sa sb"),
    ],
    dvlines=["$d x y F $.", "$d x J $.", "$d y G $."],
)

H0 = f"( F e. {CNJ} /\\ H e. ( J Cn K ) )"
HX = f"( {H0} /\\ x e. {I} )"
RX = "( F ` ( 1 - x ) )"
pcorevco = dict(
    label="pcorevco", lean="Path.map__symm", module=PATH,
    text="The image of the reverse of a path under a continuous function "
    "is the reverse of the image of the path.  Compare ~ copco .",
    hyps=[("g", GR),
          ("m", "|- M = ( x e. ( 0 [,] 1 ) |-> ( ( H o. F ) ` "
           "( 1 - x ) ) )")],
    concl=f"|- ( {H0} -> ( H o. G ) = M )",
    steps=[
        ("ii", "iiuni", ""),
        ("uj", "eqid", "", "|- U. J = U. J"),
        ("uk", "eqid", "", "|- U. K = U. K"),
        ("cf", "cnf", "ii uj", f"|- ( F e. {CNJ} -> F : {I} --> U. J )"),
        ("fs", "simpll", "", f"|- ( {HX} -> F e. {CNJ} )"),
        ("ff", "syl", "fs cf"),
        ("xi", "simpr", "", f"|- ( {HX} -> x e. {I} )"),
        ("ir", "iirev", "", f"|- ( x e. {I} -> ( 1 - x ) e. {I} )"),
        ("xr", "syl", "xi ir"),
        ("fe", "ffvelcdm", "", f"|- ( ( F : {I} --> U. J /\\ ( 1 - x ) e. "
         f"{I} ) -> {RX} e. U. J )"),
        ("re", "syl2anc", "ff xr fe"),
        ("ga", "a1i", "g", f"|- ( {H0} -> G = ( x e. {I} |-> {RX} ) )"),
        ("ch", "cnf", "uj uk", "|- ( H e. ( J Cn K ) -> "
         "H : U. J --> U. K )"),
        ("hf", "ffn", "", "|- ( H : U. J --> U. K -> H Fn U. J )"),
        ("hn", "syl", "ch hf"),
        ("d", "dffn5", "", "|- ( H Fn U. J <-> H = "
         "( y e. U. J |-> ( H ` y ) ) )"),
        ("hd", "sylib", "hn d"),
        ("hd2", "adantl", "hd", f"|- ( {H0} -> H = "
         "( y e. U. J |-> ( H ` y ) ) )"),
        ("fv", "fveq2", "", f"|- ( y = {RX} -> ( H ` y ) = ( H ` {RX} ) )"),
        ("co", "fmptco", "re ga hd2 fv"),
        ("v3", "fvco3", "", f"|- ( ( F : {I} --> U. J /\\ ( 1 - x ) e. "
         f"{I} ) -> ( ( H o. F ) ` ( 1 - x ) ) = ( H ` {RX} ) )"),
        ("w3", "syl2anc", "ff xr v3"),
        ("mq", "mpteq2dva", "w3"),
        ("mt", "eqtrid", "m mq"),
        ("qed", "eqtr4d", "co mt"),
    ],
    dvlines=["$d x y F $.", "$d x y H $.", "$d x y J $.", "$d x K $."],
)

PH = "( J e. ( TopOn ` X ) /\\ Y e. X )"
CX = f"( {PH} /\\ x e. {I} )"
E1 = f"( {CX} /\\ x <_ ( 1 / 2 ) )"
E2 = f"( {CX} /\\ -. x <_ ( 1 / 2 ) )"
T1 = "( 2 x. x )"
T2 = "( ( 2 x. x ) - 1 )"
IFP = f"if ( x <_ ( 1 / 2 ) , ( P ` {T1} ) , ( P ` {T2} ) )"
pcoptpt = dict(
    label="pcoptpt", lean="Path.refl__trans__refl", module=PATH,
    text="The concatenation of a constant path with itself is the same "
    "constant path.  Compare ~ pcopt .",
    hyps=[("p", f"|- P = {PY}")],
    concl=f"|- ( {PH} -> ( P ( *p ` J ) P ) = P )",
    steps=[
        ("pt", "pcoptcl", "p", f"|- ( {PH} -> ( P e. {CNJ} /\\ "
         "( P ` 0 ) = Y /\\ ( P ` 1 ) = Y ) )"),
        ("pc", "simp1d", "pt"),
        ("pv", "pcoval", "pc pc", f"|- ( {PH} -> ( P ( *p ` J ) P ) = "
         f"( x e. {I} |-> {IFP} ) )"),
        ("y1", "simpllr", "", f"|- ( {E1} -> Y e. X )"),
        ("x1", "simplr", "", f"|- ( {E1} -> x e. {I} )"),
        ("l1", "simpr", "", f"|- ( {E1} -> x <_ ( 1 / 2 ) )"),
        ("xa", "jca", "x1 l1"),
        ("eb", "elii1", "", f"|- ( x e. ( 0 [,] ( 1 / 2 ) ) <-> "
         f"( x e. {I} /\\ x <_ ( 1 / 2 ) ) )"),
        ("ebi", "biimpri", "eb"),
        ("xh", "syl", "xa ebi"),
        ("hf1", "iihalf1", "", f"|- ( x e. ( 0 [,] ( 1 / 2 ) ) -> "
         f"{T1} e. {I} )"),
        ("t1", "syl", "xh hf1"),
        ("fc1", "fvconst2g", "", f"|- ( ( Y e. X /\\ {T1} e. {I} ) -> "
         f"( {PY} ` {T1} ) = Y )"),
        ("v1", "syl2anc", "y1 t1 fc1"),
        ("pe1", "fveq1", "", f"|- ( P = {PY} -> ( P ` {T1} ) = "
         f"( {PY} ` {T1} ) )"),
        ("pp1", "ax-mp", "p pe1"),
        ("w1", "eqtrid", "pp1 v1"),
        ("i1", "ifeq1da", "w1", f"|- ( {CX} -> {IFP} = "
         f"if ( x <_ ( 1 / 2 ) , Y , ( P ` {T2} ) ) )"),
        ("y2", "simpllr", "", f"|- ( {E2} -> Y e. X )"),
        ("x2", "simplr", "", f"|- ( {E2} -> x e. {I} )"),
        ("l2", "simpr", "", f"|- ( {E2} -> -. x <_ ( 1 / 2 ) )"),
        ("xb", "jca", "x2 l2"),
        ("e2b", "elii2", "", f"|- ( ( x e. {I} /\\ -. x <_ ( 1 / 2 ) ) -> "
         "x e. ( ( 1 / 2 ) [,] 1 ) )"),
        ("xh2", "syl", "xb e2b"),
        ("hf2", "iihalf2", "", f"|- ( x e. ( ( 1 / 2 ) [,] 1 ) -> "
         f"{T2} e. {I} )"),
        ("t2", "syl", "xh2 hf2"),
        ("fc2", "fvconst2g", "", f"|- ( ( Y e. X /\\ {T2} e. {I} ) -> "
         f"( {PY} ` {T2} ) = Y )"),
        ("v2", "syl2anc", "y2 t2 fc2"),
        ("pe2", "fveq1", "", f"|- ( P = {PY} -> ( P ` {T2} ) = "
         f"( {PY} ` {T2} ) )"),
        ("pp2", "ax-mp", "p pe2"),
        ("w2", "eqtrid", "pp2 v2"),
        ("i2", "ifeq2da", "w2", f"|- ( {CX} -> if ( x <_ ( 1 / 2 ) , Y , "
         f"( P ` {T2} ) ) = if ( x <_ ( 1 / 2 ) , Y , Y ) )"),
        ("i3", "eqtrd", "i1 i2"),
        ("ifi", "ifid", "", "|- if ( x <_ ( 1 / 2 ) , Y , Y ) = Y"),
        ("i4", "eqtrdi", "i3 ifi"),
        ("mp", "mpteq2dva", "i4"),
        ("e", "eqtrd", "pv mp"),
        ("fcm", "fconstmpt", "", f"|- {PY} = ( x e. {I} |-> Y )"),
        ("pm", "eqtri", "p fcm"),
        ("qed", "eqtr4di", "e pm"),
    ],
    dvlines=dvs("x", "J P X Y".split()),
)

ALL = [
    htpyidne0, htpycomne0, htpyccne0, htpycone0,
    pthjoinid, pthjoincom, pthjointr, pthjoinco,
    pcorevrev, pcorevpt, pcorevrn, pcorevco, pcoptpt,
]
