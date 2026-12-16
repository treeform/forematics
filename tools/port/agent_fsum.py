"""Finite sums of complex numbers ` sum_ k e. A B `, from Mathlib's
Finset.sum lemmas (Algebra.BigOperators and Algebra.Order.BigOperators).
The generators taking an ` op ` argument are shared with agent_fprod.py."""
AUTHOR = "opus"
GBASIC = "Mathlib.Algebra.BigOperators.Group.Finset.Basic"
GPIECE = "Mathlib.Algebra.BigOperators.Group.Finset.Piecewise"
RFIN = "Mathlib.Algebra.BigOperators.Ring.Finset"
OGFIN = "Mathlib.Algebra.Order.BigOperators.Group.Finset"
ORFIN = "Mathlib.Algebra.Order.BigOperators.Ring.Finset"

AND = "/\\"
OR = "\\/"
KA = f"( ph {AND} k e. A )"
DV = ["$d k A $.", "$d k ph $."]
HA = ("a", "|- ( ph -> A e. Fin )")
HB = ("b", f"|- ( {KA} -> B e. CC )")
HBR = ("b", f"|- ( {KA} -> B e. RR )")
HCR = ("c", f"|- ( {KA} -> C e. RR )")
R = "{ x e. A | ps }"
RN = "{ x e. A | -. ps }"
HP = ("p", "|- ( x = k -> ( ps <-> ch ) )")
DVX = DV + ["$d x k $.", "$d x A $.", "$d k ps $."]
DVR = DVX + ["$d x ch $."]

SUM = dict(
    S="sum_", Z="0", op="+", eq2dv="sumeq2dv", z="sumz", ss="fsumss",
    sn="sumsn", split="fsumsplit", cl="fsumcl", eq1i="sumeq1i",
    op32="add32d", ass="addassd", zcnd="0cnd", pre="fsum", word="sum",
)
PROD = dict(
    S="prod_", Z="1", op="x.", eq2dv="prodeq2dv", z="prod1", ss="fprodss",
    sn="prodsn", split="fprodsplit", cl="fprodcl", eq1i="prodeq1i",
    op32="mul32d", ass="mulassd", zcnd="1cnd", pre="fprod", word="product",
)


def sg(o, A, B):
    """The sum or product of ` B ` over ` A ` with bound variable ` k `."""
    return f"{o['S']} k e. {A} {B}"


def zsteps(o, tag, ante, A, fin):
    """Steps from ` ( ante -> A e. Fin ) ` (step fin) to the value of the
    empty-term sum or product over ` A `, ending in step tag."""
    Z = o["Z"]
    dom = f"( A C_ ( ZZ>= ` 0 ) {OR} A e. Fin )".replace(" A ", f" {A} ")
    return [
        (tag + "o", "olcd", fin, f"|- ( {ante} -> {dom} )"),
        (tag + "i", o["z"], "", f"|- ( {dom} -> {sg(o, A, Z)} = {Z} )"),
        (tag, "syl", f"{tag}o {tag}i"),
    ]


def eqz(o, label, lean, module, text):
    """Every term is neutral, so the sum or product is neutral."""
    Z = o["Z"]
    return dict(
        label=label, lean=lean, module=module, text=text, dvlines=DV,
        hyps=[HA, ("z", f"|- ( {KA} -> B = {Z} )")],
        concl=f"|- ( ph -> {sg(o, 'A', 'B')} = {Z} )",
        steps=[
            ("s", o["eq2dv"], "z",
             f"|- ( ph -> {sg(o, 'A', 'B')} = {sg(o, 'A', Z)} )"),
        ] + zsteps(o, "t", "ph", "A", "a") + [("qed", "eqtrd", "s t")],
    )


def point(o, label, lean, module, text):
    """Only the term at ` M ` can differ from the neutral element."""
    Z = o["Z"]
    D = "( A \\ { M } )"
    return dict(
        label=label, lean=lean, module=module, text=text,
        dvlines=DV + ["$d k M $.", "$d k C $."],
        hyps=[HA, HB, ("m", "|- ( ph -> M e. A )"),
              ("z", f"|- ( ( ph {AND} k e. {D} ) -> B = {Z} )"),
              ("e", "|- ( k = M -> B = C )")],
        concl=f"|- ( ph -> {sg(o, 'A', 'B')} = C )",
        steps=[
            ("ss", "snssd", "m", "|- ( ph -> { M } C_ A )"),
            ("ka", "sselda", "ss", f"|- ( ( ph {AND} k e. {{ M }} ) -> k e. A )"),
            ("bs", "syldan", "ka b"),
            ("fs", o["ss"], "ss bs z a",
             f"|- ( ph -> {sg(o, '{ M }', 'B')} = {sg(o, 'A', 'B')} )"),
            ("r", "ralrimiva", "b", "|- ( ph -> A. k e. A B e. CC )"),
            ("eb", "eleq1d", "e",
             "|- ( k = M -> ( B e. CC <-> C e. CC ) )"),
            ("cc", "rspcdva", "eb r m", "|- ( ph -> C e. CC )"),
            ("sn", o["sn"], "e",
             f"|- ( ( M e. A {AND} C e. CC ) -> {sg(o, '{ M }', 'B')} = C )"),
            ("s2", "syl2anc", "m cc sn"),
            ("qed", "eqtr3d", "fs s2"),
        ],
    )


def ifeq(o, label, lean, module, text, pt, ez):
    """Sum or product of a term cut down to the single index ` M `."""
    Z = o["Z"]
    I = f"if ( k = M , B , {Z} )"
    T = f"if ( M e. A , C , {Z} )"
    A1 = f"( ph {AND} M e. A )"
    A2 = f"( ph {AND} -. M e. A )"
    D = "( A \\ { M } )"
    return dict(
        label=label, lean=lean, module=module, text=text,
        dvlines=DV + ["$d k M $.", "$d k C $."],
        hyps=[HA, HB, ("e", "|- ( k = M -> B = C )")],
        concl=f"|- ( ph -> {sg(o, 'A', I)} = {T} )",
        steps=[
            ("a1", "adantr", "a", f"|- ( {A1} -> A e. Fin )"),
            ("b1", "adantlr", "b", f"|- ( ( {A1} {AND} k e. A ) -> B e. CC )"),
            ("z1", o["zcnd"], "",
             f"|- ( ( {A1} {AND} k e. A ) -> {Z} e. CC )"),
            ("i1", "ifcld", "b1 z1",
             f"|- ( ( {A1} {AND} k e. A ) -> {I} e. CC )"),
            ("m1", "simpr", "", f"|- ( {A1} -> M e. A )"),
            ("nd", "eldifsni", "", f"|- ( k e. {D} -> k =/= M )"),
            ("nd2", "adantl", "nd",
             f"|- ( ( {A1} {AND} k e. {D} ) -> k =/= M )"),
            ("nd3", "neneqd", "nd2"),
            ("zz", "iffalsed", "nd3",
             f"|- ( ( {A1} {AND} k e. {D} ) -> {I} = {Z} )"),
            ("it", "iftrue", "", f"|- ( k = M -> {I} = B )"),
            ("ie", "eqtrd", "it e"),
            ("c1", pt, "a1 i1 m1 zz ie",
             f"|- ( {A1} -> {sg(o, 'A', I)} = C )"),
            ("t1", "iftrue", "", f"|- ( M e. A -> {T} = C )"),
            ("t2", "adantl", "t1", f"|- ( {A1} -> {T} = C )"),
            ("q1", "eqtr4d", "c1 t2"),
            ("a2", "adantr", "a", f"|- ( {A2} -> A e. Fin )"),
            ("k2", "simpr", "", f"|- ( ( {A2} {AND} k e. A ) -> k e. A )"),
            ("n2", "simplr", "",
             f"|- ( ( {A2} {AND} k e. A ) -> -. M e. A )"),
            ("ne", "nelne2", "",
             f"|- ( ( k e. A {AND} -. M e. A ) -> k =/= M )"),
            ("ne2", "syl2anc", "k2 n2 ne"),
            ("ne3", "neneqd", "ne2"),
            ("zz2", "iffalsed", "ne3",
             f"|- ( ( {A2} {AND} k e. A ) -> {I} = {Z} )"),
            ("c2", ez, "a2 zz2", f"|- ( {A2} -> {sg(o, 'A', I)} = {Z} )"),
            ("f1", "iffalse", "", f"|- ( -. M e. A -> {T} = {Z} )"),
            ("f2", "adantl", "f1", f"|- ( {A2} -> {T} = {Z} )"),
            ("q2", "eqtr4d", "c2 f2"),
            ("qed", "pm2.61dan", "q1 q2"),
        ],
    )


def dif(o, label, lean, module, text):
    """Splitting off a subset: the part outside it times the part in it."""
    op = o["op"]
    D = "( B \\ A )"
    return dict(
        label=label, lean=lean, module=module, text=text,
        dvlines=["$d k A $.", "$d k B $.", "$d k ph $."],
        hyps=[("s", "|- ( ph -> A C_ B )"), ("b", "|- ( ph -> B e. Fin )"),
              ("c", f"|- ( ( ph {AND} k e. B ) -> C e. CC )")],
        concl=f"|- ( ph -> ( {sg(o, D, 'C')} {op} {sg(o, 'A', 'C')} ) = "
        f"{sg(o, 'B', 'C')} )",
        steps=[
            ("d1", "disjdifr", "", f"|- ( {D} i^i A ) = (/)"),
            ("d2", "a1i", "d1", f"|- ( ph -> ( {D} i^i A ) = (/) )"),
            ("u1", "undifr", "",
             f"|- ( A C_ B <-> ( {D} u. A ) = B )"),
            ("u2", "sylib", "s u1"),
            ("u3", "eqcomd", "u2"),
            ("sp", o["split"], "d2 u3 b c",
             f"|- ( ph -> {sg(o, 'B', 'C')} = ( {sg(o, D, 'C')} {op} "
             f"{sg(o, 'A', 'C')} ) )"),
            ("qed", "eqcomd", "sp"),
        ],
    )


def sub(tag, X, sstep, cstep, fin, o, U="( A u. B )"):
    """Steps for ` ( ph -> sg(X, C) e. CC ) ` from ` ( ph -> X C_ U ) `
    (step sstep), the term hypothesis on U (step cstep) and finiteness."""
    return [
        (tag + "k", "sselda", sstep,
         f"|- ( ( ph {AND} k e. {X} ) -> k e. {U} )"),
        (tag + "c", "syldan", f"{tag}k {cstep}"),
        (tag, o["cl"], f"{fin} {tag}c",
         f"|- ( ph -> {sg(o, X, 'C')} e. CC )"),
    ]


def unin(o, label, lean, module, text):
    """Inclusion and exclusion for two finite index sets."""
    op = o["op"]
    U, I, J, D = "( A u. B )", "( A i^i B )", "( B i^i A )", "( B \\ A )"
    SA, SB, SU = sg(o, "A", "C"), sg(o, "B", "C"), sg(o, U, "C")
    SI, SJ, SD = sg(o, I, "C"), sg(o, J, "C"), sg(o, D, "C")
    return dict(
        label=label, lean=lean, module=module, text=text,
        dvlines=["$d k A $.", "$d k B $.", "$d k ph $."],
        hyps=[HA, ("b", "|- ( ph -> B e. Fin )"),
              ("c", f"|- ( ( ph {AND} k e. {U} ) -> C e. CC )")],
        concl=f"|- ( ph -> ( {SU} {op} {SI} ) = ( {SA} {op} {SB} ) )",
        steps=[
            ("uf", "unfi", "",
             f"|- ( ( A e. Fin {AND} B e. Fin ) -> {U} e. Fin )"),
            ("uf2", "syl2anc", "a b uf"),
            ("d1", "disjdif", "", f"|- ( A i^i {D} ) = (/)"),
            ("d2", "a1i", "d1", f"|- ( ph -> ( A i^i {D} ) = (/) )"),
            ("e1", "undif2", "", f"|- ( A u. {D} ) = {U}"),
            ("e2", "eqcomi", "e1"),
            ("e3", "a1i", "e2", f"|- ( ph -> {U} = ( A u. {D} ) )"),
            ("s1", o["split"], "d2 e3 uf2 c",
             f"|- ( ph -> {SU} = ( {SA} {op} {SD} ) )"),
            ("g1", "inindif", "", f"|- ( {J} i^i {D} ) = (/)"),
            ("g2", "a1i", "g1", f"|- ( ph -> ( {J} i^i {D} ) = (/) )"),
            ("h1", "inundif", "", f"|- ( {J} u. {D} ) = B"),
            ("h2", "eqcomi", "h1"),
            ("h3", "a1i", "h2", f"|- ( ph -> B = ( {J} u. {D} ) )"),
            ("bu", "ssun2", "", f"|- B C_ {U}"),
            ("bu2", "a1i", "bu", f"|- ( ph -> B C_ {U} )"),
            ("kb", "sselda", "bu2",
             f"|- ( ( ph {AND} k e. B ) -> k e. {U} )"),
            ("cb", "syldan", "kb c"),
            ("s2", o["split"], "g2 h3 b cb",
             f"|- ( ph -> {SB} = ( {SJ} {op} {SD} ) )"),
            ("ic", "incom", "", f"|- {J} = {I}"),
            ("ic2", o["eq1i"], "ic", f"|- {SJ} = {SI}"),
            ("au", "ssun1", "", f"|- A C_ {U}"),
            ("au2", "a1i", "au", f"|- ( ph -> A C_ {U} )"),
        ] + sub("sa", "A", "au2", "c", "a", o) + [
            ("df", "difss", "", f"|- {D} C_ B"),
            ("du", "sstri", "df bu"),
            ("du2", "a1i", "du", f"|- ( ph -> {D} C_ {U} )"),
            ("dfi", "diffi", "", f"|- ( B e. Fin -> {D} e. Fin )"),
            ("dfi2", "syl", "b dfi"),
        ] + sub("sd", D, "du2", "c", "dfi2", o) + [
            ("if", "inss2", "", f"|- {I} C_ B"),
            ("iu", "sstri", "if bu"),
            ("iu2", "a1i", "iu", f"|- ( ph -> {I} C_ {U} )"),
            ("ifi", "infi", "", f"|- ( A e. Fin -> {I} e. Fin )"),
            ("ifi2", "syl", "a ifi"),
        ] + sub("si", I, "iu2", "c", "ifi2", o) + [
            ("l1", "oveq1d", "s1",
             f"|- ( ph -> ( {SU} {op} {SI} ) = "
             f"( ( {SA} {op} {SD} ) {op} {SI} ) )"),
            ("l2", o["op32"], "sa sd si",
             f"|- ( ph -> ( ( {SA} {op} {SD} ) {op} {SI} ) = "
             f"( ( {SA} {op} {SI} ) {op} {SD} ) )"),
            ("l3", o["ass"], "sa si sd",
             f"|- ( ph -> ( ( {SA} {op} {SI} ) {op} {SD} ) = "
             f"( {SA} {op} ( {SI} {op} {SD} ) ) )"),
            ("r2", "oveq1i", "ic2",
             f"|- ( {SJ} {op} {SD} ) = ( {SI} {op} {SD} )"),
            ("r3", "eqtrdi", "s2 r2"),
            ("r4", "oveq2d", "r3",
             f"|- ( ph -> ( {SA} {op} {SB} ) = "
             f"( {SA} {op} ( {SI} {op} {SD} ) ) )"),
            ("t1", "eqtrd", "l1 l2"),
            ("t2", "eqtrd", "t1 l3"),
            ("qed", "eqtr4d", "t2 r4"),
        ],
    )


S = SUM
SAB, SAC = sg(S, "A", "B"), sg(S, "A", "C")

fsumeq0 = eqz(
    S, "fsumeq0", "Finset.sum__eq__zero", GBASIC,
    "A finite sum whose terms are all zero is zero.  Compare ~ sumz , where "
    "the summand is literally ` 0 ` , and ~ gsummptz .")

fsumpt = point(
    S, "fsumpt", "Finset.sum__eq__single__of__mem", GBASIC,
    "A finite sum whose terms vanish outside the index ` M ` equals the term "
    "at ` M ` .  Compare ~ gsummptpt .")

fsumifeq = ifeq(
    S, "fsumifeq", "Finset.sum__ite__eq'", GPIECE,
    "A finite sum of a term cut down to the single index ` M ` is the term "
    "at ` M ` when ` M ` is an index, and zero otherwise.",
    "fsumpt", "fsumeq0")

fsumrab = dict(
    label="fsumrab", lean="Finset.sum__filter", module=GBASIC,
    text="A finite sum over the indices satisfying ` ps ` is the sum over "
    "all indices of the term cut down by the corresponding condition ` ch ` .  Compare ~ sumss2 .",
    dvlines=DVR,
    hyps=[HA, HB, HP],
    concl=f"|- ( ph -> {sg(S, R, 'B')} = "
    f"{sg(S, 'A', 'if ( ch , B , 0 )')} )",
    steps=[
        ("rs", "ssrab2", "", f"|- {R} C_ A"),
        ("rs2", "a1i", "rs", f"|- ( ph -> {R} C_ A )"),
        ("kr", "sselda", "rs2", f"|- ( ( ph {AND} k e. {R} ) -> k e. A )"),
        ("br", "syldan", "kr b"),
        ("ra", "ralrimiva", "br", f"|- ( ph -> A. k e. {R} B e. CC )"),
        ("j1", "jca", "rs2 ra"),
        ("o", "olcd", "a", f"|- ( ph -> ( A C_ ( ZZ>= ` 0 ) {OR} A e. Fin ) )"),
        ("j2", "jca", "j1 o"),
        ("s2", "sumss2", "",
         f"|- ( ( ( {R} C_ A {AND} A. k e. {R} B e. CC ) {AND} "
         f"( A C_ ( ZZ>= ` 0 ) {OR} A e. Fin ) ) -> {sg(S, R, 'B')} = "
         f"{sg(S, 'A', f'if ( k e. {R} , B , 0 )')} )"),
        ("s3", "syl", "j2 s2"),
        ("rb", "elrab", "p", f"|- ( k e. {R} <-> ( k e. A {AND} ch ) )"),
        ("rb2", "baib", "rb", f"|- ( k e. A -> ( k e. {R} <-> ch ) )"),
        ("rb3", "adantl", "rb2", f"|- ( {KA} -> ( k e. {R} <-> ch ) )"),
        ("ib", "ifbid", "rb3",
         f"|- ( {KA} -> if ( k e. {R} , B , 0 ) = if ( ch , B , 0 ) )"),
        ("se", "sumeq2dv", "ib"),
        ("qed", "eqtrd", "s3 se"),
    ],
)

fsumrabhash = dict(
    label="fsumrabhash", lean="Finset.sum__boole", module=RFIN,
    text="Counting by a finite sum: summing ` 1 ` where ` ch ` "
    "holds and ` 0 ` elsewhere gives the number of such indices.  "
    "Compare ~ sumhash .",
    dvlines=DVR,
    hyps=[HA, HP],
    concl=f"|- ( ph -> {sg(S, 'A', 'if ( ch , 1 , 0 )')} = ( # ` {R} ) )",
    steps=[
        ("one", "1cnd", "", f"|- ( {KA} -> 1 e. CC )"),
        ("f", "fsumrab", "a one p",
         f"|- ( ph -> {sg(S, R, '1')} = {sg(S, 'A', 'if ( ch , 1 , 0 )')} )"),
        ("rf", "rabfi", "", f"|- ( A e. Fin -> {R} e. Fin )"),
        ("rf2", "syl", "a rf"),
        ("h", "fsumconst1", "",
         f"|- ( {R} e. Fin -> {sg(S, R, '1')} = ( # ` {R} ) )"),
        ("h2", "syl", "rf2 h"),
        ("qed", "eqtr3d", "f h2"),
    ],
)

fsumrabxm = dict(
    label="fsumrabxm", lean="Finset.sum__filter__add__sum__filter__not",
    module=GBASIC,
    text="A finite sum is the sum over the indices satisfying ` ps ` plus "
    "the sum over the others.",
    dvlines=DVX,
    hyps=[HA, HB],
    concl=f"|- ( ph -> ( {sg(S, R, 'B')} + {sg(S, RN, 'B')} ) = {SAB} )",
    steps=[
        ("d", "rabnc", "", f"|- ( {R} i^i {RN} ) = (/)"),
        ("d2", "a1i", "d", f"|- ( ph -> ( {R} i^i {RN} ) = (/) )"),
        ("u", "rabxm", "", f"|- A = ( {R} u. {RN} )"),
        ("u2", "a1i", "u", f"|- ( ph -> A = ( {R} u. {RN} ) )"),
        ("s", "fsumsplit", "d2 u2 a b",
         f"|- ( ph -> {SAB} = ( {sg(S, R, 'B')} + {sg(S, RN, 'B')} ) )"),
        ("qed", "eqcomd", "s"),
    ],
)

IF = "if ( ch , B , C )"
fsumif = dict(
    label="fsumif", lean="Finset.sum__ite", module=GPIECE,
    text="A finite sum of a term defined by cases splits into a sum over "
    "the indices satisfying the condition and a sum over the others.",
    dvlines=DVR,
    hyps=[HA, HB, HP, ("c", f"|- ( {KA} -> C e. CC )")],
    concl=f"|- ( ph -> {sg(S, 'A', IF)} = "
    f"( {sg(S, R, 'B')} + {sg(S, RN, 'C')} ) )",
    steps=[
        ("ic", "ifcld", "b c", f"|- ( {KA} -> {IF} e. CC )"),
        ("x", "fsumrabxm", "a ic",
         f"|- ( ph -> ( {sg(S, R, IF)} + {sg(S, RN, IF)} ) = "
         f"{sg(S, 'A', IF)} )"),
        ("p1", "elrab", "p", f"|- ( k e. {R} <-> ( k e. A {AND} ch ) )"),
        ("p2", "simprbi", "p1"),
        ("p3", "adantl", "p2", f"|- ( ( ph {AND} k e. {R} ) -> ch )"),
        ("p4", "iftrued", "p3",
         f"|- ( ( ph {AND} k e. {R} ) -> {IF} = B )"),
        ("p5", "sumeq2dv", "p4"),
        ("np", "notbid", "p", "|- ( x = k -> ( -. ps <-> -. ch ) )"),
        ("n1", "elrab", "np", f"|- ( k e. {RN} <-> ( k e. A {AND} -. ch ) )"),
        ("n2", "simprbi", "n1"),
        ("n3", "adantl", "n2", f"|- ( ( ph {AND} k e. {RN} ) -> -. ch )"),
        ("n4", "iffalsed", "n3",
         f"|- ( ( ph {AND} k e. {RN} ) -> {IF} = C )"),
        ("n5", "sumeq2dv", "n4"),
        ("o", "oveq12d", "p5 n5",
         f"|- ( ph -> ( {sg(S, R, IF)} + {sg(S, RN, IF)} ) = "
         f"( {sg(S, R, 'B')} + {sg(S, RN, 'C')} ) )"),
        ("qed", "eqtr3d", "x o"),
    ],
)

fsumdif = dif(
    S, "fsumdif", "Finset.sum__sdiff", GBASIC,
    "A finite sum over a set is the sum over the complement of a subset "
    "plus the sum over the subset.")

D = "( B \\ A )"
SD, SB, SA = sg(S, D, "C"), sg(S, "B", "C"), sg(S, "A", "C")
fsumdifsub = dict(
    label="fsumdifsub", lean="Finset.sum__sdiff__eq__sub", module=GBASIC,
    text="A finite sum over the complement of a subset is the difference of "
    "the sums over the set and the subset.",
    dvlines=["$d k A $.", "$d k B $.", "$d k ph $."],
    hyps=[("s", "|- ( ph -> A C_ B )"), ("b", "|- ( ph -> B e. Fin )"),
          ("c", f"|- ( ( ph {AND} k e. B ) -> C e. CC )")],
    concl=f"|- ( ph -> {SD} = ( {SB} - {SA} ) )",
    steps=[
        ("x", "fsumdif", "s b c"),
        ("sb", "fsumcl", "b c"),
        ("af", "ssfid", "b s", "|- ( ph -> A e. Fin )"),
        ("ka", "sselda", "s", f"|- ( {KA} -> k e. B )"),
        ("ca", "syldan", "ka c"),
        ("sa", "fsumcl", "af ca", f"|- ( ph -> {SA} e. CC )"),
        ("df", "difss", "", f"|- {D} C_ B"),
        ("df2", "a1i", "df", f"|- ( ph -> {D} C_ B )"),
        ("kd", "sselda", "df2", f"|- ( ( ph {AND} k e. {D} ) -> k e. B )"),
        ("cd", "syldan", "kd c"),
        ("dfi", "diffi", "", f"|- ( B e. Fin -> {D} e. Fin )"),
        ("dfi2", "syl", "b dfi"),
        ("sd", "fsumcl", "dfi2 cd", f"|- ( ph -> {SD} e. CC )"),
        ("bi", "subadd2d", "sb sa sd"),
        ("m", "mpbird", "x bi"),
        ("qed", "eqcomd", "m"),
    ],
)

SBB, SCC = sg(S, "A", "B"), sg(S, "A", "C")
CB = "( C - B )"
SDF = sg(S, "A", CB)
Q = f"( {KA} {AND} B < C )"
fsumlt2 = dict(
    label="fsumlt2", lean="Finset.sum__lt__sum", module=OGFIN,
    text="If every term of one finite sum is at most the corresponding term "
    "of another, and one of them is strictly less, then the first sum is "
    "less than the second.  Compare ~ fsumlt .",
    dvlines=DV,
    hyps=[HA, HBR, HCR, ("l", f"|- ( {KA} -> B <_ C )"),
          ("e", "|- ( ph -> E. k e. A B < C )")],
    concl=f"|- ( ph -> {SBB} < {SCC} )",
    steps=[
        ("d", "resubcld", "c b", f"|- ( {KA} -> {CB} e. RR )"),
        ("g", "subge0d", "c b"),
        ("g2", "mpbird", "l g", f"|- ( {KA} -> 0 <_ {CB} )"),
        ("z", "fsum00", "a d g2",
         f"|- ( ph -> ( {SDF} = 0 <-> A. k e. A {CB} = 0 ) )"),
        ("q1", "simpr", "", f"|- ( {Q} -> B < C )"),
        ("qb", "adantr", "b", f"|- ( {Q} -> B e. RR )"),
        ("qc", "adantr", "c", f"|- ( {Q} -> C e. RR )"),
        ("q2", "posdifd", "qb qc"),
        ("q3", "mpbid", "q1 q2"),
        ("q4", "gt0ne0d", "q3"),
        ("q5", "neneqd", "q4"),
        ("q6", "ex", "q5"),
        ("r", "reximdva", "q6"),
        ("r2", "mpd", "e r"),
        ("rn", "rexnal", "",
         f"|- ( E. k e. A -. {CB} = 0 <-> -. A. k e. A {CB} = 0 )"),
        ("r3", "sylib", "r2 rn"),
        ("n", "mtbird", "r3 z"),
        ("n2", "neqned", "n"),
        ("ge", "fsumge0", "a d g2"),
        ("zr", "0red", "", "|- ( ph -> 0 e. RR )"),
        ("sr", "fsumrecl", "a d"),
        ("lt", "leltned", "zr sr ge"),
        ("lt2", "mpbird", "n2 lt"),
        ("bc", "recnd", "b"),
        ("cc", "recnd", "c"),
        ("sb", "fsumsub", "a cc bc"),
        ("lt3", "breqtrd", "lt2 sb"),
        ("tb", "fsumrecl", "a b"),
        ("tc", "fsumrecl", "a c"),
        ("pd", "posdifd", "tb tc"),
        ("qed", "mpbird", "lt3 pd"),
    ],
)

fsumgt0 = dict(
    label="fsumgt0", lean="Finset.sum__pos'", module=OGFIN,
    text="A finite sum of nonnegative terms, one of which is positive, is "
    "positive.  Compare ~ fsumrpcl .",
    dvlines=DV,
    hyps=[HA, HBR, ("n", f"|- ( {KA} -> 0 <_ B )"),
          ("e", "|- ( ph -> E. k e. A 0 < B )")],
    concl=f"|- ( ph -> 0 < {SBB} )",
    steps=[
        ("zr", "0red", "", f"|- ( {KA} -> 0 e. RR )"),
        ("lt", "fsumlt2", "a zr b n e",
         f"|- ( ph -> {sg(S, 'A', '0')} < {SBB} )"),
    ] + zsteps(S, "zz", "ph", "A", "a") + [
        ("qed", "eqbrtrrd", "zz lt"),
    ],
)

HC = ("c", "|- ( ph -> C e. RR )")
CONST = [
    ("cc", "recnd", "c"),
    ("k", "fsumconst", "",
     f"|- ( ( A e. Fin {AND} C e. CC ) -> {SCC} = ( ( # ` A ) x. C ) )"),
    ("k2", "syl2anc", "a cc k"),
    ("c2", "adantr", "c", f"|- ( {KA} -> C e. RR )"),
]
fsumleconst = dict(
    label="fsumleconst", lean="Finset.sum__le__card__nsmul", module=OGFIN,
    text="A finite sum of terms bounded above by ` C ` is at most the number "
    "of terms times ` C ` .",
    dvlines=DV + ["$d k C $."],
    hyps=[HA, HBR, HC, ("l", f"|- ( {KA} -> B <_ C )")],
    concl=f"|- ( ph -> {SBB} <_ ( ( # ` A ) x. C ) )",
    steps=CONST + [
        ("le", "fsumle", "a b c2 l"),
        ("qed", "breqtrd", "le k2"),
    ],
)

fsumgeconst = dict(
    label="fsumgeconst", lean="Finset.card__nsmul__le__sum", module=OGFIN,
    text="A finite sum of terms bounded below by ` C ` is at least the "
    "number of terms times ` C ` .",
    dvlines=DV + ["$d k C $."],
    hyps=[HA, HBR, HC, ("l", f"|- ( {KA} -> C <_ B )")],
    concl=f"|- ( ph -> ( ( # ` A ) x. C ) <_ {SBB} )",
    steps=CONST + [
        ("le", "fsumle", "a c2 b l"),
        ("qed", "eqbrtrrd", "k2 le"),
    ],
)


def exists_steps(rel, nrel, T, W, sumthm, sumhyps, tsteps, flip, back):
    """Common tail for the two existence theorems: from steps building
    ` T ` (a term equal to ` C ` under ` W ` and related to ` B ` ) derive
    ` E. k e. A B nrel C ` from the hypothesis l."""
    P2 = f"( ph {AND} {W} )"
    ST = sg(S, "A", T)
    return tsteps + [
        ("lt", sumthm, sumhyps, f"|- ( ph -> {ST} {rel} {SBB} )"),
        ("i1", "iftrue", "", f"|- ( C {rel} B -> {T} = C )"),
        ("i2", "ralimi", "i1", f"|- ( {W} -> A. k e. A {T} = C )"),
        ("i3", "sumeq2", "", f"|- ( A. k e. A {T} = C -> {ST} = {SCC} )"),
        ("i4", "syl", "i2 i3"),
        ("j1", "adantl", "i4", f"|- ( {P2} -> {ST} = {SCC} )"),
        ("j2", "adantr", "lt", f"|- ( {P2} -> {ST} {rel} {SBB} )"),
        ("j3", "eqbrtrrd", "j1 j2"),
        ("sb", "fsumrecl", "a b"),
        ("sc", "fsumrecl", "a c"),
        ("sb2", "adantr", "sb", f"|- ( {P2} -> {SBB} e. RR )"),
        ("sc2", "adantr", "sc", f"|- ( {P2} -> {SCC} e. RR )"),
        ("nl", flip, "sc2 sb2"),
        ("nn", "mpbid", "j3 nl"),
        ("ex", "ex", "nn"),
        ("m", "mt2d", "l ex"),
        ("rn", "rexnal", "",
         f"|- ( E. k e. A -. C {rel} B <-> -. {W} )"),
        ("m2", "sylibr", "m rn"),
        ("lb", back, "b c",
         f"|- ( {KA} -> ( B {nrel} C <-> -. C {rel} B ) )"),
        ("rb", "rexbidva", "lb"),
        ("qed", "mpbird", "m2 rb"),
    ]


T1 = "if ( C <_ B , C , B )"
fsumltex = dict(
    label="fsumltex", lean="Finset.exists__lt__of__sum__lt", module=OGFIN,
    text="If one finite sum of real numbers is less than another over the "
    "same indices, then some term of the first is less than the "
    "corresponding term of the second.",
    dvlines=DV,
    hyps=[HA, HBR, HCR, ("l", f"|- ( ph -> {SBB} < {SCC} )")],
    concl="|- ( ph -> E. k e. A B < C )",
    steps=exists_steps(
        "<_", "<", T1, "A. k e. A C <_ B", "fsumle", "a tr b tl",
        [
            ("tr", "ifcld", "c b", f"|- ( {KA} -> {T1} e. RR )"),
            ("mi", "min2", "",
             f"|- ( ( C e. RR {AND} B e. RR ) -> {T1} <_ B )"),
            ("tl", "syl2anc", "c b mi"),
        ],
        "lenltd", "ltnled"),
)

T2 = "if ( C < B , C , ( B - 1 ) )"
Y1 = f"( {KA} {AND} C < B )"
Y2 = f"( {KA} {AND} -. C < B )"
fsumleex = dict(
    label="fsumleex", lean="Finset.exists__le__of__sum__le", module=OGFIN,
    text="If one finite sum of real numbers over a nonempty set is at most "
    "another over the same indices, then some term of the first is at most "
    "the corresponding term of the second.",
    dvlines=DV,
    hyps=[HA, ("n", "|- ( ph -> A =/= (/) )"), HBR, HCR,
          ("l", f"|- ( ph -> {SBB} <_ {SCC} )")],
    concl="|- ( ph -> E. k e. A B <_ C )",
    steps=exists_steps(
        "<", "<_", T2, "A. k e. A C < B", "fsumlt", "a n tr b tl",
        [
            ("o1", "1red", "", f"|- ( {KA} -> 1 e. RR )"),
            ("bm", "resubcld", "b o1"),
            ("tr", "ifcld", "c bm", f"|- ( {KA} -> {T2} e. RR )"),
            ("y1", "simpr", "", f"|- ( {Y1} -> C < B )"),
            ("y2", "iftrued", "y1", f"|- ( {Y1} -> {T2} = C )"),
            ("y3", "eqbrtrd", "y2 y1"),
            ("w1", "simpr", "", f"|- ( {Y2} -> -. C < B )"),
            ("w2", "iffalsed", "w1", f"|- ( {Y2} -> {T2} = ( B - 1 ) )"),
            ("w3", "adantr", "b", f"|- ( {Y2} -> B e. RR )"),
            ("w4", "ltm1d", "w3"),
            ("w5", "eqbrtrd", "w2 w4"),
            ("tl", "pm2.61dan", "y3 w5"),
        ],
        "ltnled", "lenltd"),
)

SQ = "( B ^ 2 )"
fsumsqeq0 = dict(
    label="fsumsqeq0", lean="Finset.sum__sq__eq__zero__iff", module=ORFIN,
    text="A finite sum of squares of real numbers is zero exactly when every "
    "term is zero.  Compare ~ sumsqeq0 .",
    dvlines=DV,
    hyps=[HA, HBR],
    concl=f"|- ( ph -> ( {sg(S, 'A', SQ)} = 0 <-> A. k e. A B = 0 ) )",
    steps=[
        ("q", "resqcld", "b"),
        ("g", "sqge0d", "b"),
        ("z", "fsum00", "a q g",
         f"|- ( ph -> ( {sg(S, 'A', SQ)} = 0 <-> A. k e. A {SQ} = 0 ) )"),
        ("bc", "recnd", "b"),
        ("s0", "sqeq0", "", f"|- ( B e. CC -> ( {SQ} = 0 <-> B = 0 ) )"),
        ("s1", "syl", "bc s0"),
        ("r", "ralbidva", "s1"),
        ("qed", "bitrd", "z r"),
    ],
)

ALL = [fsumeq0, fsumpt, fsumifeq, fsumrab, fsumrabhash, fsumrabxm, fsumif,
       fsumdif, fsumdifsub, fsumlt2, fsumgt0, fsumleconst, fsumgeconst,
       fsumltex, fsumleex, fsumsqeq0]
