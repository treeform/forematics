"""Finite and infinite sets (Mathlib.Data.Set.Finite.*, Basic.Finite.Prod,
Data.Fintype.Pigeonhole)."""
AUTHOR = "opus"
SFB = "Mathlib.Data.Set.Finite.Basic"
SFL = "Mathlib.Data.Set.Finite.Lattice"
BFP = "Mathlib.Basic.Finite.Prod"
PIG = "Mathlib.Data.Fintype.Pigeonhole"


def thm(label, lean, module, text, concl, steps, dv=None):
    """Packs one closed theorem without hypotheses."""
    out = dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


intfi = thm(
    "intfi", "Set.Finite.sInter", SFL,
    "The intersection of a class with a finite member is finite.",
    "|- ( ( A e. B /\\ A e. Fin ) -> |^| B e. Fin )",
    [
        ("s1", "intss1", "", "|- ( A e. B -> |^| B C_ A )"),
        ("s2", "ssfi", "",
         "|- ( ( A e. Fin /\\ |^| B C_ A ) -> |^| B e. Fin )"),
        ("s3", "sylan2", "s1 s2"),
        ("s4", "ancoms", "s3"),
    ],
)

uniinf = thm(
    "uniinf", "Set.Infinite.sUnion", SFL,
    "The union of an infinite class is infinite.  Compare ~ unifi3 .",
    "|- ( -. A e. Fin -> -. U. A e. Fin )",
    [
        ("s1", "pwfi", "", "|- ( U. A e. Fin <-> ~P U. A e. Fin )"),
        ("s2", "biimpi", "s1"),
        ("s3", "pwuni", "", "|- A C_ ~P U. A"),
        ("s4", "ssfi", "",
         "|- ( ( ~P U. A e. Fin /\\ A C_ ~P U. A ) -> A e. Fin )"),
        ("s5", "mpan2", "s3 s4"),
        ("s6", "syl", "s2 s5"),
        ("s7", "con3i", "s6"),
    ],
)

unsnfib = thm(
    "unsnfib", "Set.finite__insert", SFB,
    "Adding one element to a class does not change whether it is finite.  "
    "See ~ unfib .",
    "|- ( ( A u. { B } ) e. Fin <-> A e. Fin )",
    [
        ("s1", "snfi", "", "|- { B } e. Fin"),
        ("s2", "unfib", "",
         "|- ( ( A u. { B } ) e. Fin <-> ( A e. Fin /\\ { B } e. Fin ) )"),
        ("s3", "mpbiran2", "s1 s2"),
    ],
)

XP = "( A X. B )"

xpfir1 = thm(
    "xpfir1", "Set.Finite.of__prod__left", BFP,
    "If a Cartesian product is finite and its second factor is not empty, "
    "then its first factor is finite.  Compare ~ xpfir .",
    f"|- ( ( {XP} e. Fin /\\ B =/= (/) ) -> A e. Fin )",
    [
        ("s1", "dmfi", "", f"|- ( {XP} e. Fin -> dom {XP} e. Fin )"),
        ("s2", "dmxp", "", f"|- ( B =/= (/) -> dom {XP} = A )"),
        ("s3", "eleq1d", "s2",
         f"|- ( B =/= (/) -> ( dom {XP} e. Fin <-> A e. Fin ) )"),
        ("s4", "biimpa", "s3"),
        ("s5", "sylan2", "s1 s4"),
        ("s6", "ancoms", "s5"),
    ],
)

xpfir2 = thm(
    "xpfir2", "Set.Finite.of__prod__right", BFP,
    "If a Cartesian product is finite and its first factor is not empty, "
    "then its second factor is finite.  Compare ~ xpfir .",
    f"|- ( ( {XP} e. Fin /\\ A =/= (/) ) -> B e. Fin )",
    [
        ("s1", "rnfi", "", f"|- ( {XP} e. Fin -> ran {XP} e. Fin )"),
        ("s2", "rnxp", "", f"|- ( A =/= (/) -> ran {XP} = B )"),
        ("s3", "eleq1d", "s2",
         f"|- ( A =/= (/) -> ( ran {XP} e. Fin <-> B e. Fin ) )"),
        ("s4", "biimpa", "s3"),
        ("s5", "sylan2", "s1 s4"),
        ("s6", "ancoms", "s5"),
    ],
)

AF, BF, A0, B0 = "A e. Fin", "B e. Fin", "A = (/)", "B = (/)"
XF = f"{XP} e. Fin"
Z = f"( {A0} \\/ {B0} )"
xpfib = thm(
    "xpfib", "Set.finite__prod", BFP,
    "A Cartesian product is finite iff each factor is finite or the other "
    "factor is empty.  See ~ xpfi and ~ xpfir .",
    f"|- ( {XF} <-> ( ( {AF} \\/ {B0} ) /\\ ( {BF} \\/ {A0} ) ) )",
    [
        ("f1", "xpfir1", "", f"|- ( ( {XF} /\\ B =/= (/) ) -> {AF} )"),
        ("f2", "ex", "f1"),
        ("f3", "neor", "",
         f"|- ( ( {B0} \\/ {AF} ) <-> ( B =/= (/) -> {AF} ) )"),
        ("f4", "sylibr", "f2 f3"),
        ("f5", "orcomd", "f4"),
        ("g1", "xpfir2", "", f"|- ( ( {XF} /\\ A =/= (/) ) -> {BF} )"),
        ("g2", "ex", "g1"),
        ("g3", "neor", "",
         f"|- ( ( {A0} \\/ {BF} ) <-> ( A =/= (/) -> {BF} ) )"),
        ("g4", "sylibr", "g2 g3"),
        ("g5", "orcomd", "g4"),
        ("fw", "jca", "f5 g5"),
        ("z0", "xpeq0", "", f"|- ( {XP} = (/) <-> {Z} )"),
        ("z1", "biimpri", "z0"),
        ("z2", "0fi", "", "|- (/) e. Fin"),
        ("z3", "eqeltrdi", "z1 z2"),
        ("za", "orc", "", f"|- ( {A0} -> {Z} )"),
        ("zA", "syl", "za z3"),
        ("zb", "olc", "", f"|- ( {B0} -> {Z} )"),
        ("zB", "syl", "zb z3"),
        ("c1", "xpfi", "", f"|- ( ( {AF} /\\ {BF} ) -> {XF} )"),
        ("c2", "adantl", "zA", f"|- ( ( {AF} /\\ {A0} ) -> {XF} )"),
        ("c3", "adantr", "zB", f"|- ( ( {B0} /\\ {BF} ) -> {XF} )"),
        ("c4", "adantr", "zB", f"|- ( ( {B0} /\\ {A0} ) -> {XF} )"),
        ("j1", "jaoi", "c1 c2"),
        ("j2", "jaoi", "c3 c4"),
        ("j3", "jaoi", "j1 j2"),
        ("dd", "anddi", "",
         f"|- ( ( ( {AF} \\/ {B0} ) /\\ ( {BF} \\/ {A0} ) ) <-> "
         f"( ( ( {AF} /\\ {BF} ) \\/ ( {AF} /\\ {A0} ) ) \\/ "
         f"( ( {B0} /\\ {BF} ) \\/ ( {B0} /\\ {A0} ) ) ) )"),
        ("bw", "sylbi", "dd j3"),
        ("s", "impbii", "fw bw"),
    ],
)

infrexnel = thm(
    "infrexnel", "Set.Infinite.exists__notMem__finite", SFB,
    "An infinite class has an element outside any given finite set.",
    "|- ( ( -. A e. Fin /\\ B e. Fin ) -> E. x e. A -. x e. B )",
    [
        ("s1", "ssfi", "", "|- ( ( B e. Fin /\\ A C_ B ) -> A e. Fin )"),
        ("s2", "ex", "s1"),
        ("s3", "con3d", "s2"),
        ("s4", "impcom", "s3"),
        ("s5", "nssrex", "", "|- ( -. A C_ B <-> E. x e. A -. x e. B )"),
        ("s6", "sylib", "s4 s5"),
    ],
    ["$d x A $.", "$d x B $."],
)

F1 = "( F : A -1-1-> B /\\ C C_ A )"
FC = '( F " C )'
CFC = f"( `' F \" {FC} )"
f1imafib = thm(
    "f1imafib", "Set.finite__image__iff", SFB,
    "The image of a subclass of the domain under a one-to-one function is "
    "finite iff the subclass is finite.  Compare ~ f1imaen .",
    f"|- ( {F1} -> ( {FC} e. Fin <-> C e. Fin ) )",
    [
        ("a1", "simpl", "", f"|- ( {F1} -> F : A -1-1-> B )"),
        ("a2", "df-f1", "",
         "|- ( F : A -1-1-> B <-> ( F : A --> B /\\ Fun `' F ) )"),
        ("a3", "simprbi", "a2"),
        ("a4", "syl", "a1 a3"),
        ("a5", "imafi", "",
         f"|- ( ( Fun `' F /\\ {FC} e. Fin ) -> {CFC} e. Fin )"),
        ("a6", "sylan", "a4 a5"),
        ("a7", "f1imacnv", "", f"|- ( {F1} -> {CFC} = C )"),
        ("a8", "adantr", "a7", f"|- ( ( {F1} /\\ {FC} e. Fin ) -> {CFC} = C )"),
        ("a9", "eqeltrrd", "a8 a6"),
        ("a10", "ex", "a9"),
        ("b1", "f1fun", "", "|- ( F : A -1-1-> B -> Fun F )"),
        ("b2", "syl", "a1 b1"),
        ("b3", "imafi", "", f"|- ( ( Fun F /\\ C e. Fin ) -> {FC} e. Fin )"),
        ("b4", "sylan", "b2 b3"),
        ("b5", "ex", "b4"),
        ("s", "impbid", "a10 b5"),
    ],
)

FIB = "( `' F \" { y } )"
UFIB = f"U_ y e. A {FIB}"
ALLF = f"A. y e. A {FIB} e. Fin"
cnvimafi = thm(
    "cnvimafi", "Set.Finite.preimage'", SFL,
    "The preimage of a finite set is finite if the preimage of each of its "
    "points is finite.",
    f"|- ( ( A e. Fin /\\ {ALLF} ) -> ( `' F \" A ) e. Fin )",
    [
        ("a", "iunid", "", "|- U_ y e. A { y } = A"),
        ("b", "imaeq2i", "a",
         "|- ( `' F \" U_ y e. A { y } ) = ( `' F \" A )"),
        ("c", "imaiun", "",
         f"|- ( `' F \" U_ y e. A {{ y }} ) = {UFIB}"),
        ("d", "eqtr3i", "b c"),
        ("e", "iunfi", "",
         f"|- ( ( A e. Fin /\\ {ALLF} ) -> {UFIB} e. Fin )"),
        ("f", "eqeltrid", "d e"),
    ],
    ["$d y A $.", "$d y F $."],
)

P = ("A. x e. A A. y e. A ( x =/= y -> "
     "( F ` x ) =/= ( F ` y ) )")
EQ = "( F ` x ) = ( F ` y )"
NE = "( F ` x ) =/= ( F ` y )"
infphp = thm(
    "infphp", "Finite.exists__ne__map__eq__of__infinite", PIG,
    "Pigeonhole principle for an infinite domain: a function from an "
    "infinite class to a finite set takes some value twice.  Compare "
    "~ php3 .",
    "|- ( ( -. A e. Fin /\\ B e. Fin /\\ F : A --> B ) -> "
    f"E. x e. A E. y e. A ( x =/= y /\\ {EQ} ) )",
    [
        ("s1", "dff14a", "",
         f"|- ( F : A -1-1-> B <-> ( F : A --> B /\\ {P} ) )"),
        ("s2", "biimpri", "s1"),
        ("s3", "f1fi", "",
         "|- ( ( B e. Fin /\\ F : A -1-1-> B ) -> A e. Fin )"),
        ("s4", "sylan2", "s2 s3"),
        ("s5", "expr", "s4"),
        ("s6", "con3d", "s5"),
        ("b1", "nne", "", f"|- ( -. {NE} <-> {EQ} )"),
        ("b2", "anbi2i", "b1",
         f"|- ( ( x =/= y /\\ -. {NE} ) <-> ( x =/= y /\\ {EQ} ) )"),
        ("b3", "annim", "",
         f"|- ( ( x =/= y /\\ -. {NE} ) <-> -. ( x =/= y -> {NE} ) )"),
        ("b4", "bitr3i", "b2 b3"),
        ("b5", "2rexbii", "b4",
         f"|- ( E. x e. A E. y e. A ( x =/= y /\\ {EQ} ) <-> "
         f"E. x e. A E. y e. A -. ( x =/= y -> {NE} ) )"),
        ("b6", "rexnal2", "",
         f"|- ( E. x e. A E. y e. A -. ( x =/= y -> {NE} ) <-> -. {P} )"),
        ("b7", "bitri", "b5 b6"),
        ("s7", "imbitrrdi", "s6 b7"),
        ("s8", "impcom", "s7"),
        ("s9", "3impb", "s8"),
    ],
    ["$d x y A $.", "$d x y B $.", "$d x y F $."],
)

ALLB = f"A. y e. B {FIB} e. Fin"
CB = f"( ( B e. Fin /\\ F : A --> B ) /\\ {ALLB} )"
infphp2 = thm(
    "infphp2", "Finite.exists__infinite__fiber", PIG,
    "Strong pigeonhole principle for an infinite domain: a function from an "
    "infinite class to a finite set has an infinite fiber.",
    "|- ( ( -. A e. Fin /\\ B e. Fin /\\ F : A --> B ) -> "
    f"E. y e. B -. {FIB} e. Fin )",
    [
        ("s1", "simpll", "", f"|- ( {CB} -> B e. Fin )"),
        ("s2", "simpr", "", f"|- ( {CB} -> {ALLB} )"),
        ("s3", "cnvimafi", "",
         f"|- ( ( B e. Fin /\\ {ALLB} ) -> ( `' F \" B ) e. Fin )"),
        ("s4", "syl2anc", "s1 s2 s3"),
        ("s5", "simplr", "", f"|- ( {CB} -> F : A --> B )"),
        ("s6", "fimacnv", "", "|- ( F : A --> B -> ( `' F \" B ) = A )"),
        ("s7", "syl", "s5 s6"),
        ("s8", "eqeltrrd", "s7 s4"),
        ("s9", "ex", "s8"),
        ("s10", "con3d", "s9"),
        ("s11", "rexnal", "",
         f"|- ( E. y e. B -. {FIB} e. Fin <-> -. {ALLB} )"),
        ("s12", "imbitrrdi", "s10 s11"),
        ("s13", "impcom", "s12"),
        ("s14", "3impb", "s13"),
    ],
    ["$d y A $.", "$d y B $.", "$d y F $."],
)

ALL = [intfi, uniinf, unsnfib, xpfir1, xpfir2, xpfib, infrexnel, f1imafib,
       cnvimafi, infphp, infphp2]
