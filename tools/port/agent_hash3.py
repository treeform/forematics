"""Sizes of finite sets, third pass: bijections and sizes, unions,
diagonals and exchanges (Mathlib.Data.Finset.Card, Data.Fintype.Card,
Data.Fintype.EquivFin, Data.Set.Card, Data.Finset.Prod)."""
AUTHOR = "opus"
FC = "Mathlib.Data.Finset.Card"
FTC = "Mathlib.Data.Fintype.Card"
FTE = "Mathlib.Data.Fintype.EquivFin"
SC = "Mathlib.Data.Set.Card"
FP = "Mathlib.Data.Finset.Prod"


def H(x):
    """Returns the size of a class."""
    return f"( # ` {x} )"


def thm(label, lean, module, text, ante, concl, steps, dv=None):
    """Packs one closed theorem with an antecedent."""
    out = dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


def num(tag, s, ante, fin, kind="RR"):
    """Steps from ` ( ante -> s e. Fin ) ` (step fin) to a real or complex
    size, ending in step tag."""
    last = "nn0cnd" if kind == "CC" else "nn0red"
    return [
        (tag + "h", "hashcl", "", f"|- ( {s} e. Fin -> {H(s)} e. NN0 )"),
        (tag + "n", "syl", f"{fin} {tag}h",
         f"|- ( {ante} -> {H(s)} e. NN0 )"),
        (tag, last, tag + "n", f"|- ( {ante} -> {H(s)} e. {kind} )"),
    ]


HA, HB = H("A"), H("B")
F1O = "F : A -1-1-onto-> B"
F1 = "F : A -1-1-> B"
FO = "F : A -onto-> B"
EQ = f"{HA} = {HB}"

f1ohasheq = dict(
    label="f1ohasheq", lean="Fintype.card__of__bijective", module=FTC,
    text="Two classes in one-to-one correspondence have the same size, even "
    "proper classes.  Compare ~ hasheqf1oi , which needs a set domain.",
    hyps=[], concl=f"|- ( {F1O} -> {EQ} )",
    steps=[
        ("y0", "f1oeng", "", f"|- ( ( A e. _V /\\ {F1O} ) -> A ~~ B )"),
        ("y1", "hasheni", "", f"|- ( A ~~ B -> {EQ} )"),
        ("y2", "syl", "y0 y1"),
        ("y3", "ex", "y2"),
        ("y", "com12", "y3", f"|- ( {F1O} -> ( A e. _V -> {EQ} ) )"),
        ("c0", "f1ocnv", "", f"|- ( {F1O} -> `' F : B -1-1-onto-> A )"),
        ("c1", "f1oeng", "", "|- ( ( B e. _V /\\ `' F : B -1-1-onto-> A ) "
         "-> B ~~ A )"),
        ("c2", "sylan2", "c0 c1", f"|- ( ( B e. _V /\\ {F1O} ) -> "
         "B ~~ A )"),
        ("r", "relen", "", "|- Rel ~~"),
        ("c3", "brrelex2i", "r", "|- ( B ~~ A -> A e. _V )"),
        ("c4", "syl", "c2 c3"),
        ("c5", "expcom", "c4", f"|- ( {F1O} -> ( B e. _V -> A e. _V ) )"),
        ("c6", "con3d", "c5"),
        ("c7", "imp", "c6", f"|- ( ( {F1O} /\\ -. A e. _V ) -> "
         "-. B e. _V )"),
        ("b0", "fvprc", "", f"|- ( -. B e. _V -> {HB} = (/) )"),
        ("b", "syl", "c7 b0"),
        ("a0", "simpr", "", f"|- ( ( {F1O} /\\ -. A e. _V ) -> "
         "-. A e. _V )"),
        ("a1", "fvprc", "", f"|- ( -. A e. _V -> {HA} = (/) )"),
        ("a", "syl", "a0 a1"),
        ("n0", "eqtr4d", "a b"),
        ("n", "ex", "n0"),
        ("qed", "pm2.61d", "y n"),
    ],
)

K1 = f"( B e. Fin /\\ ( {F1} /\\ {EQ} ) )"
f1ohashf1b = thm(
    "f1ohashf1b", "Fintype.bijective__iff__injective__and__card", FTE,
    "A function into a finite set is a bijection iff it is one-to-one and "
    "its domain has the size of the codomain.  Compare ~ f1finf1o .",
    "B e. Fin", f"( {F1O} <-> ( {F1} /\\ {EQ} ) )",
    [
        ("a", "f1of1", "", f"|- ( {F1O} -> {F1} )"),
        ("b", "f1ohasheq", "", f"|- ( {F1O} -> {EQ} )"),
        ("c", "jca", "a b", f"|- ( {F1O} -> ( {F1} /\\ {EQ} ) )"),
        ("d", "a1i", "c", f"|- ( B e. Fin -> ( {F1O} -> "
         f"( {F1} /\\ {EQ} ) ) )"),
        ("k1", "simpl", "", f"|- ( {K1} -> B e. Fin )"),
        ("k2", "simprl", "", f"|- ( {K1} -> {F1} )"),
        ("k3", "simprr", "", f"|- ( {K1} -> {EQ} )"),
        ("f0", "f1fi", "", f"|- ( ( B e. Fin /\\ {F1} ) -> A e. Fin )"),
        ("f", "syl2anc", "k1 k2 f0"),
        ("h0", "hashen", "", f"|- ( ( A e. Fin /\\ B e. Fin ) -> "
         f"( {EQ} <-> A ~~ B ) )"),
        ("h1", "syl2anc", "f k1 h0"),
        ("h", "mpbid", "k3 h1"),
        ("g0", "f1finf1o", "", f"|- ( ( A ~~ B /\\ B e. Fin ) -> "
         f"( {F1} <-> {F1O} ) )"),
        ("g1", "syl2anc", "h k1 g0"),
        ("g", "mpbid", "k2 g1"),
        ("e", "ex", "g"),
        ("qed", "impbid", "d e"),
    ],
)

K2 = f"( A e. Fin /\\ ( {FO} /\\ {EQ} ) )"
f1ohashfob = thm(
    "f1ohashfob", "Fintype.bijective__iff__surjective__and__card", FTE,
    "A function on a finite set is a bijection iff it is onto and its "
    "domain has the size of the codomain.  Compare ~ fofinf1o .",
    "A e. Fin", f"( {F1O} <-> ( {FO} /\\ {EQ} ) )",
    [
        ("a", "f1ofo", "", f"|- ( {F1O} -> {FO} )"),
        ("b", "f1ohasheq", "", f"|- ( {F1O} -> {EQ} )"),
        ("c", "jca", "a b", f"|- ( {F1O} -> ( {FO} /\\ {EQ} ) )"),
        ("d", "a1i", "c", f"|- ( A e. Fin -> ( {F1O} -> "
         f"( {FO} /\\ {EQ} ) ) )"),
        ("k1", "simpl", "", f"|- ( {K2} -> A e. Fin )"),
        ("k2", "simprl", "", f"|- ( {K2} -> {FO} )"),
        ("k3", "simprr", "", f"|- ( {K2} -> {EQ} )"),
        ("f0", "fofi", "", f"|- ( ( A e. Fin /\\ {FO} ) -> B e. Fin )"),
        ("f", "syl2anc", "k1 k2 f0"),
        ("h0", "hashen", "", f"|- ( ( A e. Fin /\\ B e. Fin ) -> "
         f"( {EQ} <-> A ~~ B ) )"),
        ("h1", "syl2anc", "k1 f h0"),
        ("h", "mpbid", "k3 h1"),
        ("g0", "fofinf1o", "", f"|- ( ( {FO} /\\ A ~~ B /\\ B e. Fin ) -> "
         f"{F1O} )"),
        ("g", "syl3anc", "k2 h f g0"),
        ("e", "ex", "g"),
        ("qed", "impbid", "d e"),
    ],
)

T3 = f"( B e. Fin /\\ {F1} /\\ {HB} <_ {HA} )"
f1hashlef1o = thm(
    "f1hashlef1o", "Finset.surjOn__of__injOn__of__card__le", FC,
    "A one-to-one function into a finite set that is no larger than its "
    "domain is a bijection.  Compare ~ f1finf1o .",
    T3, F1O,
    [
        ("k1", "simp1", "", f"|- ( {T3} -> B e. Fin )"),
        ("k2", "simp2", "", f"|- ( {T3} -> {F1} )"),
        ("k3", "simp3", "", f"|- ( {T3} -> {HB} <_ {HA} )"),
        ("f0", "f1fi", "", f"|- ( ( B e. Fin /\\ {F1} ) -> A e. Fin )"),
        ("f", "syl2anc", "k1 k2 f0"),
        ("d0", "f1domg", "", f"|- ( B e. Fin -> ( {F1} -> A ~<_ B ) )"),
        ("d", "sylc", "k1 k2 d0"),
        ("l0", "hashdom", "", f"|- ( ( A e. Fin /\\ B e. Fin ) -> "
         f"( {HA} <_ {HB} <-> A ~<_ B ) )"),
        ("l1", "syl2anc", "f k1 l0"),
        ("l", "mpbird", "d l1"),
        *num("ra", "A", T3, "f"),
        *num("rb", "B", T3, "k1"),
        ("q0", "letri3d", "ra rb", f"|- ( {T3} -> ( {EQ} <-> "
         f"( {HA} <_ {HB} /\\ {HB} <_ {HA} ) ) )"),
        ("q", "mpbir2and", "l k3 q0"),
        ("h0", "hashen", "", f"|- ( ( A e. Fin /\\ B e. Fin ) -> "
         f"( {EQ} <-> A ~~ B ) )"),
        ("h1", "syl2anc", "f k1 h0"),
        ("h", "mpbid", "q h1"),
        ("g0", "f1finf1o", "", f"|- ( ( A ~~ B /\\ B e. Fin ) -> "
         f"( {F1} <-> {F1O} ) )"),
        ("g1", "syl2anc", "h k1 g0"),
        ("qed", "mpbid", "k2 g1"),
    ],
)

T4 = f"( A e. Fin /\\ {FO} /\\ {HA} <_ {HB} )"
fohashlef1o = thm(
    "fohashlef1o", "Finset.injOn__of__surjOn__of__card__le", FC,
    "A function from a finite set onto a set that is no smaller than its "
    "domain is a bijection.  Compare ~ fofinf1o .",
    T4, F1O,
    [
        ("k1", "simp1", "", f"|- ( {T4} -> A e. Fin )"),
        ("k2", "simp2", "", f"|- ( {T4} -> {FO} )"),
        ("k3", "simp3", "", f"|- ( {T4} -> {HA} <_ {HB} )"),
        ("f0", "fofi", "", f"|- ( ( A e. Fin /\\ {FO} ) -> B e. Fin )"),
        ("f", "syl2anc", "k1 k2 f0"),
        ("d0", "fodomfi", "", f"|- ( ( A e. Fin /\\ {FO} ) -> B ~<_ A )"),
        ("d", "syl2anc", "k1 k2 d0"),
        ("l0", "hashdom", "", f"|- ( ( B e. Fin /\\ A e. Fin ) -> "
         f"( {HB} <_ {HA} <-> B ~<_ A ) )"),
        ("l1", "syl2anc", "f k1 l0"),
        ("l", "mpbird", "d l1"),
        *num("ra", "A", T4, "k1"),
        *num("rb", "B", T4, "f"),
        ("q0", "letri3d", "ra rb", f"|- ( {T4} -> ( {EQ} <-> "
         f"( {HA} <_ {HB} /\\ {HB} <_ {HA} ) ) )"),
        ("q", "mpbir2and", "k3 l q0"),
        ("h0", "hashen", "", f"|- ( ( A e. Fin /\\ B e. Fin ) -> "
         f"( {EQ} <-> A ~~ B ) )"),
        ("h1", "syl2anc", "k1 f h0"),
        ("h", "mpbid", "q h1"),
        ("g0", "fofinf1o", "", f"|- ( ( {FO} /\\ A ~~ B /\\ B e. Fin ) -> "
         f"{F1O} )"),
        ("qed", "syl3anc", "k2 h f g0"),
    ],
)

P = "( A e. Fin /\\ B e. Fin )"
U, I = H("( A u. B )"), H("( A i^i B )")
SUM = f"( {HA} + {HB} )"
hashuneqb = thm(
    "hashuneqb", "Finset.card__union__eq__card__add__card", FC,
    "The size of the union of two finite sets is the sum of their sizes "
    "iff they are disjoint.  Compare ~ hashun and ~ hashuninadd .",
    P, f"( {U} = {SUM} <-> ( A i^i B ) = (/) )",
    [
        ("u", "hashuninadd", "", f"|- ( {P} -> ( {U} + {I} ) = {SUM} )"),
        ("u1", "eqcomd", "u", f"|- ( {P} -> {SUM} = ( {U} + {I} ) )"),
        ("u2", "eqeq2d", "u1", f"|- ( {P} -> ( {U} = {SUM} <-> "
         f"{U} = ( {U} + {I} ) ) )"),
        ("c", "eqcom", "", f"|- ( {U} = ( {U} + {I} ) <-> "
         f"( {U} + {I} ) = {U} )"),
        ("fu0", "unfi", "", f"|- ( {P} -> ( A u. B ) e. Fin )"),
        *num("cu", "( A u. B )", P, "fu0", "CC"),
        ("fa", "simpl", "", f"|- ( {P} -> A e. Fin )"),
        ("fi0", "infi", "", "|- ( A e. Fin -> ( A i^i B ) e. Fin )"),
        ("fi", "syl", "fa fi0"),
        *num("ci", "( A i^i B )", P, "fi", "CC"),
        ("z0", "addid0", "", f"|- ( ( {U} e. CC /\\ {I} e. CC ) -> "
         f"( ( {U} + {I} ) = {U} <-> {I} = 0 ) )"),
        ("z", "syl2anc", "cu ci z0"),
        ("y", "bitrid", "c z", f"|- ( {P} -> ( {U} = ( {U} + {I} ) <-> "
         f"{I} = 0 ) )"),
        ("e0", "hasheq0", "", f"|- ( ( A i^i B ) e. Fin -> "
         f"( {I} = 0 <-> ( A i^i B ) = (/) ) )"),
        ("e", "syl", "fi e0"),
        ("x", "bitrd", "u2 y"),
        ("qed", "bitrd", "x e"),
    ],
)

T7 = "( A e. Fin /\\ B e. Fin /\\ ( A i^i B ) =/= (/) )"
hashunlt = thm(
    "hashunlt", "Set.ncard__union__lt", SC,
    "The union of two finite sets that meet is smaller than the sum of "
    "their sizes.  Compare ~ hashun2 and ~ hashuneqb .",
    T7, f"{U} < {SUM}",
    [
        ("k1", "simp1", "", f"|- ( {T7} -> A e. Fin )"),
        ("k2", "simp2", "", f"|- ( {T7} -> B e. Fin )"),
        ("k3", "simp3", "", f"|- ( {T7} -> ( A i^i B ) =/= (/) )"),
        ("l0", "hashun2", "", f"|- ( {P} -> {U} <_ {SUM} )"),
        ("l", "syl2anc", "k1 k2 l0"),
        ("b0", "hashuneqb", "", f"|- ( {P} -> ( {U} = {SUM} <-> "
         "( A i^i B ) = (/) ) )"),
        ("b1", "syl2anc", "k1 k2 b0"),
        ("b2", "necon3bid", "b1", f"|- ( {T7} -> ( {U} =/= {SUM} <-> "
         "( A i^i B ) =/= (/) ) )"),
        ("b3", "mpbird", "k3 b2"),
        ("b", "necomd", "b3", f"|- ( {T7} -> {SUM} =/= {U} )"),
        ("fu0", "unfi", "", f"|- ( {P} -> ( A u. B ) e. Fin )"),
        ("fu", "syl2anc", "k1 k2 fu0"),
        *num("ru", "( A u. B )", T7, "fu"),
        *num("ra", "A", T7, "k1"),
        *num("rb", "B", T7, "k2"),
        ("rs", "readdcld", "ra rb", f"|- ( {T7} -> {SUM} e. RR )"),
        ("t", "ltlend", "ru rs", f"|- ( {T7} -> ( {U} < {SUM} <-> "
         f"( {U} <_ {SUM} /\\ {SUM} =/= {U} ) ) )"),
        ("qed", "mpbir2and", "l b t"),
    ],
)

RI = "( _I |` A )"
DRI = "dom ( _I |` A )"
hashresi = thm(
    "hashresi", "Finset.diag__card", FP,
    "The diagonal ` ( _I |`` A ) ` of a set has the size of the set.",
    "A e. V", f"{H(RI)} = {HA}",
    [
        ("e", "resiexg", "", f"|- ( A e. V -> {RI} e. _V )"),
        ("f0", "funi", "", "|- Fun _I"),
        ("f2", "funres", "", f"|- ( Fun _I -> Fun {RI} )"),
        ("f1", "ax-mp", "f0 f2"),
        ("f", "a1i", "f1", f"|- ( A e. V -> Fun {RI} )"),
        ("h0", "hashfundm", "", f"|- ( ( {RI} e. _V /\\ Fun {RI} ) -> "
         f"{H(RI)} = {H(DRI)} )"),
        ("h", "syl2anc", "e f h0"),
        ("d0", "dmresi", "", f"|- dom {RI} = A"),
        ("d", "fveq2i", "d0", f"|- {H(DRI)} = {HA}"),
        ("qed", "eqtrdi", "h d"),
    ],
)

XA = "( A X. A )"
DXI = f"( {XA} \\ _I )"
IXI = f"( {XA} i^i _I )"
hashxpdifi = thm(
    "hashxpdifi", "Finset.offDiag__card", FP,
    "The off-diagonal part of the square of a finite set has size the "
    "square of its size minus its size.  Compare ~ hashresi .",
    "A e. Fin", f"{H(DXI)} = "
    f"( ( {HA} x. {HA} ) - {HA} )",
    [
        ("x0", "xpfi", "", f"|- ( ( A e. Fin /\\ A e. Fin ) -> "
         f"{XA} e. Fin )"),
        ("x", "anidms", "x0"),
        ("d0", "hashdif", "", f"|- ( {XA} e. Fin -> "
         f"{H(DXI)} = "
         f"( {H(XA)} - {H(IXI)} ) )"),
        ("d", "syl", "x d0"),
        ("i1", "incom", "", f"|- ( {XA} i^i _I ) = ( _I i^i {XA} )"),
        ("i2", "idinxpres", "", f"|- ( _I i^i {XA} ) = "
         "( _I |` ( A i^i A ) )"),
        ("i3", "inidm", "", "|- ( A i^i A ) = A"),
        ("i4", "reseq2i", "i3", f"|- ( _I |` ( A i^i A ) ) = {RI}"),
        ("i5", "eqtri", "i1 i2"),
        ("i6", "eqtri", "i5 i4"),
        ("i7", "fveq2i", "i6", f"|- {H(IXI)} = "
         f"{H(RI)}"),
        ("r", "hashresi", "", f"|- ( A e. Fin -> {H(RI)} = {HA} )"),
        ("i", "eqtrid", "i7 r", f"|- ( A e. Fin -> "
         f"{H(IXI)} = {HA} )"),
        ("p0", "hashxp", "", f"|- ( ( A e. Fin /\\ A e. Fin ) -> "
         f"{H(XA)} = ( {HA} x. {HA} ) )"),
        ("p", "anidms", "p0"),
        ("o", "oveq12d", "p i", f"|- ( A e. Fin -> "
         f"( {H(XA)} - {H(IXI)} ) = "
         f"( ( {HA} x. {HA} ) - {HA} ) )"),
        ("qed", "eqtrd", "d o"),
    ],
)

T10 = "( A e. Fin /\\ X e. ( V \\ A ) /\\ Y e. A )"
DY = "( A \\ { Y } )"
DU = f"( {DY} u. {{ X }} )"
hashdifsnun = thm(
    "hashdifsnun", "Set.ncard__exchange", SC,
    "Exchanging an element of a finite set for an element outside it "
    "keeps the size.  Compare ~ hashunsng and ~ hashdifsn .",
    T10, f"{H(DU)} = {HA}",
    [
        ("k1", "simp1", "", f"|- ( {T10} -> A e. Fin )"),
        ("k2", "simp2", "", f"|- ( {T10} -> X e. ( V \\ A ) )"),
        ("k3", "simp3", "", f"|- ( {T10} -> Y e. A )"),
        ("xv0", "eldifi", "", "|- ( X e. ( V \\ A ) -> X e. V )"),
        ("xv", "syl", "k2 xv0"),
        ("xn0", "eldifn", "", "|- ( X e. ( V \\ A ) -> -. X e. A )"),
        ("xn", "syl", "k2 xn0"),
        ("xd0", "eldifi", "", f"|- ( X e. {DY} -> X e. A )"),
        ("xd1", "con3i", "xd0", f"|- ( -. X e. A -> -. X e. {DY} )"),
        ("xd", "syl", "xn xd1"),
        ("df0", "diffi", "", f"|- ( A e. Fin -> {DY} e. Fin )"),
        ("df", "syl", "k1 df0"),
        ("u0", "hashunsng", "", f"|- ( X e. V -> ( ( {DY} e. Fin /\\ "
         f"-. X e. {DY} ) -> {H(DU)} = ( {H(DY)} + 1 ) ) )"),
        ("u1", "syl", "xv u0"),
        ("u2", "jca", "df xd"),
        ("u", "mpd", "u2 u1"),
        ("s0", "hashdifsn", "", f"|- ( ( A e. Fin /\\ Y e. A ) -> "
         f"{H(DY)} = ( {HA} - 1 ) )"),
        ("s", "syl2anc", "k1 k3 s0"),
        ("s1", "oveq1d", "s", f"|- ( {T10} -> ( {H(DY)} + 1 ) = "
         f"( ( {HA} - 1 ) + 1 ) )"),
        *num("ca", "A", T10, "k1", "CC"),
        ("c1", "1cnd", "", f"|- ( {T10} -> 1 e. CC )"),
        ("n", "npcand", "ca c1", f"|- ( {T10} -> ( ( {HA} - 1 ) + 1 ) = "
         f"{HA} )"),
        ("v", "eqtrd", "u s1"),
        ("qed", "eqtrd", "v n"),
    ],
)

SI = "( { X } i^i A )"
hashsninle1 = dict(
    label="hashsninle1", lean="Finset.card__singleton__inter", module=FC,
    text="The intersection of a singleton with a class has at most one "
    "element.  Compare ~ hashsnle1 .",
    hyps=[], concl=f"|- {H(SI)} <_ 1",
    steps=[
        ("s0", "hashsnlei", "",
         "|- ( { X } e. Fin /\\ ( # ` { X } ) <_ 1 )"),
        ("sf", "simpli", "s0"),
        ("s1", "simpri", "s0"),
        ("i0", "infi", "", f"|- ( {{ X }} e. Fin -> {SI} e. Fin )"),
        ("i", "ax-mp", "sf i0"),
        ("h0", "hashcl", "", f"|- ( {SI} e. Fin -> {H(SI)} e. NN0 )"),
        ("h1", "ax-mp", "i h0"),
        ("r1", "nn0rei", "h1"),
        ("g0", "hashcl", "", "|- ( { X } e. Fin -> ( # ` { X } ) e. NN0 )"),
        ("g1", "ax-mp", "sf g0"),
        ("r2", "nn0rei", "g1"),
        ("r3", "1re", "", "|- 1 e. RR"),
        ("e", "snex", "", "|- { X } e. _V"),
        ("ss", "inss1", "", f"|- {SI} C_ {{ X }}"),
        ("l0", "hashss", "", f"|- ( ( {{ X }} e. _V /\\ {SI} C_ {{ X }} ) "
         f"-> {H(SI)} <_ ( # ` {{ X }} ) )"),
        ("l", "mp2an", "e ss l0"),
        ("t", "letri", "r1 r2 r3", f"|- ( ( {H(SI)} <_ ( # ` {{ X }} ) /\\ "
         f"( # ` {{ X }} ) <_ 1 ) -> {H(SI)} <_ 1 )"),
        ("qed", "mp2an", "l s1 t"),
    ],
)

T12 = "( A e. Fin /\\ B C_ A )"
DAB = H("( A \\ B )")
hashssdiflt = thm(
    "hashssdiflt", "Finset.card__compl__lt__iff__nonempty", FTC,
    "The difference of a finite set and a subclass is smaller than the "
    "set iff the subclass is nonempty.  Compare ~ hashssdif .",
    T12, f"( {DAB} < {HA} <-> B =/= (/) )",
    [
        ("d", "hashssdif", "", f"|- ( {T12} -> {DAB} = ( {HA} - {HB} ) )"),
        ("d1", "breq1d", "d", f"|- ( {T12} -> ( {DAB} < {HA} <-> "
         f"( {HA} - {HB} ) < {HA} ) )"),
        ("k1", "simpl", "", f"|- ( {T12} -> A e. Fin )"),
        ("k2", "simpr", "", f"|- ( {T12} -> B C_ A )"),
        ("fb0", "ssfi", "", "|- ( ( A e. Fin /\\ B C_ A ) -> B e. Fin )"),
        ("fb", "syl2anc", "k1 k2 fb0"),
        *num("ra", "A", T12, "k1"),
        *num("rb", "B", T12, "fb"),
        ("p0", "ltsubpos", "", f"|- ( ( {HB} e. RR /\\ {HA} e. RR ) -> "
         f"( 0 < {HB} <-> ( {HA} - {HB} ) < {HA} ) )"),
        ("p", "syl2anc", "rb ra p0"),
        ("n0", "hashneq0", "", f"|- ( B e. Fin -> ( 0 < {HB} <-> "
         "B =/= (/) ) )"),
        ("n", "syl", "fb n0"),
        ("m", "bitr3d", "p n"),
        ("qed", "bitrd", "d1 m"),
    ],
)

ALL = [
    f1ohasheq, f1ohashf1b, f1ohashfob, f1hashlef1o, fohashlef1o,
    hashuneqb, hashunlt, hashresi, hashxpdifi, hashdifsnun, hashsninle1,
    hashssdiflt,
]
