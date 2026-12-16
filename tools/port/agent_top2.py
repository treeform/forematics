"""Interior and closure in a topology, second pass, from Mathlib."""
AUTHOR = "opus"
CLOS = "Mathlib.Topology.Closure"
NBHD = "Mathlib.Topology.Neighborhoods"
HX = ("1", "|- X = U. J")
H2 = "( J e. Top /\\ S C_ X )"
H3 = "( J e. Top /\\ A C_ X /\\ B C_ X )"


def i(x):
    """Returns the interior of a set."""
    return f"( ( int ` J ) ` {x} )"


def k(x):
    """Returns the closure of a set."""
    return f"( ( cls ` J ) ` {x} )"


def thm(label, lean, text, concl, steps, module=CLOS, hyps=None, dv=None):
    """Packs one theorem with the hypothesis X = U. J."""
    d = dict(
        label=label, lean=lean, module=module, text=text,
        hyps=hyps or [HX], concl=f"|- {concl}", steps=steps,
    )
    if dv:
        d["dvlines"] = dv
    return d


J3 = [
    ("j", "simp1", "", f"|- ( {H3} -> J e. Top )"),
    ("ax", "simp2", "", f"|- ( {H3} -> A C_ X )"),
    ("bx", "simp3", "", f"|- ( {H3} -> B C_ X )"),
]

ntrundif2 = thm(
    "ntrundif2", "interior__union__inter__interior__compl__right__subset",
    "The interior of a union, intersected with the interior of the "
    "complement of the second set, is included in the interior of the "
    "first set.  Compare ~ ntrundif .",
    f"( {H3} -> ( {i('( A u. B )')} i^i {i('( X \\ B )')} ) C_ {i('A')} )",
    [
        ("a", "ntrundif", "1", f"|- ( ( J e. Top /\\ B C_ X /\\ A C_ X ) -> "
         f"( {i('( B u. A )')} i^i {i('( X \\ B )')} ) C_ {i('A')} )"),
        ("b", "3com23", "a"),
        ("c", "uncom", "", "|- ( A u. B ) = ( B u. A )"),
        ("d", "fveq2i", "c", f"|- {i('( A u. B )')} = {i('( B u. A )')}"),
        ("e", "ineq1i", "d", f"|- ( {i('( A u. B )')} i^i "
         f"{i('( X \\ B )')} ) = ( {i('( B u. A )')} i^i "
         f"{i('( X \\ B )')} )"),
        ("qed", "eqsstrid", "e b"),
    ],
)

IS = i("S")
C4 = f"( ( ( {H2} /\\ {IS} C_ T ) /\\ o e. J ) /\\ o C_ S )"
B4 = f"( {H2} /\\ A. o e. J ( o C_ S -> o C_ T ) )"
ntrssopn = thm(
    "ntrssopn", "interior__subset__iff",
    "The interior of a set is included in another set iff every open set "
    "included in the first set is included in the second.  Compare "
    "~ ntrssex .",
    f"( {H2} -> ( {IS} C_ T <-> A. o e. J ( o C_ S -> o C_ T ) ) )",
    [
        ("a1", "simplll", "", f"|- ( {C4} -> {H2} )"),
        ("a2", "simplr", "", f"|- ( {C4} -> o e. J )"),
        ("a3", "simpr", "", f"|- ( {C4} -> o C_ S )"),
        ("a4", "jca", "a2 a3"),
        ("a5", "ssntr", "1", f"|- ( ( {H2} /\\ ( o e. J /\\ o C_ S ) ) -> "
         f"o C_ {IS} )"),
        ("a6", "syl2anc", "a1 a4 a5"),
        ("a7", "simpllr", "", f"|- ( {C4} -> {IS} C_ T )"),
        ("a8", "sstrd", "a6 a7"),
        ("a9", "ex", "a8"),
        ("a10", "ralrimiva", "a9"),
        ("a", "ex", "a10"),
        ("h1", "sseq1", "", f"|- ( o = {IS} -> ( o C_ S <-> {IS} C_ S ) )"),
        ("h2", "sseq1", "", f"|- ( o = {IS} -> ( o C_ T <-> {IS} C_ T ) )"),
        ("h", "imbi12d", "h1 h2"),
        ("b1", "rspcv", "h", f"|- ( {IS} e. J -> ( A. o e. J ( o C_ S -> "
         f"o C_ T ) -> ( {IS} C_ S -> {IS} C_ T ) ) )"),
        ("b2", "ntropn", "1", f"|- ( {H2} -> {IS} e. J )"),
        ("b3", "syl", "b2 b1"),
        ("b4", "ntrss2", "1", f"|- ( {H2} -> {IS} C_ S )"),
        ("b", "mpid", "b4 b3"),
        ("qed", "impbid", "a b"),
    ],
    dv=["$d o J $.", "$d o S $.", "$d o T $.", "$d o X $."],
)

MPT = "( x e. ~P X |-> U. ( J i^i ~P x ) )"
ntrfn = thm(
    "ntrfn", None,
    "The interior function of a topology is a function on the subsets of "
    "the base set.  Compare ~ clsf .",
    "( J e. Top -> ( int ` J ) Fn ~P X )",
    [
        ("a", "vpwex", "", "|- ~P x e. _V"),
        ("b", "inex2", "a", "|- ( J i^i ~P x ) e. _V"),
        ("c", "uniex", "b"),
        ("e", "eqid", "", f"|- {MPT} = {MPT}"),
        ("d", "fnmpti", "c e"),
        ("f", "ntrfval", "1", f"|- ( J e. Top -> ( int ` J ) = {MPT} )"),
        ("g", "fneq1d", "f", f"|- ( J e. Top -> ( ( int ` J ) Fn ~P X <-> "
         f"{MPT} Fn ~P X ) )"),
        ("qed", "mpbiri", "d g"),
    ],
    dv=["$d x J $.", "$d x X $."],
)

RI = "ran ( int ` J )"
CX = "( J e. Top /\\ x e. ~P X )"
CY = "( J e. Top /\\ x e. J )"
ntrrnopn = thm(
    "ntrrnopn", None,
    "The open sets of a topology are exactly the interiors of subsets of "
    "the base set.  Compare ~ ntropn and ~ isopn3i .",
    f"( J e. Top -> {RI} = J )",
    [
        ("fn", "ntrfn", "1"),
        ("a1", "simpl", "", f"|- ( {CX} -> J e. Top )"),
        ("a2", "simpr", "", f"|- ( {CX} -> x e. ~P X )"),
        ("a3", "elpwid", "a2"),
        ("a4", "ntropn", "1", f"|- ( ( J e. Top /\\ x C_ X ) -> "
         f"{i('x')} e. J )"),
        ("a5", "syl2anc", "a1 a3 a4"),
        ("a6", "ralrimiva", "a5"),
        ("a7", "fnfvrnss", "", f"|- ( ( ( int ` J ) Fn ~P X /\\ "
         f"A. x e. ~P X {i('x')} e. J ) -> {RI} C_ J )"),
        ("le", "syl2anc", "fn a6 a7"),
        ("b1", "simpl", "", f"|- ( {CY} -> J e. Top )"),
        ("b2", "simpr", "", f"|- ( {CY} -> x e. J )"),
        ("b3", "isopn3i", "", f"|- ( {CY} -> {i('x')} = x )"),
        ("b4", "eltopss", "1", f"|- ( {CY} -> x C_ X )"),
        ("b5", "velpw", "", "|- ( x e. ~P X <-> x C_ X )"),
        ("b6", "sylibr", "b4 b5"),
        ("b7", "adantr", "fn", f"|- ( {CY} -> ( int ` J ) Fn ~P X )"),
        ("b8", "fnfvelrn", "", f"|- ( ( ( int ` J ) Fn ~P X /\\ "
         f"x e. ~P X ) -> {i('x')} e. {RI} )"),
        ("b9", "syl2anc", "b7 b6 b8"),
        ("b10", "eqeltrrd", "b3 b9"),
        ("b11", "ex", "b10"),
        ("ge", "ssrdv", "b11"),
        ("qed", "eqssd", "le ge"),
    ],
    dv=["$d x J $.", "$d x X $."],
)

RC = "ran ( cls ` J )"
CL = "( Clsd ` J )"
CZ = f"( J e. Top /\\ x e. {CL} )"
clsrncld = thm(
    "clsrncld", None,
    "The closed sets of a topology are exactly the closures of subsets of "
    "the base set.  Compare ~ clsf and ~ cldcls .",
    f"( J e. Top -> {RC} = {CL} )",
    [
        ("f", "clsf", "1"),
        ("fn0", "ffn", "", f"|- ( ( cls ` J ) : ~P X --> {CL} -> "
         f"( cls ` J ) Fn ~P X )"),
        ("fn", "syl", "f fn0"),
        ("le0", "frn", "", f"|- ( ( cls ` J ) : ~P X --> {CL} -> "
         f"{RC} C_ {CL} )"),
        ("le", "syl", "f le0"),
        ("b2", "simpr", "", f"|- ( {CZ} -> x e. {CL} )"),
        ("b30", "cldcls", "", f"|- ( x e. {CL} -> {k('x')} = x )"),
        ("b3", "syl", "b2 b30"),
        ("b40", "cldss", "1", f"|- ( x e. {CL} -> x C_ X )"),
        ("b4", "syl", "b2 b40"),
        ("b5", "velpw", "", "|- ( x e. ~P X <-> x C_ X )"),
        ("b6", "sylibr", "b4 b5"),
        ("b7", "adantr", "fn", f"|- ( {CZ} -> ( cls ` J ) Fn ~P X )"),
        ("b8", "fnfvelrn", "", f"|- ( ( ( cls ` J ) Fn ~P X /\\ "
         f"x e. ~P X ) -> {k('x')} e. {RC} )"),
        ("b9", "syl2anc", "b7 b6 b8"),
        ("b10", "eqeltrrd", "b3 b9"),
        ("b11", "ex", "b10"),
        ("ge", "ssrdv", "b11"),
        ("qed", "eqssd", "le ge"),
    ],
    dv=["$d x J $.", "$d x X $."],
)

QDV = ["$d x y J $.", "$d x y X $.", "$d x ps $.", "$d y ph $."]


def quant(label, lean, text, q, fn, rn, base, ran, dom):
    """Returns a quantifier transfer theorem through ralrn or rexrn."""
    f = f"( {fn} ` J )"
    hyp = ("2", f"|- ( x = ( {f} ` y ) -> ( ph <-> ps ) )")
    return thm(
        label, lean, text,
        f"( J e. Top -> ( {q} x e. {base} ph <-> {q} y e. ~P X ps ) )",
        dom + [
            ("b", q == "A." and "ralrn" or "rexrn", "2",
             f"|- ( {f} Fn ~P X -> ( {q} x e. ran {f} ph <-> "
             f"{q} y e. ~P X ps ) )"),
            ("c", "syl", "fn b"),
            ("d", rn, "1"),
            ("e", q == "A." and "raleqdv" or "rexeqdv", "d",
             f"|- ( J e. Top -> ( {q} x e. ran {f} ph <-> "
             f"{q} x e. {base} ph ) )"),
            ("qed", "bitr3d", "e c"),
        ],
        hyps=[HX, hyp], dv=QDV,
    )


NTRFN = [("fn", "ntrfn", "1")]
CLSFN = [
    ("f", "clsf", "1"),
    ("fn0", "ffn", "", f"|- ( ( cls ` J ) : ~P X --> {CL} -> "
     f"( cls ` J ) Fn ~P X )"),
    ("fn", "syl", "f fn0"),
]
opnralntr = quant(
    "opnralntr", "forall__isOpen__iff",
    "A property holds for all open sets iff it holds for the interiors of "
    "all subsets.", "A.", "int", "ntrrnopn", "J", RI, NTRFN,
)
opnrexntr = quant(
    "opnrexntr", "exists__isOpen__iff",
    "A property holds for some open set iff it holds for the interior of "
    "some subset.", "E.", "int", "ntrrnopn", "J", RI, NTRFN,
)
cldralcls = quant(
    "cldralcls", "forall__isClosed__iff",
    "A property holds for all closed sets iff it holds for the closures of "
    "all subsets.", "A.", "cls", "clsrncld", CL, RC, CLSFN,
)
cldrexcls = quant(
    "cldrexcls", "exists__isClosed__iff",
    "A property holds for some closed set iff it holds for the closure of "
    "some subset.", "E.", "cls", "clsrncld", CL, RC, CLSFN,
)


CLD = "( Clsd ` J )"
GC = f"( C e. {CLD} /\\ T C_ X )"
UC = i("( C u. T )")
IT = i("T")
ntruncld = thm(
    "ntruncld", "IsClosed.interior__union__left",
    "The interior of the union of a closed set and another set is included "
    "in the union of the closed set and the interior of the other set.",
    f"( {GC} -> {UC} C_ ( C u. {IT} ) )",
    [
        ("c", "simpl", "", f"|- ( {GC} -> C e. {CLD} )"),
        ("t", "simpr", "", f"|- ( {GC} -> T C_ X )"),
        ("j0", "cldrcl", "", f"|- ( C e. {CLD} -> J e. Top )"),
        ("j", "syl", "c j0"),
        ("cx0", "cldss", "1", f"|- ( C e. {CLD} -> C C_ X )"),
        ("cx", "syl", "c cx0"),
        ("ux", "unssd", "cx t"),
        ("uo0", "ntropn", "1", f"|- ( ( J e. Top /\\ ( C u. T ) C_ X ) -> "
         f"{UC} e. J )"),
        ("uo", "syl2anc", "j ux uo0"),
        ("do0", "difopn", "1", f"|- ( ( {UC} e. J /\\ C e. {CLD} ) -> "
         f"( {UC} \\ C ) e. J )"),
        ("do", "syl2anc", "uo c do0"),
        ("us0", "ntrss2", "1", f"|- ( ( J e. Top /\\ ( C u. T ) C_ X ) -> "
         f"{UC} C_ ( C u. T ) )"),
        ("us", "syl2anc", "j ux us0"),
        ("ud", "ssundif", "", f"|- ( {UC} C_ ( C u. T ) <-> "
         f"( {UC} \\ C ) C_ T )"),
        ("ud2", "sylib", "us ud"),
        ("n0", "ssntr", "1", f"|- ( ( ( J e. Top /\\ T C_ X ) /\\ "
         f"( ( {UC} \\ C ) e. J /\\ ( {UC} \\ C ) C_ T ) ) -> "
         f"( {UC} \\ C ) C_ {IT} )"),
        ("n", "syl22anc", "j t do ud2 n0"),
        ("q", "ssundif", "", f"|- ( {UC} C_ ( C u. {IT} ) <-> "
         f"( {UC} \\ C ) C_ {IT} )"),
        ("qed", "sylibr", "n q"),
    ],
    module=NBHD,
)

G2 = f"( S C_ X /\\ C e. {CLD} )"
ntruncld2 = thm(
    "ntruncld2", "IsClosed.interior__union__right",
    "The interior of the union of a set and a closed set is included in the "
    "union of the interior of the set and the closed set.  Compare "
    "~ ntruncld .",
    f"( {G2} -> {i('( S u. C )')} C_ ( {IS} u. C ) )",
    [
        ("a", "ntruncld", "1", f"|- ( ( C e. {CLD} /\\ S C_ X ) -> "
         f"{i('( C u. S )')} C_ ( C u. {IS} ) )"),
        ("b", "ancoms", "a"),
        ("u1", "uncom", "", "|- ( S u. C ) = ( C u. S )"),
        ("u2", "fveq2i", "u1", f"|- {i('( S u. C )')} = {i('( C u. S )')}"),
        ("c", "eqsstrid", "u2 b"),
        ("u3", "uncom", "", f"|- ( C u. {IS} ) = ( {IS} u. C )"),
        ("qed", "sseqtrdi", "c u3"),
    ],
    module=NBHD,
)

G0 = f"( C e. {CLD} /\\ T C_ X /\\ {IT} = (/) )"
IC = i("C")
ntrun0cld = thm(
    "ntrun0cld", "interior__union__isClosed__of__interior__empty",
    "Adding a set with empty interior to a closed set does not change the "
    "interior.  Compare ~ ntruncld .",
    f"( {G0} -> {UC} = {IC} )",
    [
        ("c", "simp1", "", f"|- ( {G0} -> C e. {CLD} )"),
        ("t", "simp2", "", f"|- ( {G0} -> T C_ X )"),
        ("e", "simp3", "", f"|- ( {G0} -> {IT} = (/) )"),
        ("j0", "cldrcl", "", f"|- ( C e. {CLD} -> J e. Top )"),
        ("j", "syl", "c j0"),
        ("cx0", "cldss", "1", f"|- ( C e. {CLD} -> C C_ X )"),
        ("cx", "syl", "c cx0"),
        ("ux", "unssd", "cx t"),
        ("a", "ntruncld", "1", f"|- ( {GC} -> {UC} C_ ( C u. {IT} ) )"),
        ("a1", "syl2anc", "c t a"),
        ("b", "uneq2d", "e", f"|- ( {G0} -> ( C u. {IT} ) = "
         "( C u. (/) ) )"),
        ("b2", "un0", "", "|- ( C u. (/) ) = C"),
        ("b3", "eqtrdi", "b b2"),
        ("a2", "sseqtrd", "a1 b3"),
        ("uo0", "ntropn", "1", f"|- ( ( J e. Top /\\ ( C u. T ) C_ X ) -> "
         f"{UC} e. J )"),
        ("uo", "syl2anc", "j ux uo0"),
        ("le0", "ssntr", "1", f"|- ( ( ( J e. Top /\\ C C_ X ) /\\ "
         f"( {UC} e. J /\\ {UC} C_ C ) ) -> {UC} C_ {IC} )"),
        ("le", "syl22anc", "j cx uo a2 le0"),
        ("s", "ssun1", "", "|- C C_ ( C u. T )"),
        ("sa", "a1i", "s", f"|- ( {G0} -> C C_ ( C u. T ) )"),
        ("ge0", "ntrss", "1", f"|- ( ( J e. Top /\\ ( C u. T ) C_ X /\\ "
         f"C C_ ( C u. T ) ) -> {IC} C_ {UC} )"),
        ("ge", "syl3anc", "j ux sa ge0"),
        ("qed", "eqssd", "le ge"),
    ],
)

G = "( J e. Top /\\ S C_ X /\\ O e. J )"
KS = k("S")
E = f"( {G} /\\ x e. ( {KS} i^i O ) )"
clsinopnn0 = thm(
    "clsinopnn0", "closure__inter__open__nonempty__iff",
    "The closure of a set meets an open set iff the set itself meets it.  "
    "Compare ~ clsndisj .",
    f"( {G} -> ( ( {KS} i^i O ) =/= (/) <-> ( S i^i O ) =/= (/) ) )",
    [
        ("e1", "simpr", "", f"|- ( {E} -> x e. ( {KS} i^i O ) )"),
        ("e2", "elin", "", f"|- ( x e. ( {KS} i^i O ) <-> "
         f"( x e. {KS} /\\ x e. O ) )"),
        ("e3", "sylib", "e1 e2"),
        ("xk", "simpld", "e3"),
        ("xo", "simprd", "e3"),
        ("j", "simpl1", "", f"|- ( {E} -> J e. Top )"),
        ("sx", "simpl2", "", f"|- ( {E} -> S C_ X )"),
        ("o", "simpl3", "", f"|- ( {E} -> O e. J )"),
        ("cn0", "clsndisj", "1", f"|- ( ( ( J e. Top /\\ S C_ X /\\ "
         f"x e. {KS} ) /\\ ( O e. J /\\ x e. O ) ) -> "
         "( O i^i S ) =/= (/) )"),
        ("cn", "syl32anc", "j sx xk o xo cn0"),
        ("ic", "incom", "", "|- ( S i^i O ) = ( O i^i S )"),
        ("ic2", "neeq1i", "ic", "|- ( ( S i^i O ) =/= (/) <-> "
         "( O i^i S ) =/= (/) )"),
        ("a1", "sylibr", "cn ic2"),
        ("a2", "ex", "a1"),
        ("a3", "exlimdv", "a2", f"|- ( {G} -> ( E. x x e. ( {KS} i^i O ) "
         "-> ( S i^i O ) =/= (/) ) )"),
        ("a4", "n0", "", f"|- ( ( {KS} i^i O ) =/= (/) <-> "
         f"E. x x e. ( {KS} i^i O ) )"),
        ("a", "biimtrid", "a4 a3"),
        ("b1", "sscls", "1", f"|- ( {H2} -> S C_ {KS} )"),
        ("b2", "3adant3", "b1", f"|- ( {G} -> S C_ {KS} )"),
        ("b3", "ssrin", "", f"|- ( S C_ {KS} -> ( S i^i O ) C_ "
         f"( {KS} i^i O ) )"),
        ("b4", "syl", "b2 b3"),
        ("b5", "ssn0", "", f"|- ( ( ( S i^i O ) C_ ( {KS} i^i O ) /\\ "
         f"( S i^i O ) =/= (/) ) -> ( {KS} i^i O ) =/= (/) )"),
        ("b6", "sylan", "b4 b5"),
        ("b", "ex", "b6"),
        ("qed", "impbid", "a b"),
    ],
    dv=["$d x J $.", "$d x S $.", "$d x O $.", "$d x X $."],
)

clsinopn0 = thm(
    "clsinopn0", "Disjoint.closure__left",
    "If a set does not meet an open set, neither does its closure.  "
    "Compare ~ clsinopnn0 .",
    f"( ( {G} /\\ ( S i^i O ) = (/) ) -> ( {KS} i^i O ) = (/) )",
    [
        ("a", "clsinopnn0", "1", f"|- ( {G} -> ( ( {KS} i^i O ) =/= (/) <-> "
         "( S i^i O ) =/= (/) ) )"),
        ("b", "necon4bid", "a"),
        ("qed", "biimpar", "b"),
    ],
)

opnincls0 = thm(
    "opnincls0", "Disjoint.closure__right",
    "If an open set does not meet a set, it does not meet its closure.  "
    "Compare ~ clsinopn0 .",
    f"( ( {G} /\\ ( O i^i S ) = (/) ) -> ( O i^i {KS} ) = (/) )",
    [
        ("i1", "incom", "", "|- ( O i^i S ) = ( S i^i O )"),
        ("i2", "eqeq1i", "i1", "|- ( ( O i^i S ) = (/) <-> "
         "( S i^i O ) = (/) )"),
        ("i3", "anbi2i", "i2", f"|- ( ( {G} /\\ ( O i^i S ) = (/) ) <-> "
         f"( {G} /\\ ( S i^i O ) = (/) ) )"),
        ("a", "clsinopn0", "1", f"|- ( ( {G} /\\ ( S i^i O ) = (/) ) -> "
         f"( {KS} i^i O ) = (/) )"),
        ("b", "sylbi", "i3 a"),
        ("c", "incom", "", f"|- ( O i^i {KS} ) = ( {KS} i^i O )"),
        ("qed", "eqtrid", "c b"),
    ],
)

K2 = k("( O i^i S )")
D = "( X \\ O )"
opnincls = thm(
    "opnincls", "IsOpen.inter__closure",
    "The intersection of an open set and the closure of a set is included "
    "in the closure of their intersection.",
    f"( {G} -> ( O i^i {KS} ) C_ {K2} )",
    [
        ("j", "simp1", "", f"|- ( {G} -> J e. Top )"),
        ("sx", "simp2", "", f"|- ( {G} -> S C_ X )"),
        ("o", "simp3", "", f"|- ( {G} -> O e. J )"),
        ("dc0", "opncld", "1", f"|- ( ( J e. Top /\\ O e. J ) -> "
         f"{D} e. {CLD} )"),
        ("dc", "syl2anc", "j o dc0"),
        ("osx0", "inss2", "", "|- ( O i^i S ) C_ S"),
        ("osx", "sstrid", "osx0 sx"),
        ("kc0", "clscld", "1", f"|- ( ( J e. Top /\\ ( O i^i S ) C_ X ) -> "
         f"{K2} e. {CLD} )"),
        ("kc", "syl2anc", "j osx kc0"),
        ("cc0", "uncld", "", f"|- ( ( {D} e. {CLD} /\\ {K2} e. {CLD} ) -> "
         f"( {D} u. {K2} ) e. {CLD} )"),
        ("cc", "syl2anc", "dc kc cc0"),
        ("s1", "ssdifd", "sx", f"|- ( {G} -> ( S \\ O ) C_ {D} )"),
        ("s2a", "sscls", "1", f"|- ( ( J e. Top /\\ ( O i^i S ) C_ X ) -> "
         f"( O i^i S ) C_ {K2} )"),
        ("s2b", "syl2anc", "j osx s2a"),
        ("s2c", "incom", "", "|- ( S i^i O ) = ( O i^i S )"),
        ("s2", "eqsstrid", "s2c s2b"),
        ("s3", "unss12", "", f"|- ( ( ( S \\ O ) C_ {D} /\\ ( S i^i O ) "
         f"C_ {K2} ) -> ( ( S \\ O ) u. ( S i^i O ) ) C_ "
         f"( {D} u. {K2} ) )"),
        ("s4", "syl2anc", "s1 s2 s3"),
        ("s5", "inundif", "", "|- ( ( S i^i O ) u. ( S \\ O ) ) = S"),
        ("s6", "uncom", "", "|- ( ( S \\ O ) u. ( S i^i O ) ) = "
         "( ( S i^i O ) u. ( S \\ O ) )"),
        ("s7", "eqtri", "s6 s5"),
        ("s8", "eqsstrrid", "s7 s4"),
        ("k0", "clsss2", "1", f"|- ( ( ( {D} u. {K2} ) e. {CLD} /\\ "
         f"S C_ ( {D} u. {K2} ) ) -> {KS} C_ ( {D} u. {K2} ) )"),
        ("k1", "syl2anc", "cc s8 k0"),
        ("k2", "ssundif", "", f"|- ( {KS} C_ ( {D} u. {K2} ) <-> "
         f"( {KS} \\ {D} ) C_ {K2} )"),
        ("k3", "sylib", "k1 k2"),
        ("d1", "difdif2", "", f"|- ( {KS} \\ {D} ) = ( ( {KS} \\ X ) u. "
         f"( {KS} i^i O ) )"),
        ("d2", "clsss3", "1", f"|- ( {H2} -> {KS} C_ X )"),
        ("d3", "syl2anc", "j sx d2"),
        ("d4", "ssdif0", "", f"|- ( {KS} C_ X <-> ( {KS} \\ X ) = (/) )"),
        ("d5", "sylib", "d3 d4"),
        ("d6", "uneq1d", "d5", f"|- ( {G} -> ( ( {KS} \\ X ) u. "
         f"( {KS} i^i O ) ) = ( (/) u. ( {KS} i^i O ) ) )"),
        ("d7", "0un", "", f"|- ( (/) u. ( {KS} i^i O ) ) = "
         f"( {KS} i^i O )"),
        ("d8", "eqtrdi", "d6 d7"),
        ("d9", "eqtrid", "d1 d8"),
        ("d10", "incom", "", f"|- ( O i^i {KS} ) = ( {KS} i^i O )"),
        ("d11", "eqtr4di", "d9 d10"),
        ("qed", "eqsstrrd", "d11 k3"),
    ],
    module=NBHD,
)

clsinopn = thm(
    "clsinopn", "IsOpen.closure__inter",
    "The intersection of the closure of a set and an open set is included "
    "in the closure of their intersection.  Compare ~ opnincls .",
    f"( {G} -> ( {KS} i^i O ) C_ {k('( S i^i O )')} )",
    [
        ("a", "opnincls", "1", f"|- ( {G} -> ( O i^i {KS} ) C_ {K2} )"),
        ("i1", "incom", "", f"|- ( {KS} i^i O ) = ( O i^i {KS} )"),
        ("b", "eqsstrid", "i1 a"),
        ("i2", "incom", "", "|- ( O i^i S ) = ( S i^i O )"),
        ("i3", "fveq2i", "i2", f"|- {K2} = {k('( S i^i O )')}"),
        ("qed", "sseqtrdi", "b i3"),
    ],
    module=NBHD,
)

GT = "( J e. Top /\\ S C_ X /\\ T C_ X )"
KT = k("T")
OT = f"( X \\ {KT} )"
clsdifcls = thm(
    "clsdifcls", "closure__sdiff",
    "The closure of a set minus the closure of another set is included in "
    "the closure of the difference.",
    f"( {GT} -> ( {KS} \\ {KT} ) C_ {k('( S \\ T )')} )",
    [
        ("j", "simp1", "", f"|- ( {GT} -> J e. Top )"),
        ("sx", "simp2", "", f"|- ( {GT} -> S C_ X )"),
        ("tx", "simp3", "", f"|- ( {GT} -> T C_ X )"),
        ("o0", "cmclsopn", "1", f"|- ( ( J e. Top /\\ T C_ X ) -> "
         f"{OT} e. J )"),
        ("o", "syl2anc", "j tx o0"),
        ("a0", "clsinopn", "1", f"|- ( ( J e. Top /\\ S C_ X /\\ {OT} e. J "
         f") -> ( {KS} i^i {OT} ) C_ {k(f'( S i^i {OT} )')} )"),
        ("a", "syl3anc", "j sx o a0"),
        ("l1", "indif2", "", f"|- ( {KS} i^i {OT} ) = ( ( {KS} i^i X ) "
         f"\\ {KT} )"),
        ("l2", "clsss3", "1", f"|- ( {H2} -> {KS} C_ X )"),
        ("l3", "syl2anc", "j sx l2"),
        ("l4", "dfss2", "", f"|- ( {KS} C_ X <-> ( {KS} i^i X ) = {KS} )"),
        ("l5", "sylib", "l3 l4"),
        ("l6", "difeq1d", "l5", f"|- ( {GT} -> ( ( {KS} i^i X ) \\ {KT} ) "
         f"= ( {KS} \\ {KT} ) )"),
        ("l7", "eqtrid", "l1 l6"),
        ("b", "eqsstrrd", "l7 a"),
        ("r1", "indif2", "", f"|- ( S i^i {OT} ) = ( ( S i^i X ) "
         f"\\ {KT} )"),
        ("r2", "dfss2", "", "|- ( S C_ X <-> ( S i^i X ) = S )"),
        ("r3", "sylib", "sx r2"),
        ("r4", "difeq1d", "r3", f"|- ( {GT} -> ( ( S i^i X ) \\ {KT} ) = "
         f"( S \\ {KT} ) )"),
        ("r5", "eqtrid", "r1 r4"),
        ("r6", "fveq2d", "r5", f"|- ( {GT} -> {k(f'( S i^i {OT} )')} = "
         f"{k(f'( S \\ {KT} )')} )"),
        ("c", "sseqtrd", "b r6"),
        ("t1", "sscls", "1", f"|- ( ( J e. Top /\\ T C_ X ) -> T C_ {KT} )"),
        ("t2", "syl2anc", "j tx t1"),
        ("t3", "sscon", "", f"|- ( T C_ {KT} -> ( S \\ {KT} ) C_ "
         "( S \\ T ) )"),
        ("t4", "syl", "t2 t3"),
        ("t5", "difss", "", "|- ( S \\ T ) C_ S"),
        ("t6", "sstrid", "t5 sx"),
        ("t7", "clsss", "1", f"|- ( ( J e. Top /\\ ( S \\ T ) C_ X /\\ "
         f"( S \\ {KT} ) C_ ( S \\ T ) ) -> {k(f'( S \\ {KT} )')} C_ "
         f"{k('( S \\ T )')} )"),
        ("t8", "syl3anc", "j t6 t4 t7"),
        ("qed", "sstrd", "c t8"),
    ],
    module=NBHD,
)

DJ = f"( {H3} /\\ ( {k('A')} i^i {k('B')} ) = (/) )"
UAB = i("( A u. B )")
IXA = i("( X \\ A )")
IXB = i("( X \\ B )")
UN = f"( {IXA} u. {IXB} )"
XKU = f"( ( X \\ {k('A')} ) u. ( X \\ {k('B')} ) )"
ntrundisj = thm(
    "ntrundisj", "interior__union__of__disjoint__closure",
    "If two sets have disjoint closures, the interior of their union is "
    "the union of their interiors.  Compare ~ ntrun .",
    f"( {DJ} -> {UAB} = ( {i('A')} u. {i('B')} ) )",
    [
        ("j", "simpl1", "", f"|- ( {DJ} -> J e. Top )"),
        ("ax", "simpl2", "", f"|- ( {DJ} -> A C_ X )"),
        ("bx", "simpl3", "", f"|- ( {DJ} -> B C_ X )"),
        ("e", "simpr", "", f"|- ( {DJ} -> ( {k('A')} i^i {k('B')} ) = "
         "(/) )"),
        ("n1", "ntrdif", "1", f"|- ( ( J e. Top /\\ A C_ X ) -> {IXA} = "
         f"( X \\ {k('A')} ) )"),
        ("n1a", "syl2anc", "j ax n1"),
        ("n2", "ntrdif", "1", f"|- ( ( J e. Top /\\ B C_ X ) -> {IXB} = "
         f"( X \\ {k('B')} ) )"),
        ("n2a", "syl2anc", "j bx n2"),
        ("f1", "uneq12d", "n1a n2a"),
        ("f2", "difindi", "", f"|- ( X \\ ( {k('A')} i^i {k('B')} ) ) = "
         f"{XKU}"),
        ("f3", "difeq2d", "e", f"|- ( {DJ} -> ( X \\ ( {k('A')} i^i "
         f"{k('B')} ) ) = ( X \\ (/) ) )"),
        ("f4", "dif0", "", "|- ( X \\ (/) ) = X"),
        ("f5", "eqtrdi", "f3 f4"),
        ("f6", "eqtr3id", "f2 f5"),
        ("f7", "eqtrd", "f1 f6"),
        ("ux", "unssd", "ax bx"),
        ("u0", "ntrss3", "1", f"|- ( ( J e. Top /\\ ( A u. B ) C_ X ) -> "
         f"{UAB} C_ X )"),
        ("u1", "syl2anc", "j ux u0"),
        ("u2", "dfss2", "", f"|- ( {UAB} C_ X <-> ( {UAB} i^i X ) = "
         f"{UAB} )"),
        ("u3", "sylib", "u1 u2"),
        ("g1", "ineq2d", "f7", f"|- ( {DJ} -> ( {UAB} i^i {UN} ) = "
         f"( {UAB} i^i X ) )"),
        ("g2", "eqtrd", "g1 u3"),
        ("g3", "indi", "", f"|- ( {UAB} i^i {UN} ) = ( ( {UAB} i^i {IXA} ) "
         f"u. ( {UAB} i^i {IXB} ) )"),
        ("g4", "eqtr3id", "g3 g2"),
        ("h1", "ntrundif", "1", f"|- ( {H3} -> ( {UAB} i^i {IXA} ) C_ "
         f"{i('B')} )"),
        ("h1a", "adantr", "h1", f"|- ( {DJ} -> ( {UAB} i^i {IXA} ) C_ "
         f"{i('B')} )"),
        ("h2", "ntrundif2", "1", f"|- ( {H3} -> ( {UAB} i^i {IXB} ) C_ "
         f"{i('A')} )"),
        ("h2a", "adantr", "h2", f"|- ( {DJ} -> ( {UAB} i^i {IXB} ) C_ "
         f"{i('A')} )"),
        ("h3", "unss12", "", f"|- ( ( ( {UAB} i^i {IXA} ) C_ {i('B')} /\\ "
         f"( {UAB} i^i {IXB} ) C_ {i('A')} ) -> ( ( {UAB} i^i {IXA} ) u. "
         f"( {UAB} i^i {IXB} ) ) C_ ( {i('B')} u. {i('A')} ) )"),
        ("h4", "syl2anc", "h1a h2a h3"),
        ("h5", "eqsstrrd", "g4 h4"),
        ("h6", "uncom", "", f"|- ( {i('B')} u. {i('A')} ) = "
         f"( {i('A')} u. {i('B')} )"),
        ("le", "sseqtrdi", "h5 h6"),
        ("ge0", "ntrun", "1", f"|- ( {H3} -> ( {i('A')} u. {i('B')} ) C_ "
         f"{UAB} )"),
        ("ge", "adantr", "ge0", f"|- ( {DJ} -> ( {i('A')} u. {i('B')} ) C_ "
         f"{UAB} )"),
        ("qed", "eqssd", "le ge"),
    ],
)

CJ = f"( {H3} /\\ ( {i('A')} u. {i('B')} ) = X )"
XA = "( X \\ A )"
XB = "( X \\ B )"
KAB = k("( A i^i B )")
KIN = f"( {k('A')} i^i {k('B')} )"
clsinntrun = thm(
    "clsinntrun", "closure__inter__of__codisjoint__interior",
    "If the interiors of two sets cover the space, the closure of their "
    "intersection is the intersection of their closures.  Compare "
    "~ clsin .",
    f"( {CJ} -> {KAB} = {KIN} )",
    [
        ("j", "simpl1", "", f"|- ( {CJ} -> J e. Top )"),
        ("ax", "simpl2", "", f"|- ( {CJ} -> A C_ X )"),
        ("bx", "simpl3", "", f"|- ( {CJ} -> B C_ X )"),
        ("e", "simpr", "", f"|- ( {CJ} -> ( {i('A')} u. {i('B')} ) = X )"),
        ("xa", "difss", "", f"|- {XA} C_ X"),
        ("xaa", "a1i", "xa", f"|- ( {CJ} -> {XA} C_ X )"),
        ("xb", "difss", "", f"|- {XB} C_ X"),
        ("xba", "a1i", "xb", f"|- ( {CJ} -> {XB} C_ X )"),
        ("c1", "clsdif", "1", f"|- ( ( J e. Top /\\ A C_ X ) -> {k(XA)} = "
         f"( X \\ {i('A')} ) )"),
        ("c1a", "syl2anc", "j ax c1"),
        ("c2", "clsdif", "1", f"|- ( ( J e. Top /\\ B C_ X ) -> {k(XB)} = "
         f"( X \\ {i('B')} ) )"),
        ("c2a", "syl2anc", "j bx c2"),
        ("c3", "ineq12d", "c1a c2a"),
        ("c4", "difundi", "", f"|- ( X \\ ( {i('A')} u. {i('B')} ) ) = "
         f"( ( X \\ {i('A')} ) i^i ( X \\ {i('B')} ) )"),
        ("c5", "difeq2d", "e", f"|- ( {CJ} -> ( X \\ ( {i('A')} u. "
         f"{i('B')} ) ) = ( X \\ X ) )"),
        ("c6", "difid", "", "|- ( X \\ X ) = (/)"),
        ("c7", "eqtrdi", "c5 c6"),
        ("c8", "eqtr3id", "c4 c7"),
        ("c9", "eqtrd", "c3 c8"),
        ("m0", "ntrundisj", "1", f"|- ( ( ( J e. Top /\\ {XA} C_ X /\\ "
         f"{XB} C_ X ) /\\ ( {k(XA)} i^i {k(XB)} ) = (/) ) -> "
         f"{i(f'( {XA} u. {XB} )')} = ( {i(XA)} u. {i(XB)} ) )"),
        ("m", "syl31anc", "j xaa xba c9 m0"),
        ("l1", "difindi", "", f"|- ( X \\ ( A i^i B ) ) = ( {XA} u. {XB} )"),
        ("l2", "fveq2i", "l1", f"|- {i('( X \\ ( A i^i B ) )')} = "
         f"{i(f'( {XA} u. {XB} )')}"),
        ("abx0", "inss1", "", "|- ( A i^i B ) C_ A"),
        ("abx", "sstrid", "abx0 ax"),
        ("l3", "ntrdif", "1", f"|- ( ( J e. Top /\\ ( A i^i B ) C_ X ) -> "
         f"{i('( X \\ ( A i^i B ) )')} = ( X \\ {KAB} ) )"),
        ("l4", "syl2anc", "j abx l3"),
        ("l5", "eqtr3id", "l2 l4"),
        ("n1", "ntrdif", "1", f"|- ( ( J e. Top /\\ A C_ X ) -> {i(XA)} = "
         f"( X \\ {k('A')} ) )"),
        ("n1a", "syl2anc", "j ax n1"),
        ("n2", "ntrdif", "1", f"|- ( ( J e. Top /\\ B C_ X ) -> {i(XB)} = "
         f"( X \\ {k('B')} ) )"),
        ("n2a", "syl2anc", "j bx n2"),
        ("r1", "uneq12d", "n1a n2a"),
        ("r2", "difindi", "", f"|- ( X \\ {KIN} ) = {XKU}"),
        ("r3", "eqtr4di", "r1 r2"),
        ("q1", "3eqtr3d", "m l5 r3"),
        ("q2", "difeq2d", "q1", f"|- ( {CJ} -> ( X \\ ( X \\ {KAB} ) ) = "
         f"( X \\ ( X \\ {KIN} ) ) )"),
        ("p1", "clsss3", "1", f"|- ( ( J e. Top /\\ ( A i^i B ) C_ X ) -> "
         f"{KAB} C_ X )"),
        ("p2", "syl2anc", "j abx p1"),
        ("p3", "dfss4", "", f"|- ( {KAB} C_ X <-> ( X \\ ( X \\ {KAB} ) ) "
         f"= {KAB} )"),
        ("p4", "sylib", "p2 p3"),
        ("p5", "clsss3", "1", f"|- ( ( J e. Top /\\ A C_ X ) -> {k('A')} "
         "C_ X )"),
        ("p6", "syl2anc", "j ax p5"),
        ("p7", "inss1", "", f"|- {KIN} C_ {k('A')}"),
        ("p8", "sstrid", "p7 p6"),
        ("p9", "dfss4", "", f"|- ( {KIN} C_ X <-> ( X \\ ( X \\ {KIN} ) ) "
         f"= {KIN} )"),
        ("p10", "sylib", "p8 p9"),
        ("qed", "3eqtr3d", "q2 p4 p10"),
    ],
)

ALL = [
    ntrundif2, ntrssopn, ntrfn, ntrrnopn, clsrncld, opnralntr, opnrexntr,
    cldralcls, cldrexcls, ntruncld, ntruncld2, ntrun0cld,
    clsinopnn0, clsinopn0, opnincls0, opnincls, clsinopn, clsdifcls,
    ntrundisj, clsinntrun,
]
