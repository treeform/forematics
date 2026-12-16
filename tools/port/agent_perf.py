"""Perfect and preperfect sets, from Mathlib's Perfect and DerivedSet."""
AUTHOR = "opus"
DER = "Mathlib.Topology.DerivedSet"
PERF = "Mathlib.Topology.Perfect"
HX = ("1", "|- X = U. J")


def c(x):
    """Returns the closure of a set."""
    return f"( ( cls ` J ) ` {x} )"


def lp(x):
    """Returns the limit points of a set."""
    return f"( ( limPt ` J ) ` {x} )"


def thm(label, lean, text, concl, steps, module=PERF, hyps=None, dv=None):
    """Packs one theorem."""
    d = dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[HX] if hyps is None else hyps, concl=f"|- {concl}",
        steps=steps,
    )
    if dv:
        d["dvlines"] = dv
    return d


H1 = "( J e. Fre /\\ S C_ X )"
CS = c("S")
LS = lp("S")
lpcld = thm(
    "lpcld", "isClosed__derivedSet",
    "In a T1 space, the set of limit points of a set is closed.  Compare "
    "~ lpcls .",
    f"( {H1} -> {LS} e. ( Clsd ` J ) )",
    [
        ("f", "simpl", "", f"|- ( {H1} -> J e. Fre )"),
        ("t", "t1top", "", "|- ( J e. Fre -> J e. Top )"),
        ("j", "syl", "f t"),
        ("sx", "simpr", "", f"|- ( {H1} -> S C_ X )"),
        ("lx0", "lpss", "1", f"|- ( ( J e. Top /\\ S C_ X ) -> {LS} C_ X )"),
        ("lx", "syl2anc", "j sx lx0"),
        ("a0", "cldlp", "1", f"|- ( ( J e. Top /\\ {LS} C_ X ) -> ( {LS} "
         f"e. ( Clsd ` J ) <-> {lp(LS)} C_ {LS} ) )"),
        ("a", "syl2anc", "j lx a0"),
        ("b0", "lpsscls", "1", f"|- ( ( J e. Top /\\ S C_ X ) -> {LS} C_ "
         f"{CS} )"),
        ("b", "syl2anc", "j sx b0"),
        ("cx0", "clsss3", "1", f"|- ( ( J e. Top /\\ S C_ X ) -> {CS} C_ "
         "X )"),
        ("cx", "syl2anc", "j sx cx0"),
        ("d0", "lpss3", "1", f"|- ( ( J e. Top /\\ {CS} C_ X /\\ {LS} C_ "
         f"{CS} ) -> {lp(LS)} C_ {lp(CS)} )"),
        ("d", "syl3anc", "j cx b d0"),
        ("e", "lpcls", "1", f"|- ( {H1} -> {lp(CS)} = {LS} )"),
        ("g", "sseqtrd", "d e"),
        ("qed", "mpbird", "g a"),
    ],
    module=DER,
)

H2 = "( J e. Top /\\ S C_ X )"
PS = "( J |`t S ) e. Perf"
perfcld = thm(
    "perfcld", "perfect__iff__eq__derivedSet",
    "A set is closed and perfect in the subspace topology iff it equals "
    "its set of limit points.  Compare ~ cldlp and ~ restperf .",
    f"( {H2} -> ( ( S e. ( Clsd ` J ) /\\ {PS} ) <-> S = {LS} ) )",
    [
        ("a", "cldlp", "1", f"|- ( {H2} -> ( S e. ( Clsd ` J ) <-> {LS} "
         "C_ S ) )"),
        ("k", "eqid", "", "|- ( J |`t S ) = ( J |`t S )"),
        ("b", "restperf", "1 k", f"|- ( {H2} -> ( {PS} <-> S C_ {LS} ) )"),
        ("c", "anbi12d", "a b"),
        ("d", "eqss", "", f"|- ( S = {LS} <-> ( S C_ {LS} /\\ {LS} C_ S ) )"),
        ("e", "ancom", "", f"|- ( ( {LS} C_ S /\\ S C_ {LS} ) <-> "
         f"( S C_ {LS} /\\ {LS} C_ S ) )"),
        ("f", "bitr4i", "e d"),
        ("qed", "bitrdi", "c f"),
    ],
    module=DER,
)

H3 = f"( J e. Top /\\ S C_ X /\\ {PS} )"
PC = f"( J |`t {CS} ) e. Perf"
perfclscld = thm(
    "perfclscld", "Preperfect.perfect__closure",
    "The closure of a set that is perfect in the subspace topology is "
    "closed and perfect in the subspace topology.  Compare ~ perfcls .",
    f"( {H3} -> ( {CS} e. ( Clsd ` J ) /\\ {PC} ) )",
    [
        ("j", "simp1", "", f"|- ( {H3} -> J e. Top )"),
        ("sx", "simp2", "", f"|- ( {H3} -> S C_ X )"),
        ("pf", "simp3", "", f"|- ( {H3} -> {PS} )"),
        ("k0", "clscld", "1", f"|- ( {H2} -> {CS} e. ( Clsd ` J ) )"),
        ("k", "syl2anc", "j sx k0"),
        ("cx0", "clsss3", "1", f"|- ( {H2} -> {CS} C_ X )"),
        ("cx", "syl2anc", "j sx cx0"),
        ("e1", "eqid", "", "|- ( J |`t S ) = ( J |`t S )"),
        ("p0", "restperf", "1 e1", f"|- ( {H2} -> ( {PS} <-> S C_ {LS} ) )"),
        ("p1", "syl2anc", "j sx p0"),
        ("p", "mpbid", "pf p1"),
        ("s0", "sscls", "1", f"|- ( {H2} -> S C_ {CS} )"),
        ("s", "syl2anc", "j sx s0"),
        ("l0", "lpss3", "1", f"|- ( ( J e. Top /\\ {CS} C_ X /\\ S C_ {CS} "
         f") -> {LS} C_ {lp(CS)} )"),
        ("l", "syl3anc", "j cx s l0"),
        ("q", "sstrd", "p l"),
        ("r0", "clslp", "1", f"|- ( {H2} -> {CS} = ( S u. {LS} ) )"),
        ("r", "syl2anc", "j sx r0"),
        ("t", "unssd", "q l"),
        ("u", "eqsstrd", "r t"),
        ("e2", "eqid", "", f"|- ( J |`t {CS} ) = ( J |`t {CS} )"),
        ("v0", "restperf", "1 e2", f"|- ( ( J e. Top /\\ {CS} C_ X ) -> "
         f"( {PC} <-> {CS} C_ {lp(CS)} ) )"),
        ("v1", "syl2anc", "j cx v0"),
        ("v", "mpbird", "u v1"),
        ("qed", "jca", "k v"),
    ],
)

H4 = "( J e. Perf /\\ U e. J )"
CU = c("U")
perfopncls = thm(
    "perfopncls", "IsOpen.perfect__closure",
    "In a perfect space, the closure of an open set is closed and perfect "
    "in the subspace topology.  Compare ~ perfopn .",
    f"( {H4} -> ( {CU} e. ( Clsd ` J ) /\\ ( J |`t {CU} ) e. Perf ) )",
    [
        ("pj", "simpl", "", f"|- ( {H4} -> J e. Perf )"),
        ("t", "perftop", "", "|- ( J e. Perf -> J e. Top )"),
        ("j", "syl", "pj t"),
        ("u", "simpr", "", f"|- ( {H4} -> U e. J )"),
        ("ux0", "elssuni", "", "|- ( U e. J -> U C_ U. J )"),
        ("ux1", "syl", "u ux0"),
        ("ux", "sseqtrrdi", "ux1 1"),
        ("e", "eqid", "", "|- ( J |`t U ) = ( J |`t U )"),
        ("p", "perfopn", "1 e", f"|- ( {H4} -> ( J |`t U ) e. Perf )"),
        ("a0", "perfclscld", "1", "|- ( ( J e. Top /\\ U C_ X /\\ "
         f"( J |`t U ) e. Perf ) -> ( {CU} e. ( Clsd ` J ) /\\ "
         f"( J |`t {CU} ) e. Perf ) )"),
        ("qed", "syl3anc", "j ux p a0"),
    ],
)

C5 = f"( {H3} /\\ U e. J )"
KS = "( J |`t S )"
KK = f"( {KS} |`t ( U i^i S ) )"
perfinopn = thm(
    "perfinopn", "Preperfect.open__inter",
    "The intersection of an open set with a set that is perfect in the "
    "subspace topology is perfect in the subspace topology.  Compare "
    "~ perfopn .",
    f"( {C5} -> ( J |`t ( U i^i S ) ) e. Perf )",
    [
        ("j", "simpl1", "", f"|- ( {C5} -> J e. Top )"),
        ("sx", "simpl2", "", f"|- ( {C5} -> S C_ X )"),
        ("pf", "simpl3", "", f"|- ( {C5} -> {PS} )"),
        ("u", "simpr", "", f"|- ( {C5} -> U e. J )"),
        ("xj0", "topopn", "1", "|- ( J e. Top -> X e. J )"),
        ("xj", "syl", "j xj0"),
        ("sv0", "ssexg", "", "|- ( ( S C_ X /\\ X e. J ) -> S e. _V )"),
        ("sv", "syl2anc", "sx xj sv0"),
        ("e0", "elrestr", "", "|- ( ( J e. Top /\\ S e. _V /\\ U e. J ) -> "
         f"( U i^i S ) e. {KS} )"),
        ("e", "syl3anc", "j sv u e0"),
        ("q1", "eqid", "", f"|- {KK} = {KK}"),
        ("q2", "eqid", "", f"|- U. {KS} = U. {KS}"),
        ("p0", "perfopn", "q2 q1", f"|- ( ( {KS} e. Perf /\\ ( U i^i S ) e. "
         f"{KS} ) -> {KK} e. Perf )"),
        ("p", "syl2anc", "pf e p0"),
        ("is0", "inss2", "", "|- ( U i^i S ) C_ S"),
        ("is", "a1i", "is0", f"|- ( {C5} -> ( U i^i S ) C_ S )"),
        ("r0", "restabs", "", "|- ( ( J e. Top /\\ ( U i^i S ) C_ S /\\ "
         f"S e. _V ) -> {KK} = ( J |`t ( U i^i S ) ) )"),
        ("r", "syl3anc", "j is sv r0"),
        ("qed", "eqeltrrd", "r p"),
    ],
)

ALL = [lpcld, perfcld, perfclscld, perfopncls, perfinopn]
