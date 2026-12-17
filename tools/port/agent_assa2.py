"""Algebra scalars over division rings, subalgebras and algebra spans."""
AUTHOR = "opus"
BASIC = "Mathlib.Algebra.Algebra.Basic"
SUBB = "Mathlib.Algebra.Algebra.Subalgebra.Basic"
LAT = "Mathlib.Algebra.Algebra.Subalgebra.Lattice"
HYPS = {
    "a": "|- A = ( AlgSpan ` W )",
    "v": "|- V = ( Base ` W )",
    "l": "|- L = ( LSubSp ` W )",
    "n": "|- N = ( LSpan ` W )",
    "c": "|- C = ( algSc ` W )",
    "f": "|- F = ( Scalar ` W )",
    "k": "|- K = ( Base ` F )",
    "u": "|- .1. = ( 1r ` W )",
}
SHYPS = {
    "a": "|- A = ( algSc ` W )",
    "f": "|- F = ( Scalar ` W )",
    "k": "|- K = ( Base ` F )",
    "v": "|- V = ( Base ` W )",
    "l": "|- L = ( LSubSp ` W )",
    "w": "|- ( ph -> W e. AssAlg )",
    "d": "|- ( ph -> F e. DivRing )",
    "z": "|- ( ph -> W e. NzRing )",
    "r": "|- ( ph -> R e. K )",
    "s": "|- ( ph -> S e. K )",
}


def hyps(names, table=HYPS):
    """Returns the hypotheses with the given short names."""
    return [(h, table[h]) for h in names.split()]


def shyps(names):
    """Returns the scalar map hypotheses with the given short names."""
    return hyps(names, SHYPS)


SR = "( SubRing ` W )"
AW = "W e. AssAlg"
RHM = [
    ("hi", "asclrhm", "a f", f"|- ( {AW} -> A e. ( F RingHom W ) )"),
    ("h", "syl", "w hi"),
]

ascldrngf1 = dict(
    label="ascldrngf1", lean="FaithfulSMul.algebraMap__injective",
    module=BASIC,
    text="The algebra scalar injection of a nonzero associative algebra "
    "over a division ring is one-to-one.  Mathlib assumes a faithful "
    "action, which holds in this case.  Compare ~ drnghmf1 .",
    hyps=shyps("a f k v w d z"),
    concl="|- ( ph -> A : K -1-1-> V )",
    steps=RHM + [
        ("o", "eqid", "", "|- ( 0g ` F ) = ( 0g ` F )"),
        ("zw", "eqid", "", "|- ( 0g ` W ) = ( 0g ` W )"),
        ("qed", "drnghmf1", "k v o zw h d z"),
    ],
)

ascldrngeq = dict(
    label="ascldrngeq", lean="algebraMap.coe__inj", module=BASIC,
    text="Two scalars of a division ring have the same image in a nonzero "
    "associative algebra iff they are equal.  Compare ~ ply1scleq .",
    hyps=shyps("a f k v w d z r s"),
    concl="|- ( ph -> ( ( A ` R ) = ( A ` S ) <-> R = S ) )",
    steps=[
        ("f1", "ascldrngf1", "a f k v w d z"),
        ("fvi", "f1fveq", "",
         "|- ( ( A : K -1-1-> V /\\ ( R e. K /\\ S e. K ) ) -> "
         "( ( A ` R ) = ( A ` S ) <-> R = S ) )"),
        ("qed", "syl12anc", "f1 r s fvi"),
    ],
)

ascldrngeq0 = dict(
    label="ascldrngeq0", lean="algebraMap.coe__eq__zero__iff", module=BASIC,
    text="A scalar of a division ring is mapped to zero in a nonzero "
    "associative algebra iff it is zero.  Compare ~ ascl0 .",
    hyps=shyps("a f k w d z r"),
    concl="|- ( ph -> ( ( A ` R ) = ( 0g ` W ) <-> R = ( 0g ` F ) ) )",
    steps=RHM + [
        ("o", "eqid", "", "|- ( 0g ` F ) = ( 0g ` F )"),
        ("zw", "eqid", "", "|- ( 0g ` W ) = ( 0g ` W )"),
        ("qed", "drnghmeq0", "k o zw h d z r"),
    ],
)

ONE = "( 1r ` F )"
ascldrngeq1 = dict(
    label="ascldrngeq1", lean="FaithfulSMul.algebraMap__eq__one__iff",
    module=BASIC,
    text="A scalar of a division ring is mapped to one in a nonzero "
    "associative algebra iff it is one.  Compare ~ ascl1 .",
    hyps=shyps("a f k v w d z r"),
    concl=f"|- ( ph -> ( ( A ` R ) = ( 1r ` W ) <-> R = {ONE} ) )",
    steps=[
        ("f1", "ascldrngf1", "a f k v w d z"),
        ("fri", "drngring", "", "|- ( F e. DivRing -> F e. Ring )"),
        ("fr", "syl", "d fri"),
        ("oe", "eqid", "", f"|- {ONE} = {ONE}"),
        ("oki", "ringidcl", "k oe", f"|- ( F e. Ring -> {ONE} e. K )"),
        ("ok", "syl", "fr oki"),
        ("fvi", "f1fveq", "",
         f"|- ( ( A : K -1-1-> V /\\ ( R e. K /\\ {ONE} e. K ) ) -> "
         f"( ( A ` R ) = ( A ` {ONE} ) <-> R = {ONE} ) )"),
        ("fv", "syl12anc", "f1 r ok fvi"),
        ("lmi", "assalmod", "", f"|- ( {AW} -> W e. LMod )"),
        ("lm", "syl", "w lmi"),
        ("rgi", "assaring", "", f"|- ( {AW} -> W e. Ring )"),
        ("rg", "syl", "w rgi"),
        ("a1", "ascl1", "a f lm rg"),
        ("e", "eqeq2d", "a1",
         f"|- ( ph -> ( ( A ` R ) = ( A ` {ONE} ) <-> "
         f"( A ` R ) = ( 1r ` W ) ) )"),
        ("qed", "bitr3d", "e fv"),
    ],
)

CSA = f"( {AW} /\\ ( S e. {SR} /\\ S e. L ) /\\ R e. K )"
asclsubassa = dict(
    label="asclsubassa", lean="Subalgebra.algebraMap__mem", module=SUBB,
    text="A subalgebra of an associative algebra, that is a subring which "
    "is also a subspace, contains every lifted scalar.  Compare "
    "~ issubassa2 .",
    hyps=shyps("a f k l"),
    concl=f"|- ( {CSA} -> ( A ` R ) e. S )",
    steps=[
        ("w", "simp1", "", f"|- ( {CSA} -> {AW} )"),
        ("sr", "simp2l", "", f"|- ( {CSA} -> S e. {SR} )"),
        ("sl", "simp2r", "", f"|- ( {CSA} -> S e. L )"),
        ("r", "simp3", "", f"|- ( {CSA} -> R e. K )"),
        ("bii", "issubassa2", "a l",
         f"|- ( ( {AW} /\\ S e. {SR} ) -> ( S e. L <-> ran A C_ S ) )"),
        ("bi", "syl2anc", "w sr bii"),
        ("ss", "mpbid", "sl bi"),
        ("fn", "asclfn", "a f k"),
        ("cri", "fnfvelrn", "",
         "|- ( ( A Fn K /\\ R e. K ) -> ( A ` R ) e. ran A )"),
        ("crj", "mpan", "fn cri"),
        ("cr", "syl", "r crj"),
        ("qed", "sseldd", "ss cr"),
    ],
)

rnascllss = dict(
    label="rnascllss", lean=None,
    text="The lifted scalars of an associative algebra form a subspace.  "
    "Compare ~ rnasclsubrg and ~ rnascl .",
    hyps=hyps("c l"),
    concl=f"|- ( {AW} -> ran C e. L )",
    steps=[
        ("wid", "id", "", f"|- ( {AW} -> {AW} )"),
        ("sr", "rnasclsubrg", "c wid"),
        ("bii", "issubassa2", "c l",
         f"|- ( ( {AW} /\\ ran C e. {SR} ) -> "
         "( ran C e. L <-> ran C C_ ran C ) )"),
        ("bi", "mpdan", "sr bii"),
        ("ss", "ssid", "", "|- ran C C_ ran C"),
        ("qed", "mpbiri", "ss bi"),
    ],
)

CS = f"( {AW} /\\ S C_ V )"
AS = "( A ` S )"
rnasclasp = dict(
    label="rnasclasp", lean=None,
    text="The algebraic span of a set of vectors contains every lifted "
    "scalar.  Compare ~ aspval2 .",
    hyps=hyps("a v l c"),
    concl=f"|- ( {CS} -> ran C C_ {AS} )",
    steps=[
        ("w", "simpl", "", f"|- ( {CS} -> {AW} )"),
        ("sr", "aspsubrg", "a v", f"|- ( {CS} -> {AS} e. {SR} )"),
        ("bii", "issubassa2", "c l",
         f"|- ( ( {AW} /\\ {AS} e. {SR} ) -> "
         f"( {AS} e. L <-> ran C C_ {AS} ) )"),
        ("bi", "syl2anc", "w sr bii"),
        ("ls", "asplss", "a v l", f"|- ( {CS} -> {AS} e. L )"),
        ("qed", "mpbid", "ls bi"),
    ],
)

TS = f"( T e. {SR} /\\ T e. L )"
C3 = f"( {AW} /\\ {TS} /\\ S C_ T )"
aspssp = dict(
    label="aspssp", lean="Algebra.adjoin__le", module=LAT,
    text="The algebraic span of a subset of a subalgebra is included in "
    "the subalgebra.  ( ~ lspssp analog.)",
    hyps=hyps("a v l"),
    concl=f"|- ( {C3} -> {AS} C_ T )",
    steps=[
        ("w", "simp1", "", f"|- ( {C3} -> {AW} )"),
        ("tr", "simp2l", "", f"|- ( {C3} -> T e. {SR} )"),
        ("tl", "simp2r", "", f"|- ( {C3} -> T e. L )"),
        ("st", "simp3", "", f"|- ( {C3} -> S C_ T )"),
        ("tvi", "subrgss", "v", f"|- ( T e. {SR} -> T C_ V )"),
        ("tv", "syl", "tr tvi"),
        ("ssi", "aspss", "a v",
         f"|- ( ( {AW} /\\ T C_ V /\\ S C_ T ) -> {AS} C_ ( A ` T ) )"),
        ("ss", "syl3anc", "w tv st ssi"),
        ("idi", "aspid", "a v l",
         f"|- ( ( {AW} /\\ T e. {SR} /\\ T e. L ) -> ( A ` T ) = T )"),
        ("ai", "syl3anc", "w tr tl idi"),
        ("qed", "sseqtrd", "ss ai"),
    ],
)

CB = f"( {AW} /\\ {TS} /\\ S C_ V )"
aspssb = dict(
    label="aspssb", lean="Algebra.adjoin__le__iff", module=LAT,
    text="The algebraic span of a set of vectors is included in a "
    "subalgebra iff the set is.  Compare ~ aspssp .",
    hyps=hyps("a v l"),
    concl=f"|- ( {CB} -> ( {AS} C_ T <-> S C_ T ) )",
    steps=[
        ("w", "simp1", "", f"|- ( {CB} -> {AW} )"),
        ("sv", "simp3", "", f"|- ( {CB} -> S C_ V )"),
        ("sidi", "aspssid", "a v", f"|- ( {CS} -> S C_ {AS} )"),
        ("sid", "syl2anc", "w sv sidi"),
        ("sida", "adantr", "sid",
         f"|- ( ( {CB} /\\ {AS} C_ T ) -> S C_ {AS} )"),
        ("h1", "simpr", "", f"|- ( ( {CB} /\\ {AS} C_ T ) -> {AS} C_ T )"),
        ("fw", "sstrd", "sida h1"),
        ("w2", "simpl1", "", f"|- ( ( {CB} /\\ S C_ T ) -> {AW} )"),
        ("t2", "simpl2", "", f"|- ( ( {CB} /\\ S C_ T ) -> {TS} )"),
        ("s2", "simpr", "", f"|- ( ( {CB} /\\ S C_ T ) -> S C_ T )"),
        ("pi", "aspssp", "a v l", f"|- ( {C3} -> {AS} C_ T )"),
        ("bw", "syl3anc", "w2 t2 s2 pi"),
        ("qed", "impbida", "fw bw"),
    ],
)

CX = f"( {AW} /\\ {TS} /\\ X e. T )"
ASN = "( A ` { X } )"
aspsnssp = dict(
    label="aspsnssp", lean="Algebra.adjoin__singleton__le", module=LAT,
    text="The algebraic span of a single element of a subalgebra is "
    "included in the subalgebra.  Compare ~ aspssp .",
    hyps=hyps("a v l"),
    concl=f"|- ( {CX} -> {ASN} C_ T )",
    steps=[
        ("w", "simp1", "", f"|- ( {CX} -> {AW} )"),
        ("t", "simp2", "", f"|- ( {CX} -> {TS} )"),
        ("x", "simp3", "", f"|- ( {CX} -> X e. T )"),
        ("sn", "snssd", "x", f"|- ( {CX} -> {{ X }} C_ T )"),
        ("pi", "aspssp", "a v l",
         f"|- ( ( {AW} /\\ {TS} /\\ {{ X }} C_ T ) -> {ASN} C_ T )"),
        ("qed", "syl3anc", "w t sn pi"),
    ],
)

CE = f"( {C3} /\\ T C_ {AS} )"
aspeq = dict(
    label="aspeq", lean="Algebra.adjoin__eq__of__le", module=LAT,
    text="A subalgebra which contains a set of vectors and is included in "
    "its algebraic span equals that span.  Compare ~ aspid .",
    hyps=hyps("a v l"),
    concl=f"|- ( {CE} -> {AS} = T )",
    steps=[
        ("pi", "aspssp", "a v l", f"|- ( {C3} -> {AS} C_ T )"),
        ("le", "adantr", "pi", f"|- ( {CE} -> {AS} C_ T )"),
        ("ge", "simpr", "", f"|- ( {CE} -> T C_ {AS} )"),
        ("qed", "eqssd", "le ge"),
    ],
)

CRL = f"( ran C e. {SR} /\\ ran C e. L )"
asp0 = dict(
    label="asp0", lean="Algebra.adjoin__empty", module=LAT,
    text="The algebraic span of the empty set is the set of lifted "
    "scalars, the smallest subalgebra.  ( ~ lsp0 analog.)",
    hyps=hyps("a v l c"),
    concl=f"|- ( {AW} -> ( A ` (/) ) = ran C )",
    steps=[
        ("wid", "id", "", f"|- ( {AW} -> {AW} )"),
        ("sr", "rnasclsubrg", "c wid"),
        ("rli", "rnascllss", "c l"),
        ("rl", "syl", "wid rli"),
        ("t", "jca", "sr rl"),
        ("z", "0ss", "", "|- (/) C_ ran C"),
        ("z1", "a1i", "z", f"|- ( {AW} -> (/) C_ ran C )"),
        ("pi", "aspssp", "a v l",
         f"|- ( ( {AW} /\\ {CRL} /\\ (/) C_ ran C ) -> "
         "( A ` (/) ) C_ ran C )"),
        ("le", "syl3anc", "wid t z1 pi"),
        ("zv", "0ss", "", "|- (/) C_ V"),
        ("gei", "rnasclasp", "a v l c",
         f"|- ( ( {AW} /\\ (/) C_ V ) -> ran C C_ ( A ` (/) ) )"),
        ("ge", "mpan2", "zv gei"),
        ("qed", "eqssd", "le ge"),
    ],
)

aspbas = dict(
    label="aspbas", lean="Algebra.adjoin__univ", module=LAT,
    text="The algebraic span of the whole base set is the base set.  "
    "( ~ lspbas analog.)",
    hyps=hyps("a v l"),
    concl=f"|- ( {AW} -> ( A ` V ) = V )",
    steps=[
        ("wid", "id", "", f"|- ( {AW} -> {AW} )"),
        ("rgi", "assaring", "", f"|- ( {AW} -> W e. Ring )"),
        ("sri", "subrgid", "v", f"|- ( W e. Ring -> V e. {SR} )"),
        ("sr", "syl", "rgi sri"),
        ("lmi", "assalmod", "", f"|- ( {AW} -> W e. LMod )"),
        ("lsi", "lss1", "v l", "|- ( W e. LMod -> V e. L )"),
        ("ls", "syl", "lmi lsi"),
        ("idi", "aspid", "a v l",
         f"|- ( ( {AW} /\\ V e. {SR} /\\ V e. L ) -> ( A ` V ) = V )"),
        ("qed", "syl3anc", "wid sr ls idi"),
    ],
)

NS = "( N ` S )"
lspssasp = dict(
    label="lspssasp", lean="Algebra.span__le__adjoin", module=LAT,
    text="The linear span of a set of vectors is included in its "
    "algebraic span.",
    hyps=hyps("a v l n"),
    concl=f"|- ( {CS} -> {NS} C_ {AS} )",
    steps=[
        ("w", "simpl", "", f"|- ( {CS} -> {AW} )"),
        ("lmi", "assalmod", "", f"|- ( {AW} -> W e. LMod )"),
        ("lm", "syl", "w lmi"),
        ("ls", "asplss", "a v l", f"|- ( {CS} -> {AS} e. L )"),
        ("sid", "aspssid", "a v", f"|- ( {CS} -> S C_ {AS} )"),
        ("pi", "lspssp", "l n",
         f"|- ( ( W e. LMod /\\ {AS} e. L /\\ S C_ {AS} ) -> "
         f"{NS} C_ {AS} )"),
        ("qed", "syl3anc", "lm ls sid pi"),
    ],
)

CXV = f"( {AW} /\\ X e. V )"
aspsnid = dict(
    label="aspsnid", lean="Algebra.self__mem__adjoin__singleton",
    module=LAT,
    text="A vector belongs to the algebraic span of its singleton.  "
    "( ~ lspsnid analog.)",
    hyps=hyps("a v"),
    concl=f"|- ( {CXV} -> X e. {ASN} )",
    steps=[
        ("w", "simpl", "", f"|- ( {CXV} -> {AW} )"),
        ("x", "simpr", "", f"|- ( {CXV} -> X e. V )"),
        ("sx", "snssd", "x", f"|- ( {CXV} -> {{ X }} C_ V )"),
        ("sidi", "aspssid", "a v",
         f"|- ( ( {AW} /\\ {{ X }} C_ V ) -> {{ X }} C_ {ASN} )"),
        ("sid", "syl2anc", "w sx sidi"),
        ("bii", "snssg", "",
         f"|- ( X e. V -> ( X e. {ASN} <-> {{ X }} C_ {ASN} ) )"),
        ("bi", "syl", "x bii"),
        ("qed", "mpbird", "sid bi"),
    ],
)

ANS = f"( A ` {NS} )"
asplsp = dict(
    label="asplsp", lean="Algebra.adjoin__span", module=LAT,
    text="The algebraic span of the linear span of a set of vectors is "
    "the algebraic span of the set.",
    hyps=hyps("a v l n"),
    concl=f"|- ( {CS} -> {ANS} = {AS} )",
    steps=[
        ("w", "simpl", "", f"|- ( {CS} -> {AW} )"),
        ("sv", "simpr", "", f"|- ( {CS} -> S C_ V )"),
        ("lmi", "assalmod", "", f"|- ( {AW} -> W e. LMod )"),
        ("lm", "syl", "w lmi"),
        ("sr", "aspsubrg", "a v", f"|- ( {CS} -> {AS} e. {SR} )"),
        ("ls", "asplss", "a v l", f"|- ( {CS} -> {AS} e. L )"),
        ("t", "jca", "sr ls"),
        ("ns", "lspssasp", "a v l n", f"|- ( {CS} -> {NS} C_ {AS} )"),
        ("pi", "aspssp", "a v l",
         f"|- ( ( {AW} /\\ ( {AS} e. {SR} /\\ {AS} e. L ) /\\ "
         f"{NS} C_ {AS} ) -> {ANS} C_ {AS} )"),
        ("le", "syl3anc", "w t ns pi"),
        ("nvi", "lspssv", "v n",
         f"|- ( ( W e. LMod /\\ S C_ V ) -> {NS} C_ V )"),
        ("nv", "syl2anc", "lm sv nvi"),
        ("sni", "lspssid", "v n",
         f"|- ( ( W e. LMod /\\ S C_ V ) -> S C_ {NS} )"),
        ("sn", "syl2anc", "lm sv sni"),
        ("gei", "aspss", "a v",
         f"|- ( ( {AW} /\\ {NS} C_ V /\\ S C_ {NS} ) -> {AS} C_ {ANS} )"),
        ("ge", "syl3anc", "w nv sn gei"),
        ("qed", "eqssd", "le ge"),
    ],
)

CR = f"( {AW} /\\ R e. K )"
CRR = "( C ` R )"
ACR = f"( A ` {{ {CRR} }} )"
aspsnascl = dict(
    label="aspsnascl", lean="Algebra.adjoin__singleton__algebraMap",
    module=LAT,
    text="The algebraic span of a lifted scalar is the set of lifted "
    "scalars.  Compare ~ asp0 .",
    hyps=hyps("a v l c f k"),
    concl=f"|- ( {CR} -> {ACR} = ran C )",
    steps=[
        ("w", "simpl", "", f"|- ( {CR} -> {AW} )"),
        ("r", "simpr", "", f"|- ( {CR} -> R e. K )"),
        ("sr", "rnasclsubrg", "c w"),
        ("rli", "rnascllss", "c l"),
        ("rl", "syl", "w rli"),
        ("t", "jca", "sr rl"),
        ("fn", "asclfn", "c f k"),
        ("cri", "fnfvelrn", "",
         f"|- ( ( C Fn K /\\ R e. K ) -> {CRR} e. ran C )"),
        ("crj", "mpan", "fn cri"),
        ("cr", "syl", "r crj"),
        ("pi", "aspsnssp", "a v l",
         f"|- ( ( {AW} /\\ {CRL} /\\ {CRR} e. ran C ) -> {ACR} C_ ran C )"),
        ("le", "syl3anc", "w t cr pi"),
        ("rvi", "subrgss", "v", f"|- ( ran C e. {SR} -> ran C C_ V )"),
        ("rv", "syl", "sr rvi"),
        ("cv", "sseldd", "rv cr"),
        ("sx", "snssd", "cv", f"|- ( {CR} -> {{ {CRR} }} C_ V )"),
        ("gei", "rnasclasp", "a v l c",
         f"|- ( ( {AW} /\\ {{ {CRR} }} C_ V ) -> ran C C_ {ACR} )"),
        ("ge", "syl2anc", "w sx gei"),
        ("qed", "eqssd", "le ge"),
    ],
)

C1 = f"( C ` {ONE} )"
aspsn1 = dict(
    label="aspsn1", lean="Algebra.adjoin__singleton__one", module=LAT,
    text="The algebraic span of the unit is the set of lifted scalars.  "
    "Compare ~ aspsnascl .",
    hyps=hyps("a v l c f u"),
    concl=f"|- ( {AW} -> ( A ` {{ .1. }} ) = ran C )",
    steps=[
        ("wid", "id", "", f"|- ( {AW} -> {AW} )"),
        ("fri", "assasca", "f", f"|- ( {AW} -> F e. Ring )"),
        ("kk", "eqid", "", "|- ( Base ` F ) = ( Base ` F )"),
        ("oe", "eqid", "", f"|- {ONE} = {ONE}"),
        ("oki", "ringidcl", "kk oe",
         f"|- ( F e. Ring -> {ONE} e. ( Base ` F ) )"),
        ("ok", "syl", "fri oki"),
        ("ei", "aspsnascl", "a v l c f kk",
         f"|- ( ( {AW} /\\ {ONE} e. ( Base ` F ) ) -> "
         f"( A ` {{ {C1} }} ) = ran C )"),
        ("e", "syl2anc", "wid ok ei"),
        ("lm", "assalmod", "", f"|- ( {AW} -> W e. LMod )"),
        ("rg", "assaring", "", f"|- ( {AW} -> W e. Ring )"),
        ("a1", "ascl1", "c f lm rg"),
        ("a2", "eqtr4di", "a1 u", f"|- ( {AW} -> {C1} = .1. )"),
        ("sn", "sneqd", "a2"),
        ("fv", "fveq2d", "sn",
         f"|- ( {AW} -> ( A ` {{ {C1} }} ) = ( A ` {{ .1. }} ) )"),
        ("qed", "eqtr3d", "fv e"),
    ],
)

ALL = [
    ascldrngf1, ascldrngeq, ascldrngeq0, ascldrngeq1, asclsubassa,
    rnascllss, rnasclasp, aspssp, aspssb, aspsnssp, aspeq, asp0, aspbas,
    lspssasp, aspsnid, asplsp, aspsnascl, aspsn1,
]
