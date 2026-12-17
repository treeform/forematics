"""Degrees, monic polynomials, units and roots of polynomials, from Mathlib."""
AUTHOR = "opus"
OPS = "Mathlib.Algebra.Polynomial.Degree.Operations"
LEMMAS = "Mathlib.Algebra.Polynomial.Degree.Lemmas"
UNITS = "Mathlib.Algebra.Polynomial.Degree.Units"
MONIC = "Mathlib.Algebra.Polynomial.Monic"
EDEFS = "Mathlib.Algebra.Polynomial.Eval.Defs"
ROOTS = "Mathlib.Algebra.Polynomial.Roots"

HY = ("y", "|- Y = ( Poly1 ` R )")
HP = ("p", "|- P = ( Poly1 ` R )")
HD = ("d", "|- D = ( deg1 ` R )")
HR = ("r", "|- ( ph -> R e. Ring )")
HBY = ("b", "|- B = ( Base ` Y )")
HB = ("b", "|- B = ( Base ` P )")
HK = ("k", "|- K = ( Base ` R )")
HA = ("a", "|- A = ( algSc ` P )")
HX = ("x", "|- X = ( var1 ` R )")
HM = ("m", "|- M = ( Monic1p ` R )")
UB = "( Base ` P )"
ZP = "( 0g ` P )"
ZR = "( 0g ` R )"
OR = "( 1r ` R )"
DG = "( deg1 ` R )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


deg1addr = dict(
    label="deg1addr", lean="Polynomial.degree__add__eq__right__of__degree__lt",
    module=OPS,
    text="The degree of a sum is the degree of the second summand when it "
    "is larger than the degree of the first.  Compare ~ deg1add .",
    hyps=[HY, HD, HR, HBY, ("p", "|- .+ = ( +g ` Y )"),
          ("f", "|- ( ph -> F e. B )"), ("g", "|- ( ph -> G e. B )"),
          ("l", "|- ( ph -> ( D ` F ) < ( D ` G ) )")],
    concl="|- ( ph -> ( D ` ( F .+ G ) ) = ( D ` G ) )",
    steps=[
        ("a", "deg1add", "y d r b p g f l",
         "|- ( ph -> ( D ` ( G .+ F ) ) = ( D ` G ) )"),
        ("yri", "ply1ring", "y", "|- ( R e. Ring -> Y e. Ring )"),
        ("yr", "syl", "r yri"),
        ("ci", "ringcom", "b p",
         "|- ( ( Y e. Ring /\\ F e. B /\\ G e. B ) -> "
         "( F .+ G ) = ( G .+ F ) )"),
        ("c", "syl3anc", "yr f g ci"),
        ("e", "fveq2d", "c",
         "|- ( ph -> ( D ` ( F .+ G ) ) = ( D ` ( G .+ F ) ) )"),
        ("qed", "eqtrd", "e a"),
    ],
)

NY = "( invg ` Y )"
deg1subr = dict(
    label="deg1subr", lean="Polynomial.degree__sub__eq__right__of__degree__lt",
    module=OPS,
    text="The degree of a difference is the degree of the subtrahend when "
    "it is larger than the degree of the minuend.  Compare ~ deg1sub .",
    hyps=[HY, HD, HR, HBY, ("m", "|- .- = ( -g ` Y )"),
          ("f", "|- ( ph -> F e. B )"), ("g", "|- ( ph -> G e. B )"),
          ("l", "|- ( ph -> ( D ` F ) < ( D ` G ) )")],
    concl="|- ( ph -> ( D ` ( F .- G ) ) = ( D ` G ) )",
    steps=[
        ("a", "deg1sub", "y d r b m g f l",
         "|- ( ph -> ( D ` ( G .- F ) ) = ( D ` G ) )"),
        eqid("ne", NY),
        ("yri", "ply1ring", "y", "|- ( R e. Ring -> Y e. Ring )"),
        ("yr", "syl", "r yri"),
        ("ygi", "ringgrp", "", "|- ( Y e. Ring -> Y e. Grp )"),
        ("yg", "syl", "yr ygi"),
        ("sci", "grpsubcl", "b m",
         "|- ( ( Y e. Grp /\\ F e. B /\\ G e. B ) -> ( F .- G ) e. B )"),
        ("sc", "syl3anc", "yg f g sci"),
        ("iv", "deg1invg", "y d r b ne sc",
         f"|- ( ph -> ( D ` ( {NY} ` ( F .- G ) ) ) = "
         "( D ` ( F .- G ) ) )"),
        ("gii", "grpinvsub", "b m ne",
         "|- ( ( Y e. Grp /\\ F e. B /\\ G e. B ) -> "
         f"( {NY} ` ( F .- G ) ) = ( G .- F ) )"),
        ("gi", "syl3anc", "yg f g gii"),
        ("e", "fveq2d", "gi",
         f"|- ( ph -> ( D ` ( {NY} ` ( F .- G ) ) ) = "
         "( D ` ( G .- F ) ) )"),
        ("h", "eqtr3d", "iv e"),
        ("qed", "eqtrd", "h a"),
    ],
)

P3 = "( R e. Domn /\\ ( F e. K /\\ F =/= .0. ) /\\ G e. B )"
GC = "( G .x. ( A ` F ) )"
C1 = f"( {P3} /\\ G = {ZP} )"
C2 = f"( {P3} /\\ G =/= {ZP} )"
deg1mul3r = dict(
    label="deg1mul3r", lean="Polynomial.degree__mul__C", module=LEMMAS,
    text="Multiplying a polynomial on the right by a nonzero constant "
    "polynomial over a domain does not change its degree.  Compare "
    "~ deg1mul3 .",
    hyps=[HD, HP, HK, HB, ("t", "|- .x. = ( .r ` P )"), HA,
          ("z", "|- .0. = ( 0g ` R )")],
    concl=f"|- ( {P3} -> ( D ` {GC} ) = ( D ` G ) )",
    steps=[
        ("rd", "simp1", "", f"|- ( {P3} -> R e. Domn )"),
        ("rri", "domnring", "", "|- ( R e. Domn -> R e. Ring )"),
        ("rr", "syl", "rd rri"),
        ("fk", "simp2l", "", f"|- ( {P3} -> F e. K )"),
        ("fn", "simp2r", "", f"|- ( {P3} -> F =/= .0. )"),
        ("gb", "simp3", "", f"|- ( {P3} -> G e. B )"),
        eqid("ze", ZP),
        ("cbi", "ply1sclcl", "p a k b",
         "|- ( ( R e. Ring /\\ F e. K ) -> ( A ` F ) e. B )"),
        ("cb", "syl2anc", "rr fk cbi"),
        ("yri", "ply1ring", "p", "|- ( R e. Ring -> P e. Ring )"),
        ("yr", "syl", "rr yri"),
        ("ga", "simpr", "", f"|- ( {C1} -> G = {ZP} )"),
        ("o", "oveq1d", "ga",
         f"|- ( {C1} -> {GC} = ( {ZP} .x. ( A ` F ) ) )"),
        ("lzi", "ringlz", "b t ze",
         "|- ( ( P e. Ring /\\ ( A ` F ) e. B ) -> "
         f"( {ZP} .x. ( A ` F ) ) = {ZP} )"),
        ("lz", "syl2anc", "yr cb lzi"),
        ("lza", "adantr", "lz",
         f"|- ( {C1} -> ( {ZP} .x. ( A ` F ) ) = {ZP} )"),
        ("op", "eqtrd", "o lza"),
        ("oq", "eqtr4d", "op ga"),
        ("ca", "fveq2d", "oq",
         f"|- ( {C1} -> ( D ` {GC} ) = ( D ` G ) )"),
        ("rd2", "adantr", "rd", f"|- ( {C2} -> R e. Domn )"),
        ("rr2", "adantr", "rr", f"|- ( {C2} -> R e. Ring )"),
        ("gb2", "adantr", "gb", f"|- ( {C2} -> G e. B )"),
        ("gn", "simpr", "", f"|- ( {C2} -> G =/= {ZP} )"),
        ("cb2", "adantr", "cb", f"|- ( {C2} -> ( A ` F ) e. B )"),
        ("cni", "ply1scln0", "p a z ze k",
         "|- ( ( R e. Ring /\\ F e. K /\\ F =/= .0. ) -> "
         f"( A ` F ) =/= {ZP} )"),
        ("cn", "syl3anc", "rr fk fn cni"),
        ("cn2", "adantr", "cn", f"|- ( {C2} -> ( A ` F ) =/= {ZP} )"),
        ("m", "deg1mul", "d p b t ze rd2 gb2 gn cb2 cn2",
         f"|- ( {C2} -> ( D ` {GC} ) = "
         "( ( D ` G ) + ( D ` ( A ` F ) ) ) )"),
        ("dsi", "deg1scl", "d p k a z",
         "|- ( ( R e. Ring /\\ F e. K /\\ F =/= .0. ) -> "
         "( D ` ( A ` F ) ) = 0 )"),
        ("ds", "syl3anc", "rr fk fn dsi"),
        ("ds2", "adantr", "ds", f"|- ( {C2} -> ( D ` ( A ` F ) ) = 0 )"),
        ("o2", "oveq2d", "ds2",
         f"|- ( {C2} -> ( ( D ` G ) + ( D ` ( A ` F ) ) ) = "
         "( ( D ` G ) + 0 ) )"),
        ("dgi", "deg1nn0cl", "d p ze b",
         f"|- ( ( R e. Ring /\\ G e. B /\\ G =/= {ZP} ) -> "
         "( D ` G ) e. NN0 )"),
        ("dg", "syl3anc", "rr2 gb2 gn dgi"),
        ("dgc", "nn0cnd", "dg"),
        ("ar", "addridd", "dgc"),
        ("m2", "eqtrd", "m o2"),
        ("cb3", "eqtrd", "m2 ar"),
        ("qed", "pm2.61dane", "ca cb3"),
    ],
)

P4 = "( R e. Ring /\\ F e. B /\\ ( D ` F ) = 0 )"
C0 = "( ( coe1 ` F ) ` 0 )"
deg1eq0 = dict(
    label="deg1eq0", lean="Polynomial.eq__C__of__degree__eq__zero", module=OPS,
    text="A polynomial of degree zero is the constant polynomial of its "
    "constant coefficient.  Compare ~ deg1le0 .",
    hyps=[HD, HP, HB, HA],
    concl=f"|- ( {P4} -> F = ( A ` {C0} ) )",
    steps=[
        ("r", "simp1", "", f"|- ( {P4} -> R e. Ring )"),
        ("f", "simp2", "", f"|- ( {P4} -> F e. B )"),
        ("e", "simp3", "", f"|- ( {P4} -> ( D ` F ) = 0 )"),
        ("z", "0le0", ""),
        ("zz", "a1i", "z", f"|- ( {P4} -> 0 <_ 0 )"),
        ("l", "eqbrtrd", "e zz"),
        ("bi", "deg1le0", "d p b a",
         "|- ( ( R e. Ring /\\ F e. B ) -> ( ( D ` F ) <_ 0 <-> "
         f"F = ( A ` {C0} ) ) )"),
        ("b2", "syl2anc", "r f bi"),
        ("qed", "mpbid", "l b2"),
    ],
)

PN = "( R e. NzRing /\\ N e. K )"
XA = "( X .+ ( A ` N ) )"
GM = "( .g ` ( mulGrp ` P ) )"


def xsteps():
    """Returns steps giving the ring, the variable and the constant."""
    return [
        ("rz", "simpl", "", f"|- ( {PN} -> R e. NzRing )"),
        ("n", "simpr", "", f"|- ( {PN} -> N e. K )"),
        ("rri", "nzrring", "", "|- ( R e. NzRing -> R e. Ring )"),
        ("rr", "syl", "rz rri"),
        eqid("be", UB),
        ("xbi", "vr1cl", "x p be", f"|- ( R e. Ring -> X e. {UB} )"),
        ("xb", "syl", "rr xbi"),
        ("cbi", "ply1sclcl", "p a k be",
         f"|- ( ( R e. Ring /\\ N e. K ) -> ( A ` N ) e. {UB} )"),
        ("cb", "syl2anc", "rr n cbi"),
    ]


deg1xaddc = dict(
    label="deg1xaddc", lean="Polynomial.degree__X__add__C", module=OPS,
    text="The variable plus a constant polynomial has degree one over a "
    "nonzero ring.  Compare ~ ply1remlem , which treats the variable minus "
    "a constant over commutative rings.",
    hyps=[HD, HP, HX, HK, HA, ("q", "|- .+ = ( +g ` P )")],
    concl=f"|- ( {PN} -> ( D ` {XA} ) = 1 )",
    steps=xsteps() + [
        eqid("ne", "( mulGrp ` P )"),
        eqid("ge", GM),
        ("on", "1nn0", ""),
        ("pwi", "deg1pw", "d p x ne ge",
         f"|- ( ( R e. NzRing /\\ 1 e. NN0 ) -> ( D ` ( 1 {GM} X ) ) = 1 )"),
        ("pw", "mpan2", "on pwi"),
        ("pw2", "syl", "rz pw"),
        ("mb", "mgpbas", "ne be", f"|- {UB} = ( Base ` ( mulGrp ` P ) )"),
        ("m1i", "mulg1", "mb ge", f"|- ( X e. {UB} -> ( 1 {GM} X ) = X )"),
        ("m1", "syl", "xb m1i"),
        ("m1f", "fveq2d", "m1",
         f"|- ( {PN} -> ( D ` ( 1 {GM} X ) ) = ( D ` X ) )"),
        ("dx", "eqtr3d", "m1f pw2"),
        ("sli", "deg1sclle", "d p k a",
         "|- ( ( R e. Ring /\\ N e. K ) -> ( D ` ( A ` N ) ) <_ 0 )"),
        ("sl", "syl2anc", "rr n sli"),
        ("xri", "deg1xrcl", "d p be",
         f"|- ( ( A ` N ) e. {UB} -> ( D ` ( A ` N ) ) e. RR* )"),
        ("xr", "syl", "cb xri"),
        ("z0", "0xr", ""),
        ("z0a", "a1i", "z0", f"|- ( {PN} -> 0 e. RR* )"),
        ("o1", "1xr", ""),
        ("o1a", "a1i", "o1", f"|- ( {PN} -> 1 e. RR* )"),
        ("lt01", "0lt1", ""),
        ("lta", "a1i", "lt01", f"|- ( {PN} -> 0 < 1 )"),
        ("lt", "xrlelttrd", "xr z0a o1a sl lta"),
        ("lt2", "breqtrrd", "lt dx"),
        ("ad", "deg1add", "p d rr be q xb cb lt2",
         f"|- ( {PN} -> ( D ` {XA} ) = ( D ` X ) )"),
        ("qed", "eqtrd", "ad dx"),
    ],
)

mon1pxaddc = dict(
    label="mon1pxaddc", lean="Polynomial.monic__X__add__C", module=MONIC,
    text="The variable plus a constant polynomial is monic over a nonzero "
    "ring.  Compare ~ ply1remlem , which treats the variable minus a "
    "constant over commutative rings.",
    hyps=[HP, HX, HK, HA, ("q", "|- .+ = ( +g ` P )"), HM],
    concl=f"|- ( {PN} -> {XA} e. M )",
    steps=xsteps() + [
        ("yri", "ply1ring", "p", "|- ( R e. Ring -> P e. Ring )"),
        ("yr", "syl", "rr yri"),
        ("qbi", "ringacl", "be q",
         f"|- ( ( P e. Ring /\\ X e. {UB} /\\ ( A ` N ) e. {UB} ) -> "
         f"{XA} e. {UB} )"),
        ("qb", "syl3anc", "yr xb cb qbi"),
        eqid("de", DG),
        eqid("ze", ZP),
        eqid("ze0", ZR),
        eqid("oe", OR),
        eqid("qe", "( +g ` R )"),
        ("dq", "deg1xaddc", "de p x k a q",
         f"|- ( {PN} -> ( {DG} ` {XA} ) = 1 )"),
        ("nbi", "deg1nn0clb", "de p ze be",
         f"|- ( ( R e. Ring /\\ {XA} e. {UB} ) -> ( {XA} =/= {ZP} <-> "
         f"( {DG} ` {XA} ) e. NN0 ) )"),
        ("nb", "syl2anc", "rr qb nbi"),
        ("on", "1nn0", ""),
        ("on1", "a1i", "on", f"|- ( {PN} -> 1 e. NN0 )"),
        ("dn", "eqeltrd", "dq on1"),
        ("nz", "mpbird", "dn nb"),
        ("f1", "fveq2d", "dq",
         f"|- ( {PN} -> ( ( coe1 ` {XA} ) ` ( {DG} ` {XA} ) ) = "
         f"( ( coe1 ` {XA} ) ` 1 ) )"),
        ("cai", "coe1addfv", "p be q qe",
         f"|- ( ( ( R e. Ring /\\ X e. {UB} /\\ ( A ` N ) e. {UB} ) /\\ "
         f"1 e. NN0 ) -> ( ( coe1 ` {XA} ) ` 1 ) = "
         "( ( ( coe1 ` X ) ` 1 ) ( +g ` R ) "
         "( ( coe1 ` ( A ` N ) ) ` 1 ) ) )"),
        ("ca", "syl31anc", "rr xb cb on1 cai"),
        ("v1i", "coe1vr11", "p x ze0 oe",
         f"|- ( R e. Ring -> ( ( coe1 ` X ) ` 1 ) = {OR} )"),
        ("v1", "syl", "rr v1i"),
        ("sfi", "coe1sclfv", "p a k ze0",
         "|- ( ( R e. Ring /\\ N e. K /\\ 1 e. NN0 ) -> "
         f"( ( coe1 ` ( A ` N ) ) ` 1 ) = if ( 1 = 0 , N , {ZR} ) )"),
        ("sf", "syl3anc", "rr n on1 sfi"),
        ("one0", "ax-1ne0", ""),
        ("ifn", "ifnefalse", "",
         f"|- ( 1 =/= 0 -> if ( 1 = 0 , N , {ZR} ) = {ZR} )"),
        ("ifi", "ax-mp", "one0 ifn"),
        ("sf2", "eqtrdi", "sf ifi"),
        ("o12", "oveq12d", "v1 sf2",
         f"|- ( {PN} -> ( ( ( coe1 ` X ) ` 1 ) ( +g ` R ) "
         f"( ( coe1 ` ( A ` N ) ) ` 1 ) ) = ( {OR} ( +g ` R ) {ZR} ) )"),
        ("rgi", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("rg", "syl", "rr rgi"),
        ("oci", "ringidcl", "k oe", f"|- ( R e. Ring -> {OR} e. K )"),
        ("oc", "syl", "rr oci"),
        ("gri", "grprid", "k qe ze0",
         f"|- ( ( R e. Grp /\\ {OR} e. K ) -> "
         f"( {OR} ( +g ` R ) {ZR} ) = {OR} )"),
        ("gr", "syl2anc", "rg oc gri"),
        ("l1", "eqtrd", "f1 ca"),
        ("l2", "eqtrd", "l1 o12"),
        ("lc", "eqtrd", "l2 gr"),
        ("mi", "ismon1p", "p be ze de m oe",
         f"|- ( {XA} e. M <-> ( {XA} e. {UB} /\\ {XA} =/= {ZP} /\\ "
         f"( ( coe1 ` {XA} ) ` ( {DG} ` {XA} ) ) = {OR} ) )"),
        ("qed", "syl3anbrc", "qb nz lc mi"),
    ],
)

FG = "( F .x. G )"
S2 = "( ( D ` F ) + ( D ` G ) )"
LF = "( ( coe1 ` F ) ` ( D ` F ) )"
deg1mulmon = dict(
    label="deg1mulmon", lean="Polynomial.Monic.degree__mul", module=OPS,
    text="The degree of a product of a nonzero polynomial with a monic "
    "polynomial is the sum of the degrees, over any ring.  Compare "
    "~ deg1mul2 , where the leading coefficient of the left factor is "
    "regular.",
    hyps=[HD, HP, HB, ("t", "|- .x. = ( .r ` P )"),
          ("z", "|- .0. = ( 0g ` P )"), HM, HR,
          ("f", "|- ( ph -> F e. B )"), ("fz", "|- ( ph -> F =/= .0. )"),
          ("g", "|- ( ph -> G e. M )")],
    concl=f"|- ( ph -> ( D ` {FG} ) = {S2} )",
    steps=[
        ("gbi", "mon1pcl", "p b m", "|- ( G e. M -> G e. B )"),
        ("gb", "syl", "g gbi"),
        ("gni", "mon1pn0", "p z m", "|- ( G e. M -> G =/= .0. )"),
        ("gn", "syl", "g gni"),
        ("dfi", "deg1nn0cl", "d p z b",
         "|- ( ( R e. Ring /\\ F e. B /\\ F =/= .0. ) -> "
         "( D ` F ) e. NN0 )"),
        ("df", "syl3anc", "r f fz dfi"),
        ("dgi", "deg1nn0cl", "d p z b",
         "|- ( ( R e. Ring /\\ G e. B /\\ G =/= .0. ) -> "
         "( D ` G ) e. NN0 )"),
        ("dg", "syl3anc", "r gb gn dgi"),
        ("fr", "nn0red", "df"),
        ("gr", "nn0red", "dg"),
        ("lf", "leidd", "fr"),
        ("lg", "leidd", "gr"),
        ("le", "deg1mulle2", "p d r b t f gb df dg lf lg"),
        eqid("ue", "( .r ` R )"),
        eqid("oe", OR),
        eqid("ze0", ZR),
        eqid("ke", "( Base ` R )"),
        eqid("ce", "( coe1 ` F )"),
        eqid("ce2", f"( coe1 ` {FG} )"),
        ("c4", "coe1mul4", "p t ue b d z r f fz gb gn",
         f"|- ( ph -> ( ( coe1 ` {FG} ) ` {S2} ) = "
         f"( {LF} ( .r ` R ) ( ( coe1 ` G ) ` ( D ` G ) ) ) )"),
        ("gli", "mon1pldg", "d oe m",
         f"|- ( G e. M -> ( ( coe1 ` G ) ` ( D ` G ) ) = {OR} )"),
        ("gl", "syl", "g gli"),
        ("o2", "oveq2d", "gl",
         f"|- ( ph -> ( {LF} ( .r ` R ) ( ( coe1 ` G ) ` ( D ` G ) ) ) = "
         f"( {LF} ( .r ` R ) {OR} ) )"),
        ("lki", "coe1fvalcl", "ce b p ke",
         f"|- ( ( F e. B /\\ ( D ` F ) e. NN0 ) -> {LF} e. ( Base ` R ) )"),
        ("lk", "syl2anc", "f df lki"),
        ("rdi", "ringridm", "ke ue oe",
         f"|- ( ( R e. Ring /\\ {LF} e. ( Base ` R ) ) -> "
         f"( {LF} ( .r ` R ) {OR} ) = {LF} )"),
        ("rd", "syl2anc", "r lk rdi"),
        ("cc", "eqtrd", "c4 o2"),
        ("cc2", "eqtrd", "cc rd"),
        ("ldi", "deg1ldg", "d p z b ze0 ce",
         "|- ( ( R e. Ring /\\ F e. B /\\ F =/= .0. ) -> "
         f"{LF} =/= {ZR} )"),
        ("ld", "syl3anc", "r f fz ldi"),
        ("cn", "eqnetrd", "cc2 ld"),
        ("yri", "ply1ring", "p", "|- ( R e. Ring -> P e. Ring )"),
        ("yr", "syl", "r yri"),
        ("pbi", "ringcl", "b t",
         f"|- ( ( P e. Ring /\\ F e. B /\\ G e. B ) -> {FG} e. B )"),
        ("pb", "syl3anc", "yr f gb pbi"),
        ("sn", "nn0addcld", "df dg"),
        ("gei", "deg1ge", "d p b ze0 ce2",
         f"|- ( ( {FG} e. B /\\ {S2} e. NN0 /\\ "
         f"( ( coe1 ` {FG} ) ` {S2} ) =/= {ZR} ) -> "
         f"{S2} <_ ( D ` {FG} ) )"),
        ("ge", "syl3anc", "pb sn cn gei"),
        ("x1i", "deg1xrcl", "d p b",
         f"|- ( {FG} e. B -> ( D ` {FG} ) e. RR* )"),
        ("x1", "syl", "pb x1i"),
        ("snr", "nn0red", "sn"),
        ("x2", "rexrd", "snr"),
        ("qed", "xrletrid", "x1 x2 le ge"),
    ],
)

P5 = "( R e. Ring /\\ F e. M /\\ ( D ` F ) = 0 )"
AS = "( algSc ` P )"
mon1peq1 = dict(
    label="mon1peq1", lean="Polynomial.eq__one__of__monic__natDegree__zero",
    module=OPS,
    text="A monic polynomial of degree zero is the polynomial one.",
    hyps=[HD, HP, HM, ("o", "|- .1. = ( 1r ` P )")],
    concl=f"|- ( {P5} -> F = .1. )",
    steps=[
        ("r", "simp1", "", f"|- ( {P5} -> R e. Ring )"),
        ("fm", "simp2", "", f"|- ( {P5} -> F e. M )"),
        ("e", "simp3", "", f"|- ( {P5} -> ( D ` F ) = 0 )"),
        eqid("be", UB),
        eqid("ae", AS),
        eqid("oe", OR),
        ("fbi", "mon1pcl", "p be m", f"|- ( F e. M -> F e. {UB} )"),
        ("fb", "syl", "fm fbi"),
        ("ci", "deg1eq0", "d p be ae",
         f"|- ( ( R e. Ring /\\ F e. {UB} /\\ ( D ` F ) = 0 ) -> "
         f"F = ( {AS} ` {C0} ) )"),
        ("c", "syl3anc", "r fb e ci"),
        ("li", "mon1pldg", "d oe m",
         f"|- ( F e. M -> ( ( coe1 ` F ) ` ( D ` F ) ) = {OR} )"),
        ("l", "syl", "fm li"),
        ("l3", "fveq2d", "e",
         f"|- ( {P5} -> ( ( coe1 ` F ) ` ( D ` F ) ) = {C0} )"),
        ("l4", "eqtr3d", "l3 l"),
        ("l5", "fveq2d", "l4",
         f"|- ( {P5} -> ( {AS} ` {C0} ) = ( {AS} ` {OR} ) )"),
        ("s1i", "ply1scl1", "p ae oe o",
         f"|- ( R e. Ring -> ( {AS} ` {OR} ) = .1. )"),
        ("s1", "syl", "r s1i"),
        ("l6", "eqtrd", "l5 s1"),
        ("qed", "eqtrd", "c l6"),
    ],
)

IP = "( invr ` P )"
IF = f"( {IP} ` F )"
TP = "( .r ` P )"
GF = f"( {IF} {TP} F )"


def unitdeg(c, deg, de, rr, nz, fb, fn, prod, one):
    """Returns steps showing that a unit with an inverse has degree zero."""
    return [
        ("fu", "simpr", "", f"|- ( {c} -> F e. U )"),
        eqid("ie", IP),
        eqid("te", TP),
        eqid("me", "( Monic1p ` R )"),
        ("pri", "ply1ring", "p", "|- ( R e. Ring -> P e. Ring )"),
        ("pr", "syl", f"{rr} pri"),
        ("pzi", "ply1nz", "p", "|- ( R e. NzRing -> P e. NzRing )"),
        ("pz", "syl", f"{nz} pzi"),
        ("gui", "unitinvcl", "u ie",
         f"|- ( ( P e. Ring /\\ F e. U ) -> {IF} e. U )"),
        ("gu", "syl2anc", "pr fu gui"),
        ("gbi", "unitcl", "be u", f"|- ( {IF} e. U -> {IF} e. {UB} )"),
        ("gb", "syl", "gu gbi"),
        ("gni", "nzrunit", "u zp",
         f"|- ( ( P e. NzRing /\\ {IF} e. U ) -> {IF} =/= {ZP} )"),
        ("gn", "syl2anc", "pz gu gni"),
        ("dm", prod[0], prod[1],
         f"|- ( {c} -> ( {deg} ` {GF} ) = "
         f"( ( {deg} ` {IF} ) + ( {deg} ` F ) ) )"),
        ("lii", "unitlinv", "u ie te o",
         f"|- ( ( P e. Ring /\\ F e. U ) -> {GF} = {one} )"),
        ("li", "syl2anc", "pr fu lii"),
        ("d1", "fveq2d", "li",
         f"|- ( {c} -> ( {deg} ` {GF} ) = ( {deg} ` {one} ) )"),
        ("mii", "mon1pid", f"p o me {de}",
         f"|- ( R e. NzRing -> ( {one} e. ( Monic1p ` R ) /\\ "
         f"( {deg} ` {one} ) = 0 ) )"),
        ("mi", "syl", f"{nz} mii"),
        ("mi2", "simprd", "mi"),
        ("s0", "eqtr3d", "dm d1"),
        ("s1", "eqtrd", "s0 mi2"),
        ("dgi", "deg1nn0cl", f"{de} p zp be",
         f"|- ( ( R e. Ring /\\ {IF} e. {UB} /\\ {IF} =/= {ZP} ) -> "
         f"( {deg} ` {IF} ) e. NN0 )"),
        ("dg", "syl3anc", f"{rr} gb gn dgi"),
        ("dfi", "deg1nn0cl", f"{de} p zp be",
         f"|- ( ( R e. Ring /\\ F e. {UB} /\\ F =/= {ZP} ) -> "
         f"( {deg} ` F ) e. NN0 )"),
        ("df", "syl3anc", f"{rr} {fb} {fn} dfi"),
        ("dgr", "nn0red", "dg"),
        ("dg0", "nn0ge0d", "dg"),
        ("dfr", "nn0red", "df"),
        ("df0", "nn0ge0d", "df"),
        ("adi", "add20", "",
         f"|- ( ( ( ( {deg} ` {IF} ) e. RR /\\ 0 <_ ( {deg} ` {IF} ) ) /\\ "
         f"( ( {deg} ` F ) e. RR /\\ 0 <_ ( {deg} ` F ) ) ) -> "
         f"( ( ( {deg} ` {IF} ) + ( {deg} ` F ) ) = 0 <-> "
         f"( ( {deg} ` {IF} ) = 0 /\\ ( {deg} ` F ) = 0 ) ) )"),
        ("ad", "syl22anc", "dgr dg0 dfr df0 adi"),
        ("a2", "mpbid", "s1 ad"),
        ("fd0", "simprd", "a2"),
    ]


P6 = "( R e. Ring /\\ F e. M )"
C6 = f"( {P6} /\\ F e. U )"
mon1punit = dict(
    label="mon1punit", lean="Polynomial.Monic.isUnit__iff", module=MONIC,
    text="A monic polynomial is a unit iff it is the polynomial one.",
    hyps=[HP, HM, ("u", "|- U = ( Unit ` P )"),
          ("o", "|- .1. = ( 1r ` P )")],
    concl=f"|- ( {P6} -> ( F e. U <-> F = .1. ) )",
    steps=[
        ("r", "simpl", "", f"|- ( {P6} -> R e. Ring )"),
        ("fm", "simpr", "", f"|- ( {P6} -> F e. M )"),
        eqid("be", UB),
        eqid("de", DG),
        eqid("ze0", ZR),
        eqid("oe", OR),
        eqid("zp", ZP),
        eqid("ce", "( coe1 ` F )"),
        ("fbi", "mon1pcl", "p be m", f"|- ( F e. M -> F e. {UB} )"),
        ("fb", "syl", "fm fbi"),
        ("fni", "mon1pn0", "p zp m", f"|- ( F e. M -> F =/= {ZP} )"),
        ("fn", "syl", "fm fni"),
        ("ldi", "deg1ldg", "de p zp be ze0 ce",
         f"|- ( ( R e. Ring /\\ F e. {UB} /\\ F =/= {ZP} ) -> "
         f"( ( coe1 ` F ) ` ( {DG} ` F ) ) =/= {ZR} )"),
        ("ld", "syl3anc", "r fb fn ldi"),
        ("mli", "mon1pldg", "de oe m",
         f"|- ( F e. M -> ( ( coe1 ` F ) ` ( {DG} ` F ) ) = {OR} )"),
        ("ml", "syl", "fm mli"),
        ("on", "eqnetrrd", "ml ld"),
        ("nzi", "isnzr", "oe ze0",
         f"|- ( R e. NzRing <-> ( R e. Ring /\\ {OR} =/= {ZR} ) )"),
        ("nz", "sylanbrc", "r on nzi"),
        ("rc", "adantr", "r", f"|- ( {C6} -> R e. Ring )"),
        ("nzc", "adantr", "nz", f"|- ( {C6} -> R e. NzRing )"),
        ("fmc", "adantr", "fm", f"|- ( {C6} -> F e. M )"),
        ("fbc", "adantr", "fb", f"|- ( {C6} -> F e. {UB} )"),
        ("fnc", "adantr", "fn", f"|- ( {C6} -> F =/= {ZP} )"),
    ] + unitdeg(C6, DG, "de", "rc", "nzc", "fbc", "fnc",
                ("deg1mulmon", "de p be te zp m rc gb gn fmc"), ".1.") + [
        ("e1i", "mon1peq1", "de p m o",
         f"|- ( ( R e. Ring /\\ F e. M /\\ ( {DG} ` F ) = 0 ) -> F = .1. )"),
        ("e1", "syl3anc", "rc fmc fd0 e1i"),
        ("fw", "ex", "e1", f"|- ( {P6} -> ( F e. U -> F = .1. ) )"),
        ("pr0", "ply1ring", "p", "|- ( R e. Ring -> P e. Ring )"),
        ("pr1", "syl", "r pr0"),
        ("1ui", "1unit", "u o", "|- ( P e. Ring -> .1. e. U )"),
        ("1u", "syl", "pr1 1ui"),
        ("bwi", "eleq1a", "", "|- ( .1. e. U -> ( F = .1. -> F e. U ) )"),
        ("bw", "syl", "1u bwi"),
        ("qed", "impbid", "fw bw"),
    ],
)

P7 = "( R e. Domn /\\ F e. U )"
deg1unit = dict(
    label="deg1unit", lean="Polynomial.degree__eq__zero__of__isUnit",
    module=UNITS,
    text="A unit of the polynomial ring over a domain has degree zero.  "
    "Compare ~ ply1unit for fields.",
    hyps=[HD, HP, ("u", "|- U = ( Unit ` P )")],
    concl=f"|- ( {P7} -> ( D ` F ) = 0 )",
    steps=[
        ("rd", "simpl", "", f"|- ( {P7} -> R e. Domn )"),
        ("rri", "domnring", "", "|- ( R e. Domn -> R e. Ring )"),
        ("rr", "syl", "rd rri"),
        ("nzi", "domnnzr", "", "|- ( R e. Domn -> R e. NzRing )"),
        ("nz", "syl", "rd nzi"),
        eqid("be", UB),
        eqid("o", "( 1r ` P )"),
        eqid("zp", ZP),
        ("fbi", "unitcl", "be u", f"|- ( F e. U -> F e. {UB} )"),
        ("fb0", "simpr", "", f"|- ( {P7} -> F e. U )"),
        ("fb", "syl", "fb0 fbi"),
        ("fni", "nzrunit", "u zp",
         f"|- ( ( P e. NzRing /\\ F e. U ) -> F =/= {ZP} )"),
        ("pz0", "ply1nz", "p", "|- ( R e. NzRing -> P e. NzRing )"),
        ("pz1", "syl", "nz pz0"),
        ("fn", "syl2anc", "pz1 fb0 fni"),
    ] + unitdeg(P7, "D", "d", "rr", "nz", "fb", "fn",
                ("deg1mul", "d p be te zp rd gb gn fb fn"), "( 1r ` P )"),
)

P8 = "( R e. IDomn /\\ ( M e. U /\\ N e. U ) /\\ Y e. B )"
OM = "( ( O ` M ) ` Y )"
ON = "( ( O ` N ) ` Y )"
OMN = "( ( O ` ( M .xb N ) ) ` Y )"
evl1mulrt = dict(
    label="evl1mulrt", lean="Polynomial.root__mul", module=EDEFS,
    text="Over an integral domain, a point is a root of a product of "
    "polynomials iff it is a root of one of the factors.  Compare "
    "~ ply1mulrtss .",
    hyps=[("q", "|- O = ( eval1 ` R )"), HP, ("b", "|- B = ( Base ` R )"),
          ("u", "|- U = ( Base ` P )"), ("t", "|- .xb = ( .r ` P )"),
          ("s", "|- .x. = ( .r ` R )"), ("z", "|- .0. = ( 0g ` R )")],
    concl=f"|- ( {P8} -> ( {OMN} = .0. <-> ( {OM} = .0. \\/ {ON} = .0. ) ) )",
    steps=[
        ("ri", "simp1", "", f"|- ( {P8} -> R e. IDomn )"),
        ("mn", "simp2", "", f"|- ( {P8} -> ( M e. U /\\ N e. U ) )"),
        ("y", "simp3", "", f"|- ( {P8} -> Y e. B )"),
        ("ml", "simp2l", "", f"|- ( {P8} -> M e. U )"),
        ("nl", "simp2r", "", f"|- ( {P8} -> N e. U )"),
        ("ic", "idomcringd", "ri"),
        ("dm", "idomdomd", "ri"),
        ("evi", "evl1mulfv", "q p b u t s",
         f"|- ( ( R e. CRing /\\ ( M e. U /\\ N e. U ) /\\ Y e. B ) -> "
         f"{OMN} = ( {OM} .x. {ON} ) )"),
        ("ev", "syl3anc", "ic mn y evi"),
        ("e1", "eqeq1d", "ev",
         f"|- ( {P8} -> ( {OMN} = .0. <-> ( {OM} .x. {ON} ) = .0. ) )"),
        ("vm", "fveval1fvcl", "q p b u ic y ml"),
        ("vn", "fveval1fvcl", "q p b u ic y nl"),
        ("dzi", "domneq0", "b s z",
         f"|- ( ( R e. Domn /\\ {OM} e. B /\\ {ON} e. B ) -> "
         f"( ( {OM} .x. {ON} ) = .0. <-> ( {OM} = .0. \\/ {ON} = .0. ) ) )"),
        ("dz", "syl3anc", "dm vm vn dzi"),
        ("qed", "bitrd", "e1 dz"),
    ],
)

P9 = "( R e. CRing /\\ N e. K /\\ Y e. K )"
XS = "( X .- ( A ` N ) )"
evl1xsubrt = dict(
    label="evl1xsubrt", lean="Polynomial.root__X__sub__C", module=EDEFS,
    text="A point ` Y ` is a root of ` X - N ` iff ` N = Y ` .  Compare "
    "~ ply1remlem .",
    hyps=[("o", "|- O = ( eval1 ` R )"), HP, HK, HX,
          ("m", "|- .- = ( -g ` P )"), HA, ("g", f"|- G = {XS}"),
          ("z", "|- .0. = ( 0g ` R )")],
    concl=f"|- ( {P9} -> ( ( ( O ` G ) ` Y ) = .0. <-> N = Y ) )",
    steps=[
        ("c", "simp1", "", f"|- ( {P9} -> R e. CRing )"),
        ("n", "simp2", "", f"|- ( {P9} -> N e. K )"),
        ("y", "simp3", "", f"|- ( {P9} -> Y e. K )"),
        ("rri", "crngring", "", "|- ( R e. CRing -> R e. Ring )"),
        ("rr", "syl", "c rri"),
        eqid("be", UB),
        eqid("se", "( -g ` R )"),
        ("xbi", "vr1cl", "x p be", f"|- ( R e. Ring -> X e. {UB} )"),
        ("xb", "syl", "rr xbi"),
        ("cbi", "ply1sclcl", "p a k be",
         f"|- ( ( R e. Ring /\\ N e. K ) -> ( A ` N ) e. {UB} )"),
        ("cb", "syl2anc", "rr n cbi"),
        ("xc", "jca", "xb cb",
         f"|- ( {P9} -> ( X e. {UB} /\\ ( A ` N ) e. {UB} ) )"),
        ("g1", "fveq2i", "g", f"|- ( O ` G ) = ( O ` {XS} )"),
        ("g2", "fveq1i", "g1", f"|- ( ( O ` G ) ` Y ) = ( ( O ` {XS} ) ` Y )"),
        ("svi", "evl1subfv", "o p k be m se",
         f"|- ( ( R e. CRing /\\ ( X e. {UB} /\\ ( A ` N ) e. {UB} ) /\\ "
         f"Y e. K ) -> ( ( O ` {XS} ) ` Y ) = ( ( ( O ` X ) ` Y ) "
         "( -g ` R ) ( ( O ` ( A ` N ) ) ` Y ) ) )"),
        ("sv", "syl3anc", "c xc y svi"),
        ("vxi", "evl1varfv", "o x k",
         "|- ( ( R e. CRing /\\ Y e. K ) -> ( ( O ` X ) ` Y ) = Y )"),
        ("vx", "syl2anc", "c y vxi"),
        ("vai", "evl1scafv", "o p k a",
         "|- ( ( R e. CRing /\\ N e. K /\\ Y e. K ) -> "
         "( ( O ` ( A ` N ) ) ` Y ) = N )"),
        ("va", "syl3anc", "c n y vai"),
        ("o12", "oveq12d", "vx va",
         f"|- ( {P9} -> ( ( ( O ` X ) ` Y ) ( -g ` R ) "
         "( ( O ` ( A ` N ) ) ` Y ) ) = ( Y ( -g ` R ) N ) )"),
        ("t1", "eqtrid", "g2 sv"),
        ("t2", "eqtrd", "t1 o12"),
        ("e", "eqeq1d", "t2",
         f"|- ( {P9} -> ( ( ( O ` G ) ` Y ) = .0. <-> "
         "( Y ( -g ` R ) N ) = .0. ) )"),
        ("rgi", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("rg", "syl", "rr rgi"),
        ("gsi", "grpsubeq0", "k z se",
         "|- ( ( R e. Grp /\\ Y e. K /\\ N e. K ) -> "
         "( ( Y ( -g ` R ) N ) = .0. <-> Y = N ) )"),
        ("gs", "syl3anc", "rg y n gsi"),
        ("b1", "bitrd", "e gs"),
        ("ec", "eqcom", "", "|- ( Y = N <-> N = Y )"),
        ("qed", "bitrdi", "b1 ec"),
    ],
)

PS0 = "( ph /\\ ( D ` F ) = 0 )"
CF0 = "( ( coe1 ` F ) ` 0 )"
deg1rtgt0 = dict(
    label="deg1rtgt0", lean="Polynomial.degree__pos__of__root",
    module=LEMMAS,
    text="A nonzero polynomial with a root has positive degree.  Compare "
    "~ dgrnznn .",
    hyps=[("o", "|- O = ( eval1 ` R )"), HP, HK, HB, HD,
          ("z", "|- .0. = ( 0g ` P )"), ("w", "|- W = ( 0g ` R )"),
          ("r", "|- ( ph -> R e. CRing )"), ("f", "|- ( ph -> F e. B )"),
          ("fz", "|- ( ph -> F =/= .0. )"), ("y", "|- ( ph -> Y e. K )"),
          ("e", "|- ( ph -> ( ( O ` F ) ` Y ) = W )")],
    concl="|- ( ph -> 0 < ( D ` F ) )",
    steps=[
        ("rri", "crngring", "", "|- ( R e. CRing -> R e. Ring )"),
        ("rr", "syl", "r rri"),
        eqid("ae", AS),
        eqid("ce", "( coe1 ` F )"),
        ("cei", "deg1eq0", "d p b ae",
         "|- ( ( R e. Ring /\\ F e. B /\\ ( D ` F ) = 0 ) -> "
         f"F = ( {AS} ` {CF0} ) )"),
        ("h", "simpr", "", f"|- ( {PS0} -> ( D ` F ) = 0 )"),
        ("rr2", "adantr", "rr", f"|- ( {PS0} -> R e. Ring )"),
        ("f2", "adantr", "f", f"|- ( {PS0} -> F e. B )"),
        ("ce2", "syl3anc", "rr2 f2 h cei"),
        ("ev1", "fveq2d", "ce2",
         f"|- ( {PS0} -> ( O ` F ) = ( O ` ( {AS} ` {CF0} ) ) )"),
        ("ev2", "fveq1d", "ev1",
         f"|- ( {PS0} -> ( ( O ` F ) ` Y ) = "
         f"( ( O ` ( {AS} ` {CF0} ) ) ` Y ) )"),
        ("z0", "0nn0", ""),
        ("cki", "coe1fvalcl", "ce b p k",
         f"|- ( ( F e. B /\\ 0 e. NN0 ) -> {CF0} e. K )"),
        ("ck0", "mpan2", "z0 cki"),
        ("ck", "syl", "f ck0"),
        ("svi", "evl1scafv", "o p k ae",
         f"|- ( ( R e. CRing /\\ {CF0} e. K /\\ Y e. K ) -> "
         f"( ( O ` ( {AS} ` {CF0} ) ) ` Y ) = {CF0} )"),
        ("sv", "syl3anc", "r ck y svi"),
        ("sv2", "adantr", "sv",
         f"|- ( {PS0} -> ( ( O ` ( {AS} ` {CF0} ) ) ` Y ) = {CF0} )"),
        ("t", "eqtrd", "ev2 sv2"),
        ("e2", "adantr", "e", f"|- ( {PS0} -> ( ( O ` F ) ` Y ) = W )"),
        ("cw", "eqtr3d", "e2 t"),
        ("aw", "fveq2d", "cw",
         f"|- ( {PS0} -> ( {AS} ` W ) = ( {AS} ` {CF0} ) )"),
        ("fz1", "eqtr4d", "ce2 aw"),
        ("s0i", "ply1scl0", "p ae w z",
         f"|- ( R e. Ring -> ( {AS} ` W ) = .0. )"),
        ("s0", "syl", "rr s0i"),
        ("s02", "adantr", "s0", f"|- ( {PS0} -> ( {AS} ` W ) = .0. )"),
        ("fz2", "eqtrd", "fz1 s02"),
        ("ex", "ex", "fz2", "|- ( ph -> ( ( D ` F ) = 0 -> F = .0. ) )"),
        ("nc", "necon3d", "ex"),
        ("dn", "mpd", "fz nc"),
        ("dni", "deg1nn0cl", "d p z b",
         "|- ( ( R e. Ring /\\ F e. B /\\ F =/= .0. ) -> "
         "( D ` F ) e. NN0 )"),
        ("dn0", "syl3anc", "rr f fz dni"),
        ("nni", "elnnne0", "",
         "|- ( ( D ` F ) e. NN <-> ( ( D ` F ) e. NN0 /\\ "
         "( D ` F ) =/= 0 ) )"),
        ("nn", "sylanbrc", "dn0 dn nni"),
        ("qed", "nngt0d", "nn"),
    ],
)

RT = "( `' ( O ` F ) \" { W } )"
PSZ = "( ph /\\ F =/= .0. )"
fta1geq0 = dict(
    label="fta1geq0",
    lean="Polynomial.eq__zero__of__natDegree__lt__card__of__eval__eq__zero'",
    module=ROOTS,
    text="A polynomial over an integral domain with more roots than its "
    "degree is zero.  Contrapositive of ~ fta1g .",
    hyps=[HP, HB, HD, ("o", "|- O = ( eval1 ` R )"),
          ("w", "|- W = ( 0g ` R )"), ("z", "|- .0. = ( 0g ` P )"),
          ("1", "|- ( ph -> R e. IDomn )"), ("2", "|- ( ph -> F e. B )"),
          ("3", f"|- ( ph -> S C_ {RT} )"),
          ("4", "|- ( ph -> ( D ` F ) < ( # ` S ) )")],
    concl="|- ( ph -> F = .0. )",
    steps=[
        ("rx", "fvex", "", "|- ( O ` F ) e. _V"),
        ("cv", "cnvex", "rx", "|- `' ( O ` F ) e. _V"),
        ("im", "imaex", "cv", f"|- {RT} e. _V"),
        ("hsi", "hashss", "",
         f"|- ( ( {RT} e. _V /\\ S C_ {RT} ) -> "
         f"( # ` S ) <_ ( # ` {RT} ) )"),
        ("hs0", "mpan", "im hsi"),
        ("hs", "syl", "3 hs0"),
        ("sei", "ssexg", "",
         f"|- ( ( S C_ {RT} /\\ {RT} e. _V ) -> S e. _V )"),
        ("se0", "mpan2", "im sei"),
        ("se", "syl", "3 se0"),
        ("hxi", "hashxrcl", "", "|- ( S e. _V -> ( # ` S ) e. RR* )"),
        ("hx", "syl", "se hxi"),
        ("rti", "hashxrcl", "", f"|- ( {RT} e. _V -> ( # ` {RT} ) e. RR* )"),
        ("rt0", "ax-mp", "im rti"),
        ("rt", "a1i", "rt0", f"|- ( {PSZ} -> ( # ` {RT} ) e. RR* )"),
        ("dxi", "deg1xrcl", "d p b", "|- ( F e. B -> ( D ` F ) e. RR* )"),
        ("dx0", "syl", "2 dxi"),
        ("dx", "adantr", "dx0", f"|- ( {PSZ} -> ( D ` F ) e. RR* )"),
        ("hx2", "adantr", "hx", f"|- ( {PSZ} -> ( # ` S ) e. RR* )"),
        ("hs2", "adantr", "hs",
         f"|- ( {PSZ} -> ( # ` S ) <_ ( # ` {RT} ) )"),
        ("r2", "adantr", "1", f"|- ( {PSZ} -> R e. IDomn )"),
        ("f2", "adantr", "2", f"|- ( {PSZ} -> F e. B )"),
        ("fn", "simpr", "", f"|- ( {PSZ} -> F =/= .0. )"),
        ("fg", "fta1g", "p b d o w z r2 f2 fn",
         f"|- ( {PSZ} -> ( # ` {RT} ) <_ ( D ` F ) )"),
        ("l1", "xrletrd", "hx2 rt dx hs2 fg"),
        ("l4", "adantr", "4", f"|- ( {PSZ} -> ( D ` F ) < ( # ` S ) )"),
        ("l2", "xrlelttrd", "hx2 dx hx2 l1 l4"),
        ("nli", "xrltnr", "",
         "|- ( ( # ` S ) e. RR* -> -. ( # ` S ) < ( # ` S ) )"),
        ("nl", "syl", "hx2 nli"),
        ("pm", "pm2.65da", "l2 nl"),
        ("ne", "nne", "", "|- ( -. F =/= .0. <-> F = .0. )"),
        ("qed", "sylib", "pm ne"),
    ],
)

ALL = [deg1addr, deg1subr, deg1mul3r, deg1eq0, deg1xaddc, mon1pxaddc,
       deg1mulmon, mon1peq1, mon1punit, deg1unit, evl1mulrt, evl1xsubrt,
       deg1rtgt0, fta1geq0]
