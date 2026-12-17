"""Lebesgue measure, second pass: compact sets, translation invariance,
differences of measurable sets, preimages of closed sets, from Mathlib."""
AUTHOR = "opus"
BOR = "Mathlib.MeasureTheory.Constructions.BorelSpace.Basic"
GRP = "Mathlib.MeasureTheory.Group.Measure"
MEAS = "Mathlib.MeasureTheory.Measure.Basic"

R = "( topGen ` ran (,) )"
CL = f"( Clsd ` {R} )"
TC = "( TopOpen ` CCfld )"
K = f"( {TC} |`t RR )"

cmpmbl = dict(
    label="cmpmbl", lean="IsCompact.measurableSet", module=BOR,
    text="A compact subset of the real numbers is Lebesgue measurable.  It "
    "is closed by ~ hauscmp , so ~ cldmbl applies.",
    hyps=[],
    concl=f"|- ( ( A C_ RR /\\ ( {R} |`t A ) e. Comp ) -> A e. dom vol )",
    steps=[
        ("u", "uniretop", ""),
        ("hc", "hauscmp", "u",
         f"|- ( ( {R} e. Haus /\\ A C_ RR /\\ ( {R} |`t A ) e. Comp ) -> "
         f"A e. {CL} )"),
        ("rh", "rehaus", ""),
        ("h", "mp3an1", "rh hc"),
        ("cm", "cldmbl", "", f"|- ( A e. {CL} -> A e. dom vol )"),
        ("qed", "syl", "h cm"),
    ],
)

PH = "( A e. dom vol /\\ C e. RR )"
SA = "{ x e. RR | ( x + C ) e. A }"
SN = "{ x e. RR | ( x - -u C ) e. A }"
PX = f"( {PH} /\\ x e. RR )"
volshft = dict(
    label="volshft", lean="MeasureTheory.measure__preimage__add__right",
    module=GRP,
    text="Lebesgue measure is invariant under translation: the preimage of "
    "a measurable set under ` x |-> ( x + C ) ` has the same measure.  The "
    "outer measure version is ~ ovolshft .",
    hyps=[],
    concl=f"|- ( {PH} -> ( vol ` {SA} ) = ( vol ` A ) )",
    dvlines=["$d x A $.", "$d x C $."],
    steps=[
        ("a", "simpl", "", f"|- ( {PH} -> A e. dom vol )"),
        ("c", "simpr", "", f"|- ( {PH} -> C e. RR )"),
        ("as0", "mblss", "", "|- ( A e. dom vol -> A C_ RR )"),
        ("as", "syl", "a as0"),
        ("nc", "renegcld", "c"),
        ("xr", "simpr", "", f"|- ( {PX} -> x e. RR )"),
        ("xc", "recnd", "xr"),
        ("cr", "adantr", "c", f"|- ( {PX} -> C e. RR )"),
        ("cc", "recnd", "cr"),
        ("sn", "subnegd", "xc cc"),
        ("el", "eleq1d", "sn",
         f"|- ( {PX} -> ( ( x - -u C ) e. A <-> ( x + C ) e. A ) )"),
        ("rb", "rabbidva", "el", f"|- ( {PH} -> {SN} = {SA} )"),
        ("rbc", "eqcomd", "rb"),
        ("ov", "ovolshft", "as nc rbc"),
        ("sm0", "shftmbl", "",
         f"|- ( ( A e. dom vol /\\ -u C e. RR ) -> {SN} e. dom vol )"),
        ("sm", "syl2anc", "a nc sm0"),
        ("bm", "eqeltrrd", "rb sm"),
        ("mva0", "mblvol", "",
         "|- ( A e. dom vol -> ( vol ` A ) = ( vol* ` A ) )"),
        ("mva", "syl", "a mva0"),
        ("mvb0", "mblvol", "",
         f"|- ( {SA} e. dom vol -> ( vol ` {SA} ) = ( vol* ` {SA} ) )"),
        ("mvb", "syl", "bm mvb0"),
        ("qed", "3eqtr4rd", "ov mva mvb"),
    ],
)

SL = "{ x e. RR | ( C + x ) e. A }"
volshft2 = dict(
    label="volshft2", lean="MeasureTheory.measure__preimage__add",
    module=GRP,
    text="Lebesgue measure is invariant under translation: the preimage of "
    "a measurable set under ` x |-> ( C + x ) ` has the same measure.  "
    "Compare ~ volshft .",
    hyps=[],
    concl=f"|- ( {PH} -> ( vol ` {SL} ) = ( vol ` A ) )",
    dvlines=["$d x A $.", "$d x C $."],
    steps=[
        ("xr", "simpr", "", f"|- ( {PX} -> x e. RR )"),
        ("xc", "recnd", "xr"),
        ("c", "simplr", "", f"|- ( {PX} -> C e. RR )"),
        ("cc", "recnd", "c"),
        ("ad", "addcomd", "cc xc"),
        ("el", "eleq1d", "ad",
         f"|- ( {PX} -> ( ( C + x ) e. A <-> ( x + C ) e. A ) )"),
        ("rb", "rabbidva", "el", f"|- ( {PH} -> {SL} = {SA} )"),
        ("fv", "fveq2d", "rb",
         f"|- ( {PH} -> ( vol ` {SL} ) = ( vol ` {SA} ) )"),
        ("v", "volshft", "",
         f"|- ( {PH} -> ( vol ` {SA} ) = ( vol ` A ) )"),
        ("qed", "eqtrd", "fv v"),
    ],
)

D = "( A \\ B )"
V = "( vol ` A )"
VB = "( vol ` B )"
VD = f"( vol ` {D} )"
voldif = dict(
    label="voldif", lean="MeasureTheory.measure__sdiff", module=MEAS,
    text="The Lebesgue measure of the difference of a measurable set of "
    "finite measure and a measurable subset.  Mathlib only needs the "
    "subset to have finite measure, since it uses truncated subtraction.",
    hyps=[("a", "|- ( ph -> A e. dom vol )"),
          ("b", "|- ( ph -> B e. dom vol )"),
          ("s", "|- ( ph -> B C_ A )"),
          ("f", f"|- ( ph -> {V} e. RR )")],
    concl=f"|- ( ph -> {VD} = ( {V} - {VB} ) )",
    steps=[
        ("d0", "difmbl", "",
         f"|- ( ( A e. dom vol /\\ B e. dom vol ) -> {D} e. dom vol )"),
        ("d", "syl2anc", "a b d0"),
        ("mva0", "mblvol", "",
         f"|- ( A e. dom vol -> {V} = ( vol* ` A ) )"),
        ("mva", "syl", "a mva0"),
        ("oa", "eqeltrrd", "mva f"),
        ("as0", "mblss", "", "|- ( A e. dom vol -> A C_ RR )"),
        ("as", "syl", "a as0"),
        ("ob0", "ovolsscl", "",
         "|- ( ( B C_ A /\\ A C_ RR /\\ ( vol* ` A ) e. RR ) -> "
         "( vol* ` B ) e. RR )"),
        ("ob", "syl3anc", "s as oa ob0"),
        ("mvb0", "mblvol", "",
         f"|- ( B e. dom vol -> {VB} = ( vol* ` B ) )"),
        ("mvb", "syl", "b mvb0"),
        ("fb", "eqeltrd", "mvb ob"),
        ("ds0", "difss", "", f"|- {D} C_ A"),
        ("ds", "a1i", "ds0", f"|- ( ph -> {D} C_ A )"),
        ("od0", "ovolsscl", "",
         f"|- ( ( {D} C_ A /\\ A C_ RR /\\ ( vol* ` A ) e. RR ) -> "
         f"( vol* ` {D} ) e. RR )"),
        ("od", "syl3anc", "ds as oa od0"),
        ("mvd0", "mblvol", "",
         f"|- ( {D} e. dom vol -> {VD} = ( vol* ` {D} ) )"),
        ("mvd", "syl", "d mvd0"),
        ("fd", "eqeltrd", "mvd od"),
        ("dj0", "disjdif", "", f"|- ( B i^i {D} ) = (/)"),
        ("dj", "a1i", "dj0", f"|- ( ph -> ( B i^i {D} ) = (/) )"),
        ("vu0", "volun", "",
         f"|- ( ( ( B e. dom vol /\\ {D} e. dom vol /\\ "
         f"( B i^i {D} ) = (/) ) /\\ ( {VB} e. RR /\\ {VD} e. RR ) ) -> "
         f"( vol ` ( B u. {D} ) ) = ( {VB} + {VD} ) )"),
        ("vu", "syl32anc", "b d dj fb fd vu0"),
        ("ud0", "undif", "", f"|- ( B C_ A <-> ( B u. {D} ) = A )"),
        ("ud", "sylib", "s ud0"),
        ("fv", "fveq2d", "ud",
         f"|- ( ph -> ( vol ` ( B u. {D} ) ) = {V} )"),
        ("e", "eqtr3d", "fv vu"),
        ("ac", "recnd", "f"),
        ("bc", "recnd", "fb"),
        ("dc", "recnd", "fd"),
        ("sb", "subaddd", "ac bc dc"),
        ("ec", "eqcomd", "e"),
        ("sd", "mpbird", "ec sb"),
        ("qed", "eqcomd", "sd"),
    ],
)

H = "( F e. MblFn /\\ F : A --> RR /\\ B e. " + CL + " )"
X = "( `' F \" ( RR \\ B ) )"
mbfimacld = dict(
    label="mbfimacld", lean=None,
    text="The preimage of a closed set under a measurable real function is "
    "measurable.  This combines \"IsClosed.measurableSet\" and "
    "\"measurableSet__preimage\" in Lean's Mathlib "
    "(Mathlib.MeasureTheory.Constructions.BorelSpace.Basic, "
    "Mathlib.MeasureTheory.MeasurableSpace.Basic).  Compare ~ mbfimasn .",
    hyps=[],
    concl=f"|- ( {H} -> ( `' F \" B ) e. dom vol )",
    steps=[
        ("m", "simp1", "", f"|- ( {H} -> F e. MblFn )"),
        ("f", "simp2", "", f"|- ( {H} -> F : A --> RR )"),
        ("b", "simp3", "", f"|- ( {H} -> B e. {CL} )"),
        ("rc0", "ax-resscn", ""),
        ("rc", "a1i", "rc0", f"|- ( {H} -> RR C_ CC )"),
        ("u", "uniretop", ""),
        ("o0", "cldopn", "u", f"|- ( B e. {CL} -> ( RR \\ B ) e. {R} )"),
        ("o", "syl", "b o0"),
        ("t4", "tgioo4", ""),
        ("o2", "eleqtrdi", "o t4"),
        ("j", "eqid", "", f"|- {TC} = {TC}"),
        ("k", "eqid", "", f"|- {K} = {K}"),
        ("p0", "mbfimaopn2", "j k",
         f"|- ( ( ( F e. MblFn /\\ F : A --> RR /\\ RR C_ CC ) /\\ "
         f"( RR \\ B ) e. {K} ) -> {X} e. dom vol )"),
        ("p", "syl31anc", "m f rc o2 p0"),
        ("dm0", "mbfdm", "", "|- ( F e. MblFn -> dom F e. dom vol )"),
        ("dm1", "syl", "m dm0"),
        ("fd0", "fdm", "", "|- ( F : A --> RR -> dom F = A )"),
        ("fd", "syl", "f fd0"),
        ("dm", "eqeltrrd", "fd dm1"),
        ("df0", "difmbl", "",
         f"|- ( ( A e. dom vol /\\ {X} e. dom vol ) -> "
         f"( A \\ {X} ) e. dom vol )"),
        ("df", "syl2anc", "dm p df0"),
        ("fn0", "ffun", "", "|- ( F : A --> RR -> Fun F )"),
        ("fn", "syl", "f fn0"),
        ("dp0", "difpreima", "",
         f"|- ( Fun F -> ( `' F \" ( RR \\ ( RR \\ B ) ) ) = "
         f"( ( `' F \" RR ) \\ {X} ) )"),
        ("dp", "syl", "fn dp0"),
        ("ss0", "cldss", "u", f"|- ( B e. {CL} -> B C_ RR )"),
        ("ss", "syl", "b ss0"),
        ("cc0", "dfss4", "", "|- ( B C_ RR <-> ( RR \\ ( RR \\ B ) ) = B )"),
        ("cc", "sylib", "ss cc0"),
        ("im", "imaeq2d", "cc",
         f"|- ( {H} -> ( `' F \" ( RR \\ ( RR \\ B ) ) ) = ( `' F \" B ) )"),
        ("e1", "eqtr3d", "im dp"),
        ("fa0", "fimacnv", "", "|- ( F : A --> RR -> ( `' F \" RR ) = A )"),
        ("fa", "syl", "f fa0"),
        ("de", "difeq1d", "fa",
         f"|- ( {H} -> ( ( `' F \" RR ) \\ {X} ) = ( A \\ {X} ) )"),
        ("e2", "eqtrd", "e1 de"),
        ("qed", "eqeltrd", "e2 df"),
    ],
)

ALL = [cmpmbl, volshft, volshft2, voldif, mbfimacld]
