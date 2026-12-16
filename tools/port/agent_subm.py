"""Submonoids: preimages, ranges, kernels, closures and inclusions."""
AUTHOR = "opus"
SBASIC = "Mathlib.Algebra.Group.Submonoid.Basic"
SDEFS = "Mathlib.Algebra.Group.Submonoid.Defs"
SOPS = "Mathlib.Algebra.Group.Submonoid.Operations"
FH = "F e. ( S MndHom T )"
GH = "G e. ( S MndHom T )"
BS = "( Base ` S )"
BT = "( Base ` T )"
HB = ("b", "|- B = ( Base ` S )")
HC = ("c", "|- C = ( Base ` T )")
HK = ("k", "|- K = ( mrCls ` ( SubMnd ` S ) )")
HL = ("l", "|- L = ( mrCls ` ( SubMnd ` T ) )")


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def mre(name, pre, ctx, mnd, base, hyp):
    """Returns steps proving that the submonoids of a monoid are Moore."""
    return [
        (f"{name}a", "submacs", hyp,
         f"|- ( {mnd} e. Mnd -> ( SubMnd ` {mnd} ) e. ( ACS ` {base} ) )"),
        (f"{name}b", "syl", f"{pre} {name}a"),
        (name, "acsmred", f"{name}b"),
    ]


def dvs(bound, others):
    """Returns ` $d ` lines keeping the bound variables apart."""
    out = [f"$d {' '.join(bound)} $."] if len(bound) > 1 else []
    for v in others:
        out.append(f"$d {' '.join(bound)} {v} $.")
    return out


P = "( `' F \" V )"
PH = f"( {FH} /\\ V e. ( SubMnd ` T ) )"
CX = f"( {PH} /\\ ( x e. {P} /\\ y e. {P} ) )"
ZS = "( 0g ` S )"
ZT = "( 0g ` T )"
XY = "( x ( +g ` S ) y )"


def fx(a):
    """Returns the image of an expression under F."""
    return f"( F ` {a} )"


def ep(name, a):
    """Returns a step stating membership in the preimage of ` V ` ."""
    return (name, "elpreima", "",
            f"|- ( F Fn {BS} -> ( {a} e. {P} <-> ( {a} e. {BS} /\\ "
            f"{fx(a)} e. V ) ) )")


mhmpreima = dict(
    label="mhmpreima", lean=None, module=SOPS,
    text="The preimage of a submonoid under a monoid homomorphism is a "
    "submonoid, which is the submonoid Submonoid.comap of Lean's Mathlib.  "
    "Compare ~ ghmpreima and ~ mhmima .",
    hyps=[],
    concl=f"|- ( {PH} -> {P} e. ( SubMnd ` S ) )",
    steps=[
        eqid("b", BS), eqid("c", BT), eqid("zs", ZS), eqid("zt", ZT),
        eqid("p", "( +g ` S )"), eqid("q", "( +g ` T )"),
        ("f", "simpl", "", f"|- ( {PH} -> {FH} )"),
        ("v", "simpr", "", f"|- ( {PH} -> V e. ( SubMnd ` T ) )"),
        ("ff0", "mhmf", "b c", f"|- ( {FH} -> F : {BS} --> {BT} )"),
        ("ff", "syl", "f ff0"),
        ("fn", "ffnd", "ff"),
        ("m10", "mhmrcl1", "", f"|- ( {FH} -> S e. Mnd )"),
        ("m1", "syl", "f m10"),
        ("ss0", "cnvimass", "", f"|- {P} C_ dom F"),
        ("dm", "fdmd", "ff"),
        ("ss", "sseqtrid", "ss0 dm"),
        ("z0", "mndidcl", "b zs", f"|- ( S e. Mnd -> {ZS} e. {BS} )"),
        ("zb", "syl", "m1 z0"),
        ("f0a", "mhm0", "zs zt", f"|- ( {FH} -> {fx(ZS)} = {ZT} )"),
        ("f0", "syl", "f f0a"),
        ("vz0", "subm0cl", "zt",
         f"|- ( V e. ( SubMnd ` T ) -> {ZT} e. V )"),
        ("vz", "syl", "v vz0"),
        ("fzv", "eqeltrd", "f0 vz"),
        ep("ez0", ZS),
        ("ez", "syl", "fn ez0"),
        ("zp", "mpbir2and", "zb fzv ez"),
        ("cfn", "adantr", "fn", f"|- ( {CX} -> F Fn {BS} )"),
        ("cf", "adantr", "f", f"|- ( {CX} -> {FH} )"),
        ("cm", "adantr", "m1", f"|- ( {CX} -> S e. Mnd )"),
        ("cv", "adantr", "v", f"|- ( {CX} -> V e. ( SubMnd ` T ) )"),
        ("cx", "simprl", "", f"|- ( {CX} -> x e. {P} )"),
        ("cy", "simprr", "", f"|- ( {CX} -> y e. {P} )"),
        ep("ex0", "x"),
        ("ex", "syl", "cfn ex0"),
        ("xc", "mpbid", "cx ex"),
        ("xb", "simpld", "xc"),
        ("xv", "simprd", "xc"),
        ep("ey0", "y"),
        ("ey", "syl", "cfn ey0"),
        ("yc", "mpbid", "cy ey"),
        ("yb", "simpld", "yc"),
        ("yv", "simprd", "yc"),
        ("sb0", "mndcl", "b p",
         f"|- ( ( S e. Mnd /\\ x e. {BS} /\\ y e. {BS} ) -> {XY} e. {BS} )"),
        ("sb", "syl3anc", "cm xb yb sb0"),
        ("ln0", "mhmlin", "b p q",
         f"|- ( ( {FH} /\\ x e. {BS} /\\ y e. {BS} ) -> {fx(XY)} = "
         "( ( F ` x ) ( +g ` T ) ( F ` y ) ) )"),
        ("ln", "syl3anc", "cf xb yb ln0"),
        ("sv0", "submcl", "q",
         "|- ( ( V e. ( SubMnd ` T ) /\\ ( F ` x ) e. V /\\ "
         "( F ` y ) e. V ) -> ( ( F ` x ) ( +g ` T ) ( F ` y ) ) e. V )"),
        ("sv", "syl3anc", "cv xv yv sv0"),
        ("fsv", "eqeltrd", "ln sv"),
        ep("es0", XY),
        ("es", "syl", "cfn es0"),
        ("cl", "mpbir2and", "sb fsv es"),
        ("all", "ralrimivva", "cl"),
        ("is0", "issubm", "b zs p",
         f"|- ( S e. Mnd -> ( {P} e. ( SubMnd ` S ) <-> ( {P} C_ {BS} /\\ "
         f"{ZS} e. {P} /\\ A. x e. {P} A. y e. {P} {XY} e. {P} ) ) )"),
        ("is", "syl", "m1 is0"),
        ("qed", "mpbir3and", "ss zp all is"),
    ],
    dvlines=dvs(["x", "y"], ["F", "S", "T", "V"]),
)

mhmrn = dict(
    label="mhmrn", lean=None, module=SOPS,
    text="The range of a monoid homomorphism is a submonoid, which is the "
    "submonoid MonoidHom.mrange of Lean's Mathlib.  Compare ~ ghmrn .",
    hyps=[],
    concl=f"|- ( {FH} -> ran F e. ( SubMnd ` T ) )",
    steps=[
        eqid("b", BS), eqid("c", BT),
        ("m1", "mhmrcl1", "", f"|- ( {FH} -> S e. Mnd )"),
        ("sb0", "submid", "b", f"|- ( S e. Mnd -> {BS} e. ( SubMnd ` S ) )"),
        ("sb", "syl", "m1 sb0"),
        ("i", "id", "", f"|- ( {FH} -> {FH} )"),
        ("im0", "mhmima", "",
         f"|- ( ( {FH} /\\ {BS} e. ( SubMnd ` S ) ) -> "
         f"( F \" {BS} ) e. ( SubMnd ` T ) )"),
        ("im", "syl2anc", "i sb im0"),
        ("ff", "mhmf", "b c", f"|- ( {FH} -> F : {BS} --> {BT} )"),
        ("dm", "fdmd", "ff"),
        ("ie", "imaeq2d", "dm",
         f"|- ( {FH} -> ( F \" dom F ) = ( F \" {BS} ) )"),
        ("dr", "imadmrn", "", "|- ( F \" dom F ) = ran F"),
        ("rn", "eqtr3id", "dr ie"),
        ("qed", "eqeltrd", "rn im"),
    ],
)

mhmker = dict(
    label="mhmker", lean=None, module=SOPS,
    text="The kernel of a monoid homomorphism is a submonoid, which is the "
    "submonoid MonoidHom.mker of Lean's Mathlib.  Compare ~ ghmker .",
    hyps=[("y", "|- Z = ( 0g ` T )")],
    concl=f"|- ( {FH} -> ( `' F \" {{ Z }} ) e. ( SubMnd ` S ) )",
    steps=[
        ("m2", "mhmrcl2", "", f"|- ( {FH} -> T e. Mnd )"),
        ("s0", "0subm", "y", "|- ( T e. Mnd -> { Z } e. ( SubMnd ` T ) )"),
        ("s", "syl", "m2 s0"),
        ("i", "id", "", f"|- ( {FH} -> {FH} )"),
        ("p0", "mhmpreima", "",
         f"|- ( ( {FH} /\\ {{ Z }} e. ( SubMnd ` T ) ) -> "
         "( `' F \" { Z } ) e. ( SubMnd ` S ) )"),
        ("qed", "syl2anc", "i s p0"),
    ],
)

BM = "( Base ` M )"
SM = "( SubMnd ` M )"
mrcsubm0 = dict(
    label="mrcsubm0", lean="Submonoid.closure__empty", module=SBASIC,
    text="The submonoid generated by the empty set is the trivial "
    "submonoid.",
    hyps=[("z", "|- .0. = ( 0g ` M )"),
          ("k", "|- K = ( mrCls ` ( SubMnd ` M ) )")],
    concl="|- ( M e. Mnd -> ( K ` (/) ) = { .0. } )",
    steps=[
        eqid("b", BM),
        ("mra", "submacs", "b",
         f"|- ( M e. Mnd -> {SM} e. ( ACS ` {BM} ) )"),
        ("mr", "acsmred", "mra"),
        ("s0", "0subm", "z", f"|- ( M e. Mnd -> {{ .0. }} e. {SM} )"),
        ("e1", "0ss", "", "|- (/) C_ { .0. }"),
        ("e1d", "a1i", "e1", "|- ( M e. Mnd -> (/) C_ { .0. } )"),
        ("le0", "mrcsscl", "k",
         f"|- ( ( {SM} e. ( Moore ` {BM} ) /\\ (/) C_ {{ .0. }} /\\ "
         f"{{ .0. }} e. {SM} ) -> ( K ` (/) ) C_ {{ .0. }} )"),
        ("le", "syl3anc", "mr e1d s0 le0"),
        ("e2", "0ss", "", f"|- (/) C_ {BM}"),
        ("e2d", "a1i", "e2", f"|- ( M e. Mnd -> (/) C_ {BM} )"),
        ("cl0", "mrccl", "k",
         f"|- ( ( {SM} e. ( Moore ` {BM} ) /\\ (/) C_ {BM} ) -> "
         f"( K ` (/) ) e. {SM} )"),
        ("cl", "syl2anc", "mr e2d cl0"),
        ("zz0", "subm0cl", "z",
         f"|- ( ( K ` (/) ) e. {SM} -> .0. e. ( K ` (/) ) )"),
        ("zz", "syl", "cl zz0"),
        ("ge", "snssd", "zz"),
        ("qed", "eqssd", "le ge"),
    ],
)

mhmima0 = dict(
    label="mhmima0", lean="Submonoid.map__bot", module=SOPS,
    text="A monoid homomorphism maps the trivial submonoid onto the trivial "
    "submonoid.  Compare ~ ghmima0 .",
    hyps=[("z", "|- .0. = ( 0g ` S )"), ("y", "|- Z = ( 0g ` T )")],
    concl=f"|- ( {FH} -> ( F \" {{ .0. }} ) = {{ Z }} )",
    steps=[
        eqid("b", BS), eqid("c", BT),
        ("f", "mhmf", "b c", f"|- ( {FH} -> F : {BS} --> {BT} )"),
        ("fn", "ffnd", "f"),
        ("m1", "mhmrcl1", "", f"|- ( {FH} -> S e. Mnd )"),
        ("zi", "mndidcl", "b z", f"|- ( S e. Mnd -> .0. e. {BS} )"),
        ("zb", "syl", "m1 zi"),
        ("si", "fnsnfv", "",
         f"|- ( ( F Fn {BS} /\\ .0. e. {BS} ) -> "
         f"{{ {fx('.0.')} }} = ( F \" {{ .0. }} ) )"),
        ("s", "syl2anc", "fn zb si"),
        ("ii", "mhm0", "z y", f"|- ( {FH} -> {fx('.0.')} = Z )"),
        ("i", "sneqd", "ii"),
        ("qed", "eqtr3d", "s i"),
    ],
)

PX = f"( {FH} /\\ X C_ B )"
FX = "( F \" X )"
LFX = f"( L ` {FX} )"
KX = "( K ` X )"
QX = f"( `' F \" {LFX} )"
mhmimamrc = dict(
    label="mhmimamrc", lean="MonoidHom.map__mclosure", module=SOPS,
    text="The image under a monoid homomorphism of the submonoid generated "
    "by a set is the submonoid generated by the image of the set.",
    hyps=[HB, HK, HL],
    concl=f"|- ( {PX} -> ( F \" {KX} ) = {LFX} )",
    steps=[
        eqid("c", BT),
        ("f", "simpl", "", f"|- ( {PX} -> {FH} )"),
        ("x", "simpr", "", f"|- ( {PX} -> X C_ B )"),
        ("m10", "mhmrcl1", "", f"|- ( {FH} -> S e. Mnd )"),
        ("m1", "syl", "f m10"),
        ("m20", "mhmrcl2", "", f"|- ( {FH} -> T e. Mnd )"),
        ("m2", "syl", "f m20"),
        *mre("ms", "m1", PX, "S", "B", "b"),
        *mre("mt", "m2", PX, "T", BT, "c"),
        ("ff0", "mhmf", "b c", f"|- ( {FH} -> F : B --> {BT} )"),
        ("ff", "syl", "f ff0"),
        ("fun", "ffund", "ff"),
        ("dm", "fdmd", "ff"),
        ("fxr", "imassrn", "", f"|- {FX} C_ ran F"),
        ("rnc", "frnd", "ff"),
        ("fxc", "sstrid", "fxr rnc"),
        ("lcl0", "mrccl", "l",
         f"|- ( ( ( SubMnd ` T ) e. ( Moore ` {BT} ) /\\ {FX} C_ {BT} ) -> "
         f"{LFX} e. ( SubMnd ` T ) )"),
        ("lcl", "syl2anc", "mt fxc lcl0"),
        ("pre0", "mhmpreima", "",
         f"|- ( ( {FH} /\\ {LFX} e. ( SubMnd ` T ) ) -> "
         f"{QX} e. ( SubMnd ` S ) )"),
        ("pre", "syl2anc", "f lcl pre0"),
        ("ls0", "mrcssid", "l",
         f"|- ( ( ( SubMnd ` T ) e. ( Moore ` {BT} ) /\\ {FX} C_ {BT} ) -> "
         f"{FX} C_ {LFX} )"),
        ("ls", "syl2anc", "mt fxc ls0"),
        ("xd", "sseqtrrd", "x dm"),
        ("g0", "funimass3", "",
         f"|- ( ( Fun F /\\ X C_ dom F ) -> ( {FX} C_ {LFX} <-> "
         f"X C_ {QX} ) )"),
        ("g", "syl2anc", "fun xd g0"),
        ("xp", "mpbid", "ls g"),
        ("ks0", "mrcsscl", "k",
         f"|- ( ( ( SubMnd ` S ) e. ( Moore ` B ) /\\ X C_ {QX} /\\ "
         f"{QX} e. ( SubMnd ` S ) ) -> {KX} C_ {QX} )"),
        ("ks", "syl3anc", "ms xp pre ks0"),
        ("kb0", "mrcssv", "k",
         f"|- ( ( SubMnd ` S ) e. ( Moore ` B ) -> {KX} C_ B )"),
        ("kb", "syl", "ms kb0"),
        ("kd", "sseqtrrd", "kb dm"),
        ("h0", "funimass3", "",
         f"|- ( ( Fun F /\\ {KX} C_ dom F ) -> ( ( F \" {KX} ) C_ {LFX} "
         f"<-> {KX} C_ {QX} ) )"),
        ("h", "syl2anc", "fun kd h0"),
        ("le1", "mpbird", "ks h"),
        ("kc0", "mrccl", "k",
         f"|- ( ( ( SubMnd ` S ) e. ( Moore ` B ) /\\ X C_ B ) -> "
         f"{KX} e. ( SubMnd ` S ) )"),
        ("kc", "syl2anc", "ms x kc0"),
        ("im0", "mhmima", "",
         f"|- ( ( {FH} /\\ {KX} e. ( SubMnd ` S ) ) -> "
         f"( F \" {KX} ) e. ( SubMnd ` T ) )"),
        ("im", "syl2anc", "f kc im0"),
        ("ki0", "mrcssid", "k",
         f"|- ( ( ( SubMnd ` S ) e. ( Moore ` B ) /\\ X C_ B ) -> "
         f"X C_ {KX} )"),
        ("ki", "syl2anc", "ms x ki0"),
        ("is0", "imass2", "",
         f"|- ( X C_ {KX} -> {FX} C_ ( F \" {KX} ) )"),
        ("is", "syl", "ki is0"),
        ("le20", "mrcsscl", "l",
         f"|- ( ( ( SubMnd ` T ) e. ( Moore ` {BT} ) /\\ "
         f"{FX} C_ ( F \" {KX} ) /\\ ( F \" {KX} ) e. ( SubMnd ` T ) ) -> "
         f"{LFX} C_ ( F \" {KX} ) )"),
        ("le2", "syl3anc", "mt is im le20"),
        ("qed", "eqssd", "le1 le2"),
    ],
)

PV = f"( {FH} /\\ V C_ C )"
LV = "( L ` V )"
mhmmrcpreima = dict(
    label="mhmmrcpreima", lean="MonoidHom.mclosure__preimage__le",
    module=SOPS,
    text="The submonoid generated by the preimage of a set under a monoid "
    "homomorphism is contained in the preimage of the submonoid generated "
    "by the set.",
    hyps=[HC, HK, HL],
    concl=f"|- ( {PV} -> ( K ` ( `' F \" V ) ) C_ ( `' F \" {LV} ) )",
    steps=[
        eqid("b", BS),
        ("f", "simpl", "", f"|- ( {PV} -> {FH} )"),
        ("v", "simpr", "", f"|- ( {PV} -> V C_ C )"),
        ("m10", "mhmrcl1", "", f"|- ( {FH} -> S e. Mnd )"),
        ("m1", "syl", "f m10"),
        ("m20", "mhmrcl2", "", f"|- ( {FH} -> T e. Mnd )"),
        ("m2", "syl", "f m20"),
        *mre("ms", "m1", PV, "S", BS, "b"),
        *mre("mt", "m2", PV, "T", "C", "c"),
        ("lc0", "mrccl", "l",
         f"|- ( ( ( SubMnd ` T ) e. ( Moore ` C ) /\\ V C_ C ) -> "
         f"{LV} e. ( SubMnd ` T ) )"),
        ("lc", "syl2anc", "mt v lc0"),
        ("pr0", "mhmpreima", "",
         f"|- ( ( {FH} /\\ {LV} e. ( SubMnd ` T ) ) -> "
         f"( `' F \" {LV} ) e. ( SubMnd ` S ) )"),
        ("pr", "syl2anc", "f lc pr0"),
        ("ls0", "mrcssid", "l",
         f"|- ( ( ( SubMnd ` T ) e. ( Moore ` C ) /\\ V C_ C ) -> "
         f"V C_ {LV} )"),
        ("ls", "syl2anc", "mt v ls0"),
        ("is0", "imass2", "",
         f"|- ( V C_ {LV} -> ( `' F \" V ) C_ ( `' F \" {LV} ) )"),
        ("is", "syl", "ls is0"),
        ("qe0", "mrcsscl", "k",
         f"|- ( ( ( SubMnd ` S ) e. ( Moore ` {BS} ) /\\ "
         f"( `' F \" V ) C_ ( `' F \" {LV} ) /\\ "
         f"( `' F \" {LV} ) e. ( SubMnd ` S ) ) -> "
         f"( K ` ( `' F \" V ) ) C_ ( `' F \" {LV} ) )"),
        ("qed", "syl3anc", "ms is pr qe0"),
    ],
)

mhmrnmrc = dict(
    label="mhmrnmrc", lean="MonoidHom.mclosure__range", module=SOPS,
    text="The submonoid generated by the range of a monoid homomorphism is "
    "the range.",
    hyps=[HL],
    concl=f"|- ( {FH} -> ( L ` ran F ) = ran F )",
    steps=[
        eqid("c", BT),
        ("m2", "mhmrcl2", "", f"|- ( {FH} -> T e. Mnd )"),
        ("mta", "submacs", "c",
         f"|- ( T e. Mnd -> ( SubMnd ` T ) e. ( ACS ` {BT} ) )"),
        ("mtb", "syl", "m2 mta"),
        ("mt", "acsmred", "mtb"),
        ("rn", "mhmrn", "", f"|- ( {FH} -> ran F e. ( SubMnd ` T ) )"),
        ("qe0", "mrcid", "l",
         f"|- ( ( ( SubMnd ` T ) e. ( Moore ` {BT} ) /\\ "
         "ran F e. ( SubMnd ` T ) ) -> ( L ` ran F ) = ran F )"),
        ("qed", "syl2anc", "mt rn qe0"),
    ],
)

H3 = f"( {FH} /\\ {GH} /\\ X C_ B )"
EX = "( F |` X ) = ( G |` X )"
PE = f"( {H3} /\\ {EX} )"
D = "dom ( F i^i G )"


def fnsteps(ctx, pre):
    """Returns steps proving that F and G are functions on B."""
    return [
        eqid("c", BT),
        ("ff0", "mhmf", "b c", f"|- ( {FH} -> F : B --> {BT} )"),
        ("ff", "syl", f"{pre}f ff0"),
        ("fn", "ffnd", "ff"),
        ("gf0", "mhmf", "b c", f"|- ( {GH} -> G : B --> {BT} )"),
        ("gf", "syl", f"{pre}g gf0"),
        ("gn", "ffnd", "gf"),
    ]


mhmeqmrc = dict(
    label="mhmeqmrc", lean="MonoidHom.eqOn__closureM", module=SBASIC,
    text="Two monoid homomorphisms which agree on a set agree on the "
    "submonoid generated by it.  Compare ~ mhmeql .",
    hyps=[HB, HK],
    concl=f"|- ( {PE} -> ( F |` {KX} ) = ( G |` {KX} ) )",
    steps=[
        ("f", "simpl1", "", f"|- ( {PE} -> {FH} )"),
        ("g", "simpl2", "", f"|- ( {PE} -> {GH} )"),
        ("x", "simpl3", "", f"|- ( {PE} -> X C_ B )"),
        ("e", "simpr", "", f"|- ( {PE} -> {EX} )"),
        *fnsteps(PE, ""),
        ("rq0", "fnreseql", "",
         f"|- ( ( F Fn B /\\ G Fn B /\\ X C_ B ) -> ( {EX} <-> "
         f"X C_ {D} ) )"),
        ("rq", "syl3anc", "fn gn x rq0"),
        ("xe", "mpbid", "e rq"),
        ("eq0", "mhmeql", "",
         f"|- ( ( {FH} /\\ {GH} ) -> {D} e. ( SubMnd ` S ) )"),
        ("eq", "syl2anc", "f g eq0"),
        ("m10", "mhmrcl1", "", f"|- ( {FH} -> S e. Mnd )"),
        ("m1", "syl", "f m10"),
        *mre("ms", "m1", PE, "S", "B", "b"),
        ("ks0", "mrcsscl", "k",
         f"|- ( ( ( SubMnd ` S ) e. ( Moore ` B ) /\\ X C_ {D} /\\ "
         f"{D} e. ( SubMnd ` S ) ) -> {KX} C_ {D} )"),
        ("ks", "syl3anc", "ms xe eq ks0"),
        ("kb0", "mrcssv", "k",
         f"|- ( ( SubMnd ` S ) e. ( Moore ` B ) -> {KX} C_ B )"),
        ("kb", "syl", "ms kb0"),
        ("rk0", "fnreseql", "",
         f"|- ( ( F Fn B /\\ G Fn B /\\ {KX} C_ B ) -> "
         f"( ( F |` {KX} ) = ( G |` {KX} ) <-> {KX} C_ {D} ) )"),
        ("rk", "syl3anc", "fn gn kb rk0"),
        ("qed", "mpbird", "ks rk"),
    ],
)

PD = f"( {H3} /\\ ( {KX} = B /\\ {EX} ) )"
mhmeqmrc2 = dict(
    label="mhmeqmrc2", lean="MonoidHom.eq__of__eqOn__denseM", module=SBASIC,
    text="Two monoid homomorphisms which agree on a generating set are "
    "equal.",
    hyps=[HB, HK],
    concl=f"|- ( {PD} -> F = G )",
    steps=[
        ("f", "simpl1", "", f"|- ( {PD} -> {FH} )"),
        ("g", "simpl2", "", f"|- ( {PD} -> {GH} )"),
        *fnsteps(PD, ""),
        ("a", "simpl", "", f"|- ( {PD} -> {H3} )"),
        ("e", "simprr", "", f"|- ( {PD} -> {EX} )"),
        ("j", "jca", "a e"),
        ("r0", "mhmeqmrc", "b k",
         f"|- ( {PE} -> ( F |` {KX} ) = ( G |` {KX} ) )"),
        ("r", "syl", "j r0"),
        ("kq", "simprl", "", f"|- ( {PD} -> {KX} = B )"),
        ("rf", "reseq2d", "kq", f"|- ( {PD} -> ( F |` {KX} ) = ( F |` B ) )"),
        ("rg", "reseq2d", "kq", f"|- ( {PD} -> ( G |` {KX} ) = ( G |` B ) )"),
        ("rb", "3eqtr3d", "r rf rg"),
        ("df0", "fnresdm", "", "|- ( F Fn B -> ( F |` B ) = F )"),
        ("df", "syl", "fn df0"),
        ("dg0", "fnresdm", "", "|- ( G Fn B -> ( G |` B ) = G )"),
        ("dg", "syl", "gn dg0"),
        ("qed", "3eqtr3d", "rb df dg"),
    ],
)

SS = "S e. ( SubMnd ` M )"
IS = "( _I |` S )"
submidmhm = dict(
    label="submidmhm", lean=None, module=SDEFS,
    text="The inclusion of a submonoid into the monoid is a monoid "
    "homomorphism, which is Submonoid.subtype in Lean's Mathlib.",
    hyps=[("h", "|- H = ( M |`s S )")],
    concl=f"|- ( {SS} -> {IS} e. ( H MndHom M ) )",
    steps=[
        ("hm", "submmnd", "h", f"|- ( {SS} -> H e. Mnd )"),
        eqid("bh", "( Base ` H )"),
        ("id0", "idmhm", "bh",
         "|- ( H e. Mnd -> ( _I |` ( Base ` H ) ) e. ( H MndHom H ) )"),
        ("id", "syl", "hm id0"),
        ("bs", "submbas", "h", f"|- ( {SS} -> S = ( Base ` H ) )"),
        ("r", "reseq2d", "bs",
         f"|- ( {SS} -> {IS} = ( _I |` ( Base ` H ) ) )"),
        ("i2", "eqeltrd", "r id"),
        ("sm", "id", "", f"|- ( {SS} -> {SS} )"),
        ("r20", "resmhm2", "h",
         f"|- ( ( {IS} e. ( H MndHom H ) /\\ {SS} ) -> "
         f"{IS} e. ( H MndHom M ) )"),
        ("qed", "syl2anc", "i2 sm r20"),
    ],
)

PT = "( S e. ( SubMnd ` M ) /\\ T e. ( SubMnd ` M ) /\\ S C_ T )"
submidmhm2 = dict(
    label="submidmhm2", lean=None, module=SOPS,
    text="The inclusion of a submonoid into a larger submonoid is a monoid "
    "homomorphism, which is Submonoid.inclusion in Lean's Mathlib.",
    hyps=[("h", "|- H = ( M |`s S )"), ("j", "|- J = ( M |`s T )")],
    concl=f"|- ( {PT} -> {IS} e. ( H MndHom J ) )",
    steps=[
        ("s", "simp1", "", f"|- ( {PT} -> S e. ( SubMnd ` M ) )"),
        ("t", "simp2", "", f"|- ( {PT} -> T e. ( SubMnd ` M ) )"),
        ("st", "simp3", "", f"|- ( {PT} -> S C_ T )"),
        ("sj0", "subsubm", "j",
         "|- ( T e. ( SubMnd ` M ) -> ( S e. ( SubMnd ` J ) <-> "
         "( S e. ( SubMnd ` M ) /\\ S C_ T ) ) )"),
        ("sj1", "syl", "t sj0"),
        ("sj2", "jca", "s st"),
        ("sj", "mpbird", "sj2 sj1"),
        eqid("e", "( J |`s S )"),
        ("mh0", "submidmhm", "e",
         f"|- ( S e. ( SubMnd ` J ) -> {IS} e. ( ( J |`s S ) MndHom J ) )"),
        ("mh", "syl", "sj mh0"),
        ("ra0", "ressabs", "",
         "|- ( ( T e. ( SubMnd ` M ) /\\ S C_ T ) -> "
         "( ( M |`s T ) |`s S ) = ( M |`s S ) )"),
        ("ra", "syl2anc", "t st ra0"),
        ("o1", "oveq1i", "j", "|- ( J |`s S ) = ( ( M |`s T ) |`s S )"),
        ("r1", "eqtrid", "o1 ra"),
        ("r2", "eqtr4di", "r1 h"),
        ("r3", "oveq1d", "r2",
         f"|- ( {PT} -> ( ( J |`s S ) MndHom J ) = ( H MndHom J ) )"),
        ("qed", "eleqtrd", "mh r3"),
    ],
)

mhmrnres = dict(
    label="mhmrnres", lean=None, module=SOPS,
    text="A monoid homomorphism is a homomorphism onto its range, which is "
    "MonoidHom.mrangeRestrict in Lean's Mathlib.  Compare ~ resmhm2b .",
    hyps=[("u", "|- U = ( T |`s ran F )")],
    concl=f"|- ( {FH} -> F e. ( S MndHom U ) )",
    steps=[
        ("rn", "mhmrn", "", f"|- ( {FH} -> ran F e. ( SubMnd ` T ) )"),
        ("ss0", "ssid", "", "|- ran F C_ ran F"),
        ("ss", "a1i", "ss0", f"|- ( {FH} -> ran F C_ ran F )"),
        ("b0", "resmhm2b", "u",
         f"|- ( ( ran F e. ( SubMnd ` T ) /\\ ran F C_ ran F ) -> "
         f"( {FH} <-> F e. ( S MndHom U ) ) )"),
        ("b", "syl2anc", "rn ss b0"),
        ("i", "id", "", f"|- ( {FH} -> {FH} )"),
        ("qed", "mpbid", "i b"),
    ],
)

ALL = [mhmpreima, mhmrn, mhmker, mrcsubm0, mhmima0, mhmimamrc,
       mhmmrcpreima, mhmrnmrc, mhmeqmrc, mhmeqmrc2, submidmhm, submidmhm2,
       mhmrnres]
