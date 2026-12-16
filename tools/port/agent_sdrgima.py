"""Images of sub-division-rings under ring homomorphisms, from Mathlib's
Algebra.Field.Subfield.Basic."""
AUTHOR = "opus"
SF = "Mathlib.Algebra.Field.Subfield.Basic"
IM = "( F \" S )"
ZN, UM, UN = "( 0g ` N )", "( 1r ` M )", "( 1r ` N )"
BM, BN = "( Base ` M )", "( Base ` N )"

sdrgima = dict(
    label="sdrgima", lean=None, module=SF,
    text="The image of a sub-division-ring under a ring homomorphism into "
    "a division ring is a sub-division-ring.  This ports the construction "
    "\"Subfield.map\" in Lean's Mathlib (" + SF + ").  Compare "
    "~ imadrhmcl .",
    hyps=[("h", "|- ( ph -> F e. ( M RingHom N ) )"),
          ("s", "|- ( ph -> S e. ( SubDRing ` M ) )"),
          ("n", "|- ( ph -> N e. DivRing )")],
    concl=f"|- ( ph -> {IM} e. ( SubDRing ` N ) )",
    steps=[
        ("sr0", "sdrgsubrg", "", "|- ( S e. ( SubDRing ` M ) -> "
         "S e. ( SubRing ` M ) )"),
        ("sr", "syl", "s sr0"),
        ("im0", "rhmima", "", "|- ( ( F e. ( M RingHom N ) /\\ "
         f"S e. ( SubRing ` M ) ) -> {IM} e. ( SubRing ` N ) )"),
        ("im", "syl2anc", "h sr im0"),
        ("mr0", "rhmrcl1", "", "|- ( F e. ( M RingHom N ) -> M e. Ring )"),
        ("mr", "syl", "h mr0"),
        ("bme", "eqid", "", f"|- {BM} = {BM}"),
        ("bne", "eqid", "", f"|- {BN} = {BN}"),
        ("ume", "eqid", "", f"|- {UM} = {UM}"),
        ("une", "eqid", "", f"|- {UN} = {UN}"),
        ("zne", "eqid", "", f"|- {ZN} = {ZN}"),
        ("ff0", "rhmf", "bme bne", f"|- ( F e. ( M RingHom N ) -> "
         f"F : {BM} --> {BN} )"),
        ("ff", "syl", "h ff0"),
        ("fn0", "ffn", "", f"|- ( F : {BM} --> {BN} -> F Fn {BM} )"),
        ("fn", "syl", "ff fn0"),
        ("u0", "ringidcl", "bme ume", f"|- ( M e. Ring -> {UM} e. {BM} )"),
        ("u", "syl", "mr u0"),
        ("o0", "fnfvelrn", "", f"|- ( ( F Fn {BM} /\\ {UM} e. {BM} ) -> "
         f"( F ` {UM} ) e. ran F )"),
        ("o", "syl2anc", "fn u o0"),
        ("r10", "rhm1", "ume une", f"|- ( F e. ( M RingHom N ) -> "
         f"( F ` {UM} ) = {UN} )"),
        ("r1", "syl", "h r10"),
        ("e", "eqeltrrd", "r1 o"),
        ("nz0", "drngunz", "zne une", f"|- ( N e. DivRing -> {UN} =/= {ZN} )"),
        ("nz", "syl", "n nz0"),
        ("q0", "eleq2", "", f"|- ( ran F = {{ {ZN} }} -> ( {UN} e. ran F "
         f"<-> {UN} e. {{ {ZN} }} ) )"),
        ("q1", "biimpcd", "q0"),
        ("q2", "syl", "e q1"),
        ("q3", "elsni", "", f"|- ( {UN} e. {{ {ZN} }} -> {UN} = {ZN} )"),
        ("q4", "syl6", "q2 q3"),
        ("q5", "necon3d", "q4"),
        ("rn", "mpd", "nz q5"),
        ("re", "eqid", "", f"|- ( N |`s {IM} ) = ( N |`s {IM} )"),
        ("dr", "imadrhmcl", "re zne h s rn",
         f"|- ( ph -> ( N |`s {IM} ) e. DivRing )"),
        ("is", "issdrg", "", f"|- ( {IM} e. ( SubDRing ` N ) <-> "
         f"( N e. DivRing /\\ {IM} e. ( SubRing ` N ) /\\ "
         f"( N |`s {IM} ) e. DivRing ) )"),
        ("qed", "syl3anbrc", "n im dr is"),
    ],
)

P = "( `' F \" S )"
ZM, IMV, INV = "( 0g ` M )", "( invr ` M )", "( invr ` N )"
UMS, UNS = "( Unit ` M )", "( Unit ` N )"
FX = "( F ` x )"
IX = f"( {IMV} ` x )"
D = f"( ph /\\ x e. ( {P} \\ {{ {ZM} }} ) )"
AN = f"A. y e. ( S \\ {{ {ZN} }} ) ( {INV} ` y ) e. S"


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    lines = [f"$d {' '.join(bound)} {v} $." for v in names]
    if len(bound) > 1:
        lines.append(f"$d {' '.join(bound)} $.")
    return lines


sdrgpreima = dict(
    label="sdrgpreima", lean=None, module=SF,
    text="The preimage of a sub-division-ring under a ring homomorphism "
    "from a division ring is a sub-division-ring.  This ports the "
    "construction \"Subfield.comap\" in Lean's Mathlib (" + SF + ").  "
    "Compare ~ rhmpreimasubrg .",
    hyps=[("h", "|- ( ph -> F e. ( M RingHom N ) )"),
          ("s", "|- ( ph -> S e. ( SubDRing ` N ) )"),
          ("m", "|- ( ph -> M e. DivRing )")],
    concl=f"|- ( ph -> {P} e. ( SubDRing ` M ) )",
    dvlines=dvs(("x", "y"), ("F", "M", "N", "S", "ph")),
    steps=[
        ("sr0", "sdrgsubrg", "", "|- ( S e. ( SubDRing ` N ) -> "
         "S e. ( SubRing ` N ) )"),
        ("sr", "syl", "s sr0"),
        ("pr0", "rhmpreimasubrg", "", "|- ( ( F e. ( M RingHom N ) /\\ "
         f"S e. ( SubRing ` N ) ) -> {P} e. ( SubRing ` M ) )"),
        ("pr", "syl2anc", "h sr pr0"),
        ("ime", "eqid", "", f"|- {IMV} = {IMV}"),
        ("ine", "eqid", "", f"|- {INV} = {INV}"),
        ("zme", "eqid", "", f"|- {ZM} = {ZM}"),
        ("zne", "eqid", "", f"|- {ZN} = {ZN}"),
        ("bme", "eqid", "", f"|- {BM} = {BM}"),
        ("bne", "eqid", "", f"|- {BN} = {BN}"),
        ("ume", "eqid", "", f"|- {UMS} = {UMS}"),
        ("une", "eqid", "", f"|- {UNS} = {UNS}"),
        ("ff0", "rhmf", "bme bne", f"|- ( F e. ( M RingHom N ) -> "
         f"F : {BM} --> {BN} )"),
        ("ff", "syl", "h ff0"),
        ("fn0", "ffn", "", f"|- ( F : {BM} --> {BN} -> F Fn {BM} )"),
        ("fn", "syl", "ff fn0"),
        ("nd0", "sdrgrcl", "", "|- ( S e. ( SubDRing ` N ) -> "
         "N e. DivRing )"),
        ("nd", "syl", "s nd0"),
        ("sn0", "issdrg2", "ine zne", "|- ( S e. ( SubDRing ` N ) <-> "
         f"( N e. DivRing /\\ S e. ( SubRing ` N ) /\\ {AN} ) )"),
        ("sn1", "simp3bi", "sn0", f"|- ( S e. ( SubDRing ` N ) -> {AN} )"),
        ("sn2", "syl", "s sn1"),
        ("sn", "adantr", "sn2", f"|- ( {D} -> {AN} )"),
        ("xd", "simpr", "", f"|- ( {D} -> x e. ( {P} \\ {{ {ZM} }} ) )"),
        ("ed0", "eldifsn", "", f"|- ( x e. ( {P} \\ {{ {ZM} }} ) <-> "
         f"( x e. {P} /\\ x =/= {ZM} ) )"),
        ("ed", "sylib", "xd ed0"),
        ("xp", "simpld", "ed"),
        ("xn", "simprd", "ed"),
        ("fnd", "adantr", "fn", f"|- ( {D} -> F Fn {BM} )"),
        ("pe0", "elpreima", "", f"|- ( F Fn {BM} -> ( x e. {P} <-> "
         f"( x e. {BM} /\\ {FX} e. S ) ) )"),
        ("pe1", "syl", "fnd pe0"),
        ("pe", "mpbid", "xp pe1"),
        ("xb", "simpld", "pe"),
        ("fs", "simprd", "pe"),
        ("md", "adantr", "m", f"|- ( {D} -> M e. DivRing )"),
        ("u0", "drngunit", "bme ume zme", f"|- ( M e. DivRing -> "
         f"( x e. {UMS} <-> ( x e. {BM} /\\ x =/= {ZM} ) ) )"),
        ("u1", "syl", "md u0"),
        ("u2", "jca", "xb xn", f"|- ( {D} -> ( x e. {BM} /\\ "
         f"x =/= {ZM} ) )"),
        ("xu", "mpbird", "u2 u1"),
        ("hd", "adantr", "h", f"|- ( {D} -> F e. ( M RingHom N ) )"),
        ("fu0", "elrhmunit", "", f"|- ( ( F e. ( M RingHom N ) /\\ "
         f"x e. {UMS} ) -> {FX} e. {UNS} )"),
        ("fu", "syl2anc", "hd xu fu0"),
        ("ndd", "adantr", "nd", f"|- ( {D} -> N e. DivRing )"),
        ("v0", "drngunit", "bne une zne", f"|- ( N e. DivRing -> "
         f"( {FX} e. {UNS} <-> ( {FX} e. {BN} /\\ {FX} =/= {ZN} ) ) )"),
        ("v1", "syl", "ndd v0"),
        ("v2", "mpbid", "fu v1"),
        ("fxn", "simprd", "v2"),
        ("fd0", "eldifsn", "", f"|- ( {FX} e. ( S \\ {{ {ZN} }} ) <-> "
         f"( {FX} e. S /\\ {FX} =/= {ZN} ) )"),
        ("fd", "sylanbrc", "fs fxn fd0"),
        ("y0", "fveq2", "", f"|- ( y = {FX} -> ( {INV} ` y ) = "
         f"( {INV} ` {FX} ) )"),
        ("y1", "eleq1d", "y0", f"|- ( y = {FX} -> ( ( {INV} ` y ) e. S "
         f"<-> ( {INV} ` {FX} ) e. S ) )"),
        ("ivs", "rspcdva", "y1 sn fd", f"|- ( {D} -> ( {INV} ` {FX} ) "
         "e. S )"),
        ("ri0", "rhmunitinv", "", f"|- ( ( F e. ( M RingHom N ) /\\ "
         f"x e. {UMS} ) -> ( F ` {IX} ) = ( {INV} ` {FX} ) )"),
        ("ri", "syl2anc", "hd xu ri0"),
        ("fis", "eqeltrd", "ri ivs"),
        ("mr0", "drngring", "", "|- ( M e. DivRing -> M e. Ring )"),
        ("mr", "syl", "md mr0"),
        ("iu0", "unitinvcl", "ume ime", f"|- ( ( M e. Ring /\\ "
         f"x e. {UMS} ) -> {IX} e. {UMS} )"),
        ("iu", "syl2anc", "mr xu iu0"),
        ("us", "unitss", "bme ume", f"|- {UMS} C_ {BM}"),
        ("ib", "sselid", "us iu"),
        ("q0", "elpreima", "", f"|- ( F Fn {BM} -> ( {IX} e. {P} <-> "
         f"( {IX} e. {BM} /\\ ( F ` {IX} ) e. S ) ) )"),
        ("q1", "syl", "fnd q0"),
        ("q2", "jca", "ib fis", f"|- ( {D} -> ( {IX} e. {BM} /\\ "
         f"( F ` {IX} ) e. S ) )"),
        ("q", "mpbird", "q2 q1"),
        ("ra", "ralrimiva", "q"),
        ("is", "issdrg2", "ime zme", f"|- ( {P} e. ( SubDRing ` M ) <-> "
         f"( M e. DivRing /\\ {P} e. ( SubRing ` M ) /\\ "
         f"A. x e. ( {P} \\ {{ {ZM} }} ) ( {IMV} ` x ) e. {P} ) )"),
        ("qed", "syl3anbrc", "m pr ra is"),
    ],
)

ALL = [sdrgima, sdrgpreima]
