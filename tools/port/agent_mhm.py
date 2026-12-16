"""Monoid homomorphisms: pointwise sums and constant maps (Mathlib Hom)."""
AUTHOR = "opus"
HDEFS = "Mathlib.Algebra.Group.Hom.Defs"
HBASIC = "Mathlib.Algebra.Group.Hom.Basic"
BM = "( Base ` M )"
CN = "( Base ` N )"
PM = "( +g ` M )"
ZM = "( 0g ` M )"
ZN = "( 0g ` N )"
FM = "F e. ( M MndHom N )"
GM = "G e. ( M MndHom N )"
PH = f"( N e. CMnd /\\ {FM} /\\ {GM} )"
CX = f"( {PH} /\\ ( x e. {BM} /\\ y e. {BM} ) )"
FG = "( F oF .+ G )"
XY = f"( x {PM} y )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def ap(h, a):
    """Returns the value of a function at a point."""
    return f"( {h} ` {a} )"


def fv(name, a, refs):
    """Returns steps evaluating the pointwise sum at a point."""
    return [
        (f"{name}0", "fnfvof", "",
         f"|- ( ( ( F Fn {BM} /\\ G Fn {BM} ) /\\ ( {BM} e. _V /\\ "
         f"{a} e. {BM} ) ) -> {ap(FG, a)} = ( {ap('F', a)} .+ "
         f"{ap('G', a)} ) )"),
        (name, "syl22anc", f"{refs} {name}0"),
    ]


def lin(name, h, hm):
    """Returns steps applying additivity of a homomorphism at x and y."""
    return [
        (f"{name}0", "mhmlin", "b pm p",
         f"|- ( ( {h} e. ( M MndHom N ) /\\ x e. {BM} /\\ y e. {BM} ) -> "
         f"{ap(h, XY)} = ( {ap(h, 'x')} .+ {ap(h, 'y')} ) )"),
        (name, "syl3anc", f"{hm} cxb cyb {name}0"),
    ]


mhmplusg = dict(
    label="mhmplusg", lean=None, module=HBASIC,
    text="The pointwise sum of two monoid homomorphisms into a commutative "
    "monoid is a monoid homomorphism.  Compare ~ ghmplusg .",
    hyps=[("p", "|- .+ = ( +g ` N )")],
    concl=f"|- ( {PH} -> {FG} e. ( M MndHom N ) )",
    steps=[
        eqid("b", BM), eqid("c", CN), eqid("pm", PM), eqid("zm", ZM),
        eqid("zn", ZN),
        ("cm", "simp1", "", f"|- ( {PH} -> N e. CMnd )"),
        ("f", "simp2", "", f"|- ( {PH} -> {FM} )"),
        ("g", "simp3", "", f"|- ( {PH} -> {GM} )"),
        ("s0", "mhmrcl1", "", f"|- ( {FM} -> M e. Mnd )"),
        ("s", "syl", "f s0"),
        ("t0", "cmnmnd", "", "|- ( N e. CMnd -> N e. Mnd )"),
        ("t", "syl", "cm t0"),
        ("ff0", "mhmf", "b c", f"|- ( {FM} -> F : {BM} --> {CN} )"),
        ("ff", "syl", "f ff0"),
        ("gf0", "mhmf", "b c", f"|- ( {GM} -> G : {BM} --> {CN} )"),
        ("gf", "syl", "g gf0"),
        ("fn", "ffnd", "ff"),
        ("gn", "ffnd", "gf"),
        ("bv", "fvexd", "", f"|- ( {PH} -> {BM} e. _V )"),
        ("ot", "adantr", "t",
         f"|- ( ( {PH} /\\ ( x e. {CN} /\\ y e. {CN} ) ) -> N e. Mnd )"),
        ("ox", "simprl", "",
         f"|- ( ( {PH} /\\ ( x e. {CN} /\\ y e. {CN} ) ) -> x e. {CN} )"),
        ("oy", "simprr", "",
         f"|- ( ( {PH} /\\ ( x e. {CN} /\\ y e. {CN} ) ) -> y e. {CN} )"),
        ("oc0", "mndcl", "c p",
         f"|- ( ( N e. Mnd /\\ x e. {CN} /\\ y e. {CN} ) -> "
         f"( x .+ y ) e. {CN} )"),
        ("oc", "syl3anc", "ot ox oy oc0"),
        ("ii", "inidm", "", f"|- ( {BM} i^i {BM} ) = {BM}"),
        ("fo", "off", "oc ff gf bv bv ii",
         f"|- ( {PH} -> {FG} : {BM} --> {CN} )"),
        ("cfn", "adantr", "fn", f"|- ( {CX} -> F Fn {BM} )"),
        ("cgn", "adantr", "gn", f"|- ( {CX} -> G Fn {BM} )"),
        ("cbv", "adantr", "bv", f"|- ( {CX} -> {BM} e. _V )"),
        ("cs", "adantr", "s", f"|- ( {CX} -> M e. Mnd )"),
        ("ccm", "adantr", "cm", f"|- ( {CX} -> N e. CMnd )"),
        ("cf", "adantr", "f", f"|- ( {CX} -> {FM} )"),
        ("cg", "adantr", "g", f"|- ( {CX} -> {GM} )"),
        ("cff", "adantr", "ff", f"|- ( {CX} -> F : {BM} --> {CN} )"),
        ("cgf", "adantr", "gf", f"|- ( {CX} -> G : {BM} --> {CN} )"),
        ("cxb", "simprl", "", f"|- ( {CX} -> x e. {BM} )"),
        ("cyb", "simprr", "", f"|- ( {CX} -> y e. {BM} )"),
        ("xy0", "mndcl", "b pm",
         f"|- ( ( M e. Mnd /\\ x e. {BM} /\\ y e. {BM} ) -> {XY} e. {BM} )"),
        ("cxy", "syl3anc", "cs cxb cyb xy0"),
        *fv("vxy", XY, "cfn cgn cbv cxy"),
        *fv("vx", "x", "cfn cgn cbv cxb"),
        *fv("vy", "y", "cfn cgn cbv cyb"),
        *lin("lf", "F", "cf"),
        *lin("lg", "G", "cg"),
        ("e1", "oveq12d", "lf lg",
         f"|- ( {CX} -> ( {ap('F', XY)} .+ {ap('G', XY)} ) = "
         f"( ( {ap('F', 'x')} .+ {ap('F', 'y')} ) .+ "
         f"( {ap('G', 'x')} .+ {ap('G', 'y')} ) ) )"),
        ("fx", "ffvelcdmd", "cff cxb"),
        ("fy", "ffvelcdmd", "cff cyb"),
        ("gx", "ffvelcdmd", "cgf cxb"),
        ("gy", "ffvelcdmd", "cgf cyb"),
        ("fxy", "jca", "fx fy"),
        ("gxy", "jca", "gx gy"),
        ("e20", "cmn4", "c p",
         f"|- ( ( N e. CMnd /\\ ( {ap('F', 'x')} e. {CN} /\\ "
         f"{ap('F', 'y')} e. {CN} ) /\\ ( {ap('G', 'x')} e. {CN} /\\ "
         f"{ap('G', 'y')} e. {CN} ) ) -> ( ( {ap('F', 'x')} .+ "
         f"{ap('F', 'y')} ) .+ ( {ap('G', 'x')} .+ {ap('G', 'y')} ) ) = "
         f"( ( {ap('F', 'x')} .+ {ap('G', 'x')} ) .+ ( {ap('F', 'y')} .+ "
         f"{ap('G', 'y')} ) ) )"),
        ("e2", "syl3anc", "ccm fxy gxy e20"),
        ("e12", "eqtrd", "e1 e2"),
        ("rhs", "oveq12d", "vx vy",
         f"|- ( {CX} -> ( {ap(FG, 'x')} .+ {ap(FG, 'y')} ) = "
         f"( ( {ap('F', 'x')} .+ {ap('G', 'x')} ) .+ "
         f"( {ap('F', 'y')} .+ {ap('G', 'y')} ) ) )"),
        ("ad", "3eqtr4d", "e12 vxy rhs"),
        ("z0", "mndidcl", "b zm", f"|- ( M e. Mnd -> {ZM} e. {BM} )"),
        ("zb", "syl", "s z0"),
        *fv("zx", ZM, "fn gn bv zb"),
        ("hf0", "mhm0", "zm zn", f"|- ( {FM} -> {ap('F', ZM)} = {ZN} )"),
        ("hf", "syl", "f hf0"),
        ("hg0", "mhm0", "zm zn", f"|- ( {GM} -> {ap('G', ZM)} = {ZN} )"),
        ("hg", "syl", "g hg0"),
        ("h1", "oveq12d", "hf hg",
         f"|- ( {PH} -> ( {ap('F', ZM)} .+ {ap('G', ZM)} ) = "
         f"( {ZN} .+ {ZN} ) )"),
        ("zc0", "mndidcl", "c zn", f"|- ( N e. Mnd -> {ZN} e. {CN} )"),
        ("zc", "syl", "t zc0"),
        ("h20", "mndlid", "c p zn",
         f"|- ( ( N e. Mnd /\\ {ZN} e. {CN} ) -> ( {ZN} .+ {ZN} ) = {ZN} )"),
        ("h2", "syl2anc", "t zc h20"),
        ("h", "3eqtrd", "zx h1 h2"),
        ("qed", "ismhmd", "b c pm p zm zn s t fo ad h"),
    ],
    dvlines=["$d x y F $.", "$d x y G $.", "$d x y M $.", "$d x y N $.",
             "$d x y .+ $."],
)

mhmco0 = dict(
    label="mhmco0", lean="map__comp__one", module=HDEFS,
    text="A monoid homomorphism composed with a constant zero function is "
    "the constant zero function.  Compare ~ mhm0 and ~ fcoconst .",
    hyps=[("z", "|- .0. = ( 0g ` S )"), ("y", "|- Z = ( 0g ` T )")],
    concl="|- ( F e. ( S MndHom T ) -> "
    "( F o. ( I X. { .0. } ) ) = ( I X. { Z } ) )",
    steps=[
        eqid("b", "( Base ` S )"), eqid("c", "( Base ` T )"),
        ("f", "mhmf", "b c",
         "|- ( F e. ( S MndHom T ) -> F : ( Base ` S ) --> ( Base ` T ) )"),
        ("fn", "ffnd", "f"),
        ("m", "mhmrcl1", "", "|- ( F e. ( S MndHom T ) -> S e. Mnd )"),
        ("zi", "mndidcl", "b z", "|- ( S e. Mnd -> .0. e. ( Base ` S ) )"),
        ("zb", "syl", "m zi"),
        ("fc0", "fcoconst", "",
         "|- ( ( F Fn ( Base ` S ) /\\ .0. e. ( Base ` S ) ) -> "
         "( F o. ( I X. { .0. } ) ) = ( I X. { ( F ` .0. ) } ) )"),
        ("fc", "syl2anc", "fn zb fc0"),
        ("ii", "mhm0", "z y", "|- ( F e. ( S MndHom T ) -> ( F ` .0. ) = Z )"),
        ("s", "sneqd", "ii"),
        ("x", "xpeq2d", "s",
         "|- ( F e. ( S MndHom T ) -> ( I X. { ( F ` .0. ) } ) = "
         "( I X. { Z } ) )"),
        ("qed", "eqtrd", "fc x"),
    ],
)

ALL = [mhmplusg, mhmco0]
