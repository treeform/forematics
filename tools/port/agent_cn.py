"""Continuous maps and closures, from Mathlib."""
AUTHOR = "opus"
CONT = "Mathlib.Topology.Continuous"
HX = ("1", "|- X = U. J")
HY = ("2", "|- Y = U. K")
FC = "F e. ( J Cn K )"
KS = "( ( cls ` J ) ` S )"


def kk(x):
    """Returns the closure of a set in the second topology."""
    return f"( ( cls ` K ) ` {x} )"


def thm(label, lean, text, ant, concl, steps):
    """Packs one closed form theorem about a continuous map."""
    return dict(
        label=label, lean=lean, module=CONT, text=text, hyps=[HX, HY],
        concl=f"|- ( {ant} -> {concl} )", steps=steps,
    )


A1 = f"( {FC} /\\ ( S C_ X /\\ T C_ Y ) /\\ ( F \" S ) C_ T )"
cnclsss = thm(
    "cnclsss", "Set.MapsTo.closure",
    "If a continuous function maps a set into another, it maps the closure "
    "of the first into the closure of the second.  Compare ~ cnclsi .",
    A1, f"( F \" {KS} ) C_ {kk('T')}",
    [
        ("f", "simp1", "", f"|- ( {A1} -> {FC} )"),
        ("sx", "simp2l", "", f"|- ( {A1} -> S C_ X )"),
        ("ty", "simp2r", "", f"|- ( {A1} -> T C_ Y )"),
        ("m", "simp3", "", f"|- ( {A1} -> ( F \" S ) C_ T )"),
        ("ai", "cnclsi", "1", f"|- ( ( {FC} /\\ S C_ X ) -> ( F \" {KS} ) "
         f"C_ {kk('( F \" S )')} )"),
        ("a", "syl2anc", "f sx ai"),
        ("k0", "cntop2", "", f"|- ( {FC} -> K e. Top )"),
        ("k", "syl", "f k0"),
        ("bi", "clsss", "2", f"|- ( ( K e. Top /\\ T C_ Y /\\ ( F \" S ) "
         f"C_ T ) -> {kk('( F \" S )')} C_ {kk('T')} )"),
        ("b", "syl3anc", "k ty m bi"),
        ("qed", "sstrd", "a b"),
    ],
)

A2 = (f"( {FC} /\\ ( S C_ X /\\ T C_ Y ) /\\ ( ( F \" S ) C_ T /\\ "
      f"A e. {KS} ) )")
cnelcls = thm(
    "cnelcls", "map__mem__closure",
    "If a continuous function maps a set into another, it maps each point "
    "of the closure of the first into the closure of the second.",
    A2, f"( F ` A ) e. {kk('T')}",
    [
        ("f", "simp1", "", f"|- ( {A2} -> {FC} )"),
        ("st", "simp2", "", f"|- ( {A2} -> ( S C_ X /\\ T C_ Y ) )"),
        ("sx", "simp2l", "", f"|- ( {A2} -> S C_ X )"),
        ("m", "simp3l", "", f"|- ( {A2} -> ( F \" S ) C_ T )"),
        ("a", "simp3r", "", f"|- ( {A2} -> A e. {KS} )"),
        ("ci", "cnclsss", "1 2", f"|- ( {A1} -> ( F \" {KS} ) C_ "
         f"{kk('T')} )"),
        ("c", "syl3anc", "f st m ci"),
        ("ff0", "cnf", "1 2", f"|- ( {FC} -> F : X --> Y )"),
        ("ff", "syl", "f ff0"),
        ("fn0", "ffn", "", "|- ( F : X --> Y -> F Fn X )"),
        ("fn", "syl", "ff fn0"),
        ("j0", "cntop1", "", f"|- ( {FC} -> J e. Top )"),
        ("j", "syl", "f j0"),
        ("kx0", "clsss3", "1", f"|- ( ( J e. Top /\\ S C_ X ) -> {KS} "
         "C_ X )"),
        ("kx", "syl2anc", "j sx kx0"),
        ("im0", "fnfvima", "", f"|- ( ( F Fn X /\\ {KS} C_ X /\\ A e. {KS} "
         f") -> ( F ` A ) e. ( F \" {KS} ) )"),
        ("im", "syl3anc", "fn kx a im0"),
        ("qed", "sseldd", "c im"),
    ],
)

A3 = f"( {FC} /\\ S C_ X /\\ ( C e. ( Clsd ` K ) /\\ ( F \" S ) C_ C ) )"
cnclscld = thm(
    "cnclscld", "Set.MapsTo.closure__left",
    "If a continuous function maps a set into a closed set, it maps the "
    "closure of the first set into the closed set.  Compare ~ cnclsss .",
    A3, f"( F \" {KS} ) C_ C",
    [
        ("f", "simp1", "", f"|- ( {A3} -> {FC} )"),
        ("sx", "simp2", "", f"|- ( {A3} -> S C_ X )"),
        ("c", "simp3l", "", f"|- ( {A3} -> C e. ( Clsd ` K ) )"),
        ("m", "simp3r", "", f"|- ( {A3} -> ( F \" S ) C_ C )"),
        ("cy0", "cldss", "2", "|- ( C e. ( Clsd ` K ) -> C C_ Y )"),
        ("cy", "syl", "c cy0"),
        ("sy", "jca", "sx cy"),
        ("ai", "cnclsss", "1 2", f"|- ( ( {FC} /\\ ( S C_ X /\\ C C_ Y ) "
         f"/\\ ( F \" S ) C_ C ) -> ( F \" {KS} ) C_ {kk('C')} )"),
        ("a", "syl3anc", "f sy m ai"),
        ("b0", "cldcls", "", f"|- ( C e. ( Clsd ` K ) -> {kk('C')} = C )"),
        ("b", "syl", "c b0"),
        ("qed", "sseqtrd", "a b"),
    ],
)

A4 = f"( {FC} /\\ S C_ X )"
IM = f"( F \" {KS} )"
cnclsima = thm(
    "cnclsima", "closure__image__closure",
    "The closure of the image of the closure of a set under a continuous "
    "function is the closure of the image of the set.  Compare ~ cnclsi .",
    A4, f"{kk(IM)} = {kk('( F \" S )')}",
    [
        ("f", "simpl", "", f"|- ( {A4} -> {FC} )"),
        ("sx", "simpr", "", f"|- ( {A4} -> S C_ X )"),
        ("j0", "cntop1", "", f"|- ( {FC} -> J e. Top )"),
        ("j", "syl", "f j0"),
        ("k0", "cntop2", "", f"|- ( {FC} -> K e. Top )"),
        ("k", "syl", "f k0"),
        ("ff0", "cnf", "1 2", f"|- ( {FC} -> F : X --> Y )"),
        ("ff", "syl", "f ff0"),
        ("fsy0", "fimass", "", "|- ( F : X --> Y -> ( F \" S ) C_ Y )"),
        ("fsy", "syl", "ff fsy0"),
        ("fcy0", "fimass", "", f"|- ( F : X --> Y -> {IM} C_ Y )"),
        ("fcy", "syl", "ff fcy0"),
        ("cc0", "clscld", "2", f"|- ( ( K e. Top /\\ ( F \" S ) C_ Y ) -> "
         f"{kk('( F \" S )')} e. ( Clsd ` K ) )"),
        ("cc", "syl2anc", "k fsy cc0"),
        ("a", "cnclsi", "1", f"|- ( {A4} -> {IM} C_ {kk('( F \" S )')} )"),
        ("le0", "clsss2", "2", f"|- ( ( {kk('( F \" S )')} e. ( Clsd ` K ) "
         f"/\\ {IM} C_ {kk('( F \" S )')} ) -> {kk(IM)} C_ "
         f"{kk('( F \" S )')} )"),
        ("le", "syl2anc", "cc a le0"),
        ("g0", "sscls", "1", f"|- ( ( J e. Top /\\ S C_ X ) -> S C_ {KS} )"),
        ("g1", "syl2anc", "j sx g0"),
        ("g2", "imass2", "", f"|- ( S C_ {KS} -> ( F \" S ) C_ {IM} )"),
        ("g3", "syl", "g1 g2"),
        ("g4", "clsss", "2", f"|- ( ( K e. Top /\\ {IM} C_ Y /\\ "
         f"( F \" S ) C_ {IM} ) -> {kk('( F \" S )')} C_ {kk(IM)} )"),
        ("ge", "syl3anc", "k fcy g3 g4"),
        ("qed", "eqssd", "le ge"),
    ],
)

cnclssscnv = thm(
    "cnclssscnv", "closure__subset__preimage__closure__image",
    "The closure of a set is included in the preimage of the closure of its "
    "image under a continuous function.  Compare ~ cnclsi and ~ cncls2i .",
    A4, f"{KS} C_ ( `' F \" {kk('( F \" S )')} )",
    [
        ("f", "simpl", "", f"|- ( {A4} -> {FC} )"),
        ("sx", "simpr", "", f"|- ( {A4} -> S C_ X )"),
        ("j0", "cntop1", "", f"|- ( {FC} -> J e. Top )"),
        ("j", "syl", "f j0"),
        ("ff0", "cnf", "1 2", f"|- ( {FC} -> F : X --> Y )"),
        ("ff", "syl", "f ff0"),
        ("fu0", "ffun", "", "|- ( F : X --> Y -> Fun F )"),
        ("fu", "syl", "ff fu0"),
        ("fd0", "fdm", "", "|- ( F : X --> Y -> dom F = X )"),
        ("fd", "syl", "ff fd0"),
        ("kx0", "clsss3", "1", f"|- ( ( J e. Top /\\ S C_ X ) -> {KS} "
         "C_ X )"),
        ("kx", "syl2anc", "j sx kx0"),
        ("kd", "sseqtrrd", "kx fd"),
        ("b0", "funimass3", "", f"|- ( ( Fun F /\\ {KS} C_ dom F ) -> ( "
         f"{IM} C_ {kk('( F \" S )')} <-> {KS} C_ ( `' F \" "
         f"{kk('( F \" S )')} ) ) )"),
        ("b", "syl2anc", "fu kd b0"),
        ("a", "cnclsi", "1", f"|- ( {A4} -> {IM} C_ {kk('( F \" S )')} )"),
        ("qed", "mpbid", "a b"),
    ],
)

ALL = [cnclsss, cnelcls, cnclscld, cnclsima, cnclssscnv]
