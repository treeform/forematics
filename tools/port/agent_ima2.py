"""Images under restrictions and compositions, second pass (Mathlib's
Data.Set.Image and Data.Set.Function)."""
AUTHOR = "opus"
IMG = "Mathlib.Data.Set.Image"
FUN = "Mathlib.Data.Set.Function"


def thm(label, lean, text, concl, steps, module=IMG):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )


T1 = "( F Fn A /\\ X e. A )"
D = "( A \\ { X } )"
SX = "{ ( F ` X ) }"
fnimadifsn = thm(
    "fnimadifsn", "insert__image__compl__eq__range",
    "The range of a function is the value at a point of the domain together "
    "with the image of the rest of the domain.  Compare ~ fnima and "
    "~ fnsnfv .",
    f"|- ( {T1} -> ( {SX} u. ( F \" {D} ) ) = ran F )",
    [
        ("a", "fnsnfv", "", f"|- ( {T1} -> {SX} = ( F \" {{ X }} ) )"),
        ("b", "uneq1d", "a", f"|- ( {T1} -> ( {SX} u. ( F \" {D} ) ) = "
         f"( ( F \" {{ X }} ) u. ( F \" {D} ) ) )"),
        ("c", "imaundi", "", f"|- ( F \" ( {{ X }} u. {D} ) ) = "
         f"( ( F \" {{ X }} ) u. ( F \" {D} ) )"),
        ("g", "eqtr4di", "b c"),
        ("d0", "uncom", "", f"|- ( {{ X }} u. {D} ) = ( {D} u. {{ X }} )"),
        ("d1", "difsnid", "", f"|- ( X e. A -> ( {D} u. {{ X }} ) = A )"),
        ("d2", "eqtrid", "d0 d1"),
        ("d", "adantl", "d2", f"|- ( {T1} -> ( {{ X }} u. {D} ) = A )"),
        ("e", "imaeq2d", "d", f"|- ( {T1} -> ( F \" ( {{ X }} u. {D} ) ) = "
         "( F \" A ) )"),
        ("f0", "fnima", "", "|- ( F Fn A -> ( F \" A ) = ran F )"),
        ("f", "adantr", "f0", f"|- ( {T1} -> ( F \" A ) = ran F )"),
        ("h", "eqtrd", "g e"),
        ("qed", "eqtrd", "h f"),
    ],
)

FA, GB = "( F |` A )", "( G |` B )"
T2 = f"( Fun `' {GB} /\\ Fun `' {FA} /\\ ( F \" A ) C_ B )"
GF = "( ( G o. F ) |` A )"
funcnvresco = thm(
    "funcnvresco", "InjOn.comp",
    "If ` F ` is one-to-one on ` A ` and maps it into ` B ` , and ` G ` is "
    "one-to-one on ` B ` , then ` ( G o. F ) ` is one-to-one on ` A ` .  "
    "Compare ~ f1co .",
    f"|- ( {T2} -> Fun `' {GF} )",
    [
        ("a", "resco", "", f"|- {GF} = ( G o. {FA} )"),
        ("b0", "df-ima", "", f"|- ( F \" A ) = ran {FA}"),
        ("b1", "simp3", "", f"|- ( {T2} -> ( F \" A ) C_ B )"),
        ("b2", "eqsstrrid", "b0 b1"),
        ("c0", "cores", "", f"|- ( ran {FA} C_ B -> ( {GB} o. {FA} ) = "
         f"( G o. {FA} ) )"),
        ("c", "syl", "b2 c0"),
        ("d", "eqtr4id", "a c"),
        ("e", "cnveqd", "d"),
        ("f", "cnvco", "", f"|- `' ( {GB} o. {FA} ) = "
         f"( `' {FA} o. `' {GB} )"),
        ("g", "eqtrdi", "e f"),
        ("h1", "simp2", "", f"|- ( {T2} -> Fun `' {FA} )"),
        ("h2", "simp1", "", f"|- ( {T2} -> Fun `' {GB} )"),
        ("h0", "funco", "", f"|- ( ( Fun `' {FA} /\\ Fun `' {GB} ) -> "
         f"Fun ( `' {FA} o. `' {GB} ) )"),
        ("h", "syl2anc", "h1 h2 h0"),
        ("i", "funeqd", "g"),
        ("qed", "mpbird", "h i"),
    ],
    module=FUN,
)

FC = "( F |` C )"
T3 = f"( Fun `' {FC} /\\ A C_ C /\\ B C_ C )"
AB = "( A i^i B )"
imainres = thm(
    "imainres", "InjOn.image__inter",
    "The image of an intersection of two subclasses of a class on which a "
    "function is one-to-one is the intersection of the images.  Compare "
    "~ imain .",
    f"|- ( {T3} -> ( F \" {AB} ) = ( ( F \" A ) i^i ( F \" B ) ) )",
    [
        ("a0", "imain", "", f"|- ( Fun `' {FC} -> ( {FC} \" {AB} ) = "
         f"( ( {FC} \" A ) i^i ( {FC} \" B ) ) )"),
        ("s1", "simp1", "", f"|- ( {T3} -> Fun `' {FC} )"),
        ("a", "syl", "s1 a0"),
        ("s2", "simp2", "", f"|- ( {T3} -> A C_ C )"),
        ("s3", "simp3", "", f"|- ( {T3} -> B C_ C )"),
        ("b0", "ssinss1", "", f"|- ( A C_ C -> {AB} C_ C )"),
        ("b", "syl", "s2 b0"),
        ("c0", "resima2", "", f"|- ( {AB} C_ C -> ( {FC} \" {AB} ) = "
         f"( F \" {AB} ) )"),
        ("c", "syl", "b c0"),
        ("d0", "resima2", "", f"|- ( A C_ C -> ( {FC} \" A ) = "
         "( F \" A ) )"),
        ("d", "syl", "s2 d0"),
        ("e0", "resima2", "", f"|- ( B C_ C -> ( {FC} \" B ) = "
         "( F \" B ) )"),
        ("e", "syl", "s3 e0"),
        ("f", "ineq12d", "d e"),
        ("qed", "3eqtr3d", "a c f"),
    ],
    module=FUN,
)

ALL = [fnimadifsn, funcnvresco, imainres]
