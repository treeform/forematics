"""Initial and terminal objects, from Mathlib."""
AUTHOR = "opus"
IT = "Mathlib.CategoryTheory.Limits.Shapes.IsTerminal"

HB = ("b", "|- B = ( Base ` C )")
HH = ("h", "|- H = ( Hom ` C )")
HC = ("c", "|- ( ph -> C e. Cat )")
HX = ("x", "|- ( ph -> X e. B )")
KIND = {
    True: ("TermO", "istermoi", "termo"),
    False: ("InitO", "isinitoi", "inito"),
}


def ho(term, b, o="O"):
    """Returns the hom-set between ` b ` and the object ` o ` ."""
    return f"( {b} H {o} )" if term else f"( {o} H {b} )"


def ho2(term, b, o):
    """Returns the hom-set between ` b ` and ` o ` with ` Hom ` written."""
    return f"( {b} ( Hom ` C ) {o} )" if term else f"( {o} ( Hom ` C ) {b} )"


def ob(term, o="O", h="h"):
    """Returns ` H ` (or the given hom) membership hypothesis for ` O ` ."""
    kind = KIND[term][0]
    return (o.lower(), f"|- ( ph -> {o} e. ( {kind} ` C ) )")


def unique(term, x="X", xb="x", b="b", h="h", o="O", ohyp="o", hom=ho,
           p=""):
    """Returns steps proving ` E! h h e. ` the hom-set of ` x ` and ` o ` ."""
    kind, thm, _ = KIND[term]
    hb = "B" if b == "b" else "( Base ` C )"
    return [
        (p + "a", thm, f"{b} {h} c",
         f"|- ( ( ph /\\ {o} e. ( {kind} ` C ) ) -> ( {o} e. {hb} /\\ "
         f"A. b e. {hb} E! h h e. {hom(term, 'b', o)} ) )"),
        (p + "a1", "mpdan", f"{ohyp} {p}a"),
        (p + "ob", "simpld", p + "a1"),
        (p + "a2", "simprd", p + "a1"),
        (p + "s1", "oveq1" if term else "oveq2", "",
         f"|- ( b = {x} -> {hom(term, 'b', o)} = {hom(term, x, o)} )"),
        (p + "s2", "eleq2d", p + "s1",
         f"|- ( b = {x} -> ( h e. {hom(term, 'b', o)} <-> "
         f"h e. {hom(term, x, o)} ) )"),
        (p + "s3", "eubidv", p + "s2",
         f"|- ( b = {x} -> ( E! h h e. {hom(term, 'b', o)} <-> "
         f"E! h h e. {hom(term, x, o)} ) )"),
        ("eu", "rspcdva", f"{p}s3 {p}a2 {xb}"),
    ]


def homeq(term):
    """Returns the theorem that two morphisms into a terminal object agree."""
    _, _, pre = KIND[term]
    hs = ho(term, "X")
    name = "Terminal" if term else "Initial"
    word = "to a terminal" if term else "from an initial"
    return dict(
        label=f"{pre}homeq", lean=f"CategoryTheory.Limits.Is{name}.hom__ext",
        module=IT,
        text=f"Any two morphisms {word} object are equal.  Compare "
        f"~ {pre}id .",
        hyps=[HB, HH, HC, ob(term), HX,
              ("f", f"|- ( ph -> F e. {hs} )"),
              ("g", f"|- ( ph -> G e. {hs} )")],
        concl="|- ( ph -> F = G )",
        dvlines=["$d b h k B $.", "$d b h k C $.", "$d b h k H $.",
                 "$d b h k O $.", "$d b h k X $.", "$d b h k F $.",
                 "$d b h k G $.", "$d b h k ph $."],
        steps=unique(term) + [
            ("mo1", "eumo", "",
             f"|- ( E! h h e. {hs} -> E* h h e. {hs} )"),
            ("mo", "syl", "eu mo1"),
            ("m1", "moel", "",
             f"|- ( E* h h e. {hs} <-> A. h e. {hs} A. k e. {hs} h = k )"),
            ("m2", "sylib", "mo m1"),
            ("r1", "eqeq1", "", "|- ( h = F -> ( h = k <-> F = k ) )"),
            ("r2", "eqeq2", "", "|- ( k = G -> ( F = k <-> F = G ) )"),
            ("r", "rspc2v", "r1 r2",
             f"|- ( ( F e. {hs} /\\ G e. {hs} ) -> "
             f"( A. h e. {hs} A. k e. {hs} h = k -> F = G ) )"),
            ("r3", "syl2anc", "f g r"),
            ("qed", "mpd", "m2 r3"),
        ],
    )


termohomeq = homeq(True)
initohomeq = homeq(False)

HO = ("o2", "|- .x. = ( comp ` C )")
H1 = ("1", "|- .1. = ( Id ` C )")
HS = ("s", "|- S = ( Sect ` C )")


def ofacts(term):
    """Returns steps for ` O e. B ` ."""
    kind, thm, _ = KIND[term]
    return [
        ("a", thm, "b h c",
         f"|- ( ( ph /\\ O e. ( {kind} ` C ) ) -> ( O e. B /\\ "
         f"A. b e. B E! h h e. {ho(term, 'b')} ) )"),
        ("a1", "mpdan", "o a"),
        ("ob", "simpld", "a1"),
    ]


termosect = dict(
    label="termosect", lean="CategoryTheory.Limits.IsTerminal.isSplitMono__from",
    module=IT,
    text="Any morphism ` F ` out of a terminal object is a section, with any "
    "morphism back as its retraction.  Compare ~ termoid .",
    hyps=[HB, HH, HO, H1, HS, HC, ob(True), HX,
          ("f", "|- ( ph -> F e. ( O H X ) )"),
          ("g", "|- ( ph -> G e. ( X H O ) )")],
    concl="|- ( ph -> F ( O S X ) G )",
    dvlines=["$d b h B $.", "$d b h C $.", "$d b h H $.", "$d b h O $."],
    steps=ofacts(True) + [
        ("is", "issect2", "b h o2 1 s c ob x f g"),
        ("gf", "catcocl", "b h o2 c ob x ob f g"),
        ("id", "catidcl", "b h 1 c ob"),
        ("eq", "termohomeq", "b h c o ob gf id"),
        ("qed", "mpbird", "eq is"),
    ],
)

initosect = dict(
    label="initosect", lean="CategoryTheory.Limits.IsInitial.isSplitEpi__to",
    module=IT,
    text="Any morphism ` F ` into an initial object is a retraction, with "
    "any morphism back as its section.  Compare ~ initoid .",
    hyps=[HB, HH, HO, H1, HS, HC, ob(False), HX,
          ("f", "|- ( ph -> F e. ( X H O ) )"),
          ("g", "|- ( ph -> G e. ( O H X ) )")],
    concl="|- ( ph -> G ( O S X ) F )",
    dvlines=["$d b h B $.", "$d b h C $.", "$d b h H $.", "$d b h O $."],
    steps=ofacts(False) + [
        ("is", "issect2", "b h o2 1 s c ob x g f"),
        ("fg", "catcocl", "b h o2 c ob x ob g f"),
        ("id", "catidcl", "b h 1 c ob"),
        ("eq", "initohomeq", "b h c o ob fg id"),
        ("qed", "mpbird", "eq is"),
    ],
)


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def lift(ctx, pairs):
    """Returns adantr steps that move hypotheses into a context."""
    return [
        (f"{n}'", "adantr", n, f"|- ( {ctx} -> {body} )")
        for n, body in pairs
    ]


CT = "( ph /\\ h e. ( X H O ) )"
termomon = dict(
    label="termomon", lean="CategoryTheory.Limits.IsTerminal.mono__from",
    module=IT,
    text="Any morphism out of a terminal object is a monomorphism.  "
    "Compare ~ termosect .",
    hyps=[HB, HH, ("m", "|- M = ( Mono ` C )"), HC, ob(True), HX,
          ("f", "|- ( ph -> F e. ( O H X ) )")],
    concl="|- ( ph -> F e. ( O M X ) )",
    dvlines=["$d b h B $.", "$d b h C $.", "$d b h H $.", "$d b h O $.",
             "$d b h X $.", "$d h F $.", "$d h M $.", "$d b h ph $."],
    steps=unique(True) + [
        ("ex1", "euex", "", "|- ( E! h h e. ( X H O ) -> "
         "E. h h e. ( X H O ) )"),
        ("ex", "syl", "eu ex1"),
        eqid("o2", "( comp ` C )"), eqid("1", "( Id ` C )"),
        eqid("s", "( Sect ` C )"),
        ("hb", "simpr", "", f"|- ( {CT} -> h e. ( X H O ) )"),
    ] + lift(CT, [("c", "C e. Cat"), ("o", "O e. ( TermO ` C )"),
                  ("x", "X e. B"), ("f", "F e. ( O H X )"),
                  ("ob", "O e. B")]) + [
        ("se", "termosect", "b h o2 1 s c' o' x' f' hb"),
        ("mo", "sectmon", "b m s c' ob' x' se"),
        ("mo1", "ex", "mo"),
        ("mo2", "exlimdv", "mo1",
         "|- ( ph -> ( E. h h e. ( X H O ) -> F e. ( O M X ) ) )"),
        ("qed", "mpd", "ex mo2"),
    ],
)

CI = "( ph /\\ h e. ( O H X ) )"
initoepi = dict(
    label="initoepi", lean="CategoryTheory.Limits.IsInitial.epi__to",
    module=IT,
    text="Any morphism into an initial object is an epimorphism.  "
    "Compare ~ initosect .",
    hyps=[HB, HH, ("e", "|- E = ( Epi ` C )"), HC, ob(False), HX,
          ("f", "|- ( ph -> F e. ( X H O ) )")],
    concl="|- ( ph -> F e. ( X E O ) )",
    dvlines=["$d b h B $.", "$d b h C $.", "$d b h H $.", "$d b h O $.",
             "$d b h X $.", "$d h E $.", "$d h F $.", "$d b h ph $."],
    steps=unique(False) + [
        ("ex1", "euex", "", "|- ( E! h h e. ( O H X ) -> "
         "E. h h e. ( O H X ) )"),
        ("ex", "syl", "eu ex1"),
        eqid("o2", "( comp ` C )"), eqid("1", "( Id ` C )"),
        eqid("s", "( Sect ` C )"),
        ("hb", "simpr", "", f"|- ( {CI} -> h e. ( O H X ) )"),
    ] + lift(CI, [("c", "C e. Cat"), ("o", "O e. ( InitO ` C )"),
                  ("x", "X e. B"), ("f", "F e. ( X H O )"),
                  ("ob", "O e. B")]) + [
        ("se", "initosect", "b h o2 1 s c' o' x' f' hb"),
        ("ep", "sectepi", "b e s c' ob' x' se"),
        ("ep1", "ex", "ep"),
        ("ep2", "exlimdv", "ep1",
         "|- ( ph -> ( E. h h e. ( O H X ) -> F e. ( X E O ) ) )"),
        ("qed", "mpd", "ex ep2"),
    ],
)


def iso(term):
    """Returns the theorem that a morphism of terminal objects is an iso."""
    kind, thm, pre = KIND[term]
    name = "Terminal" if term else "Initial"
    word = "terminal" if term else "initial"
    # The morphism back goes from B to A; it exists because A is terminal,
    # or because B is initial.
    other, src = ("A", "a") if term else ("B", "b")
    back = "( B ( Hom ` C ) A )"
    ctx = f"( ph /\\ h e. {back} )"
    bc = "( Base ` C )"
    if term:
        uni = unique(True, x="B", xb="bb", b="eB", h="eH", o="A",
                     ohyp="a", hom=ho2, p="u")
    else:
        uni = unique(False, x="A", xb="ab", b="eB", h="eH", o="B",
                     ohyp="b", hom=ho2, p="u")
    return dict(
        label=f"{pre}iso",
        lean=f"CategoryTheory.Limits.isIso__of__is{name}", module=IT,
        text=f"Any morphism between {word} objects is an isomorphism.  "
        f"Compare ~ 2{pre}inv .",
        hyps=[HC, ("a", f"|- ( ph -> A e. ( {kind} ` C ) )"),
              ("b", f"|- ( ph -> B e. ( {kind} ` C ) )"),
              ("f", "|- ( ph -> F e. ( A ( Hom ` C ) B ) )")],
        concl="|- ( ph -> F e. ( A ( Iso ` C ) B ) )",
        dvlines=["$d b h A $.", "$d b h B $.", "$d b h C $.", "$d h F $.",
                 "$d b h ph $."],
        steps=[
            eqid("eB", bc), eqid("eH", "( Hom ` C )"),
            eqid("eN", "( Inv ` C )"), eqid("eI", "( Iso ` C )"),
            (f"{pre}o", f"{pre}o", "",
             f"|- ( C e. Cat -> ( A e. ( {kind} ` C ) -> A e. {bc} ) )"),
            ("ab", "sylc", f"c a {pre}o"),
            (f"{pre}o2", f"{pre}o", "",
             f"|- ( C e. Cat -> ( B e. ( {kind} ` C ) -> B e. {bc} ) )"),
            ("bb", "sylc", f"c b {pre}o2"),
        ] + uni + [
            ("ex1", "euex", "", f"|- ( E! h h e. {back} -> "
             f"E. h h e. {back} )"),
            ("ex", "syl", "eu ex1"),
            ("cs", "simpl", "", f"|- ( {ctx} -> ph )"),
            ("hb", "simpr", "", f"|- ( {ctx} -> h e. {back} )"),
        ] + lift(ctx, [("c", "C e. Cat"), ("f", "F e. ( A ( Hom ` C ) B )"),
                       ("ab", f"A e. {bc}"), ("bb", f"B e. {bc}")]) + [
            ("inv0", f"2{pre}inv", "c a b",
             "|- ( ( ph /\\ h e. ( B ( Hom ` C ) A ) /\\ "
             "F e. ( A ( Hom ` C ) B ) ) -> F ( A ( Inv ` C ) B ) h )"),
            ("inv", "syl3anc", "cs hb f' inv0"),
            ("is", "inviso1", "eB eN c' ab' bb' eI inv"),
            ("is1", "ex", "is"),
            ("is2", "exlimdv", "is1",
             f"|- ( ph -> ( E. h h e. {back} -> "
             "F e. ( A ( Iso ` C ) B ) ) )"),
            ("qed", "mpd", "ex is2"),
        ],
    )


termoiso = iso(True)
initoiso = iso(False)

ALL = [
    termohomeq, initohomeq, termosect, initosect, termomon, initoepi,
    termoiso, initoiso,
]
