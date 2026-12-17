"""Initial and terminal objects of a category lying in a full subcategory,
following Mathlib."""
AUTHOR = "opus"
TS = "Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal"

HD = ("d", "|- D = ( C |`s S )")
HB = ("b", "|- B = ( Base ` D )")
HC = ("c", "|- ( ph -> C e. Cat )")
HS = ("s", "|- ( ph -> S e. V )")
HX = ("x", "|- ( ph -> X e. B )")
HC_, HD_ = "( Hom ` C )", "( Hom ` D )"
BC = "( Base ` C )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def initerm(init):
    """Returns ~ subcfullinito or ~ subcfulltermo ."""
    kind = "InitO" if init else "TermO"
    word = "an initial" if init else "a terminal"
    hom = (lambda h: f"( X {h} b )") if init else (lambda h: f"( b {h} X )")
    lean = ("the dual of CategoryTheory.Limits.IsTerminal.isTerminalOfObj"
            if init else "CategoryTheory.Limits.IsTerminal.isTerminalOfObj")
    oo = "initoo" if init else "termoo"
    isk = "isinito" if init else "istermo"
    return dict(
        label="subcfullinito" if init else "subcfulltermo", lean=None,
        module=TS,
        text=f"An object of a full subcategory which is {word} object of the "
        f"category is {word} object of the full subcategory.  This is "
        f"{lean} for the inclusion functor, which reflects limits since it "
        "is fully faithful by ~ ressffth .",
        hyps=[HD, HB, HC, HS, HX,
              ("i", f"|- ( ph -> X e. ( {kind} ` C ) )")],
        concl=f"|- ( ph -> X e. ( {kind} ` D ) )",
        dvlines=["$d b h B $.  $d b h C $.  $d b h D $.  $d b h S $.",
                 "$d b h X $.  $d b h ph $.  $d b h V $."],
        steps=[
            eqid("eH", HC_), eqid("eBC", BC), eqid("eHD", HD_),
            ("xc0", oo, "",
             f"|- ( C e. Cat -> ( X e. ( {kind} ` C ) -> X e. {BC} ) )"),
            ("xc", "sylc", "c i xc0"),
            ("ic", isk, "eBC eH c xc",
             f"|- ( ph -> ( X e. ( {kind} ` C ) <-> "
             f"A. b e. {BC} E! h h e. {hom(HC_)} ) )"),
            ("r1", "mpbid", "i ic"),
            ("b0", "ressbas", "d eBC",
             f"|- ( S e. V -> ( S i^i {BC} ) = ( Base ` D ) )"),
            ("b1", "syl", "s b0"),
            ("b2", "eqtr4di", "b1 b", f"|- ( ph -> ( S i^i {BC} ) = B )"),
            ("in0", "inss2", "", f"|- ( S i^i {BC} ) C_ {BC}"),
            ("in1", "a1i", "in0", f"|- ( ph -> ( S i^i {BC} ) C_ {BC} )"),
            ("ss", "eqsstrrd", "b2 in1"),
            ("r20", "ssralv", "",
             f"|- ( B C_ {BC} -> ( A. b e. {BC} E! h h e. {hom(HC_)} -> "
             f"A. b e. B E! h h e. {hom(HC_)} ) )"),
            ("r2", "sylc", "ss r1 r20"),
            ("dc0", "resscat", "",
             "|- ( ( C e. Cat /\\ S e. V ) -> ( C |`s S ) e. Cat )"),
            ("dc1", "syl2anc", "c s dc0"),
            ("dc", "eqeltrid", "d dc1"),
            ("hh0", "resshom", "d eH", f"|- ( S e. V -> {HC_} = {HD_} )"),
            ("hh", "syl", "s hh0"),
            ("o", "oveqd", "hh",
             f"|- ( ph -> {hom(HC_)} = {hom(HD_)} )"),
            ("e", "eleq2d", "o",
             f"|- ( ph -> ( h e. {hom(HC_)} <-> h e. {hom(HD_)} ) )"),
            ("eu", "eubidv", "e",
             f"|- ( ph -> ( E! h h e. {hom(HC_)} <-> "
             f"E! h h e. {hom(HD_)} ) )"),
            ("ra", "ralbidv", "eu",
             f"|- ( ph -> ( A. b e. B E! h h e. {hom(HC_)} <-> "
             f"A. b e. B E! h h e. {hom(HD_)} ) )"),
            ("r3", "mpbid", "r2 ra"),
            ("id", isk, "b eHD dc x",
             f"|- ( ph -> ( X e. ( {kind} ` D ) <-> "
             f"A. b e. B E! h h e. {hom(HD_)} ) )"),
            ("qed", "mpbird", "r3 id"),
        ],
    )


subcfullinito = initerm(True)
subcfulltermo = initerm(False)

ALL = [subcfullinito, subcfulltermo]
