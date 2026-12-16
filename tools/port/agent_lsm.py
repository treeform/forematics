"""Left and right cosets as subgroup sums with a singleton, from Mathlib."""
AUTHOR = "opus"
CBASIC = "Mathlib.GroupTheory.Coset.Basic"
SPW = "Mathlib.Algebra.Group.Subgroup.Pointwise"
SLAT = "Mathlib.Algebra.Group.Subgroup.Lattice"
HB = ("b", "|- B = ( Base ` G )")
HP = ("p", "|- .+ = ( +g ` G )")
HN = ("n", "|- N = ( invg ` G )")
HS = ("s", "|- .(+) = ( LSSum ` G )")
SG = "S e. ( SubGrp ` G )"
SM = "S e. ( SubMnd ` G )"
NS = "S e. ( NrmSGrp ` G )"
PG = "( +g ` G )"
IG = "( invg ` G )"
BG = "( Base ` G )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def inv(a):
    """Returns the inverse of an element."""
    return f"( N ` {a} )"


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    return [f"$d {b} {v} $." for b in bound for v in names]


VARS = ("B", "G", "S", "X", "Y", "N", ".+", ".(+)")
C = "( G e. Grp /\\ S C_ B /\\ X e. B )"
D = f"( {C} /\\ Y e. B )"
LC = "( { X } .(+) S )"
RC = "( S .(+) { X } )"


def head(coset, cond):
    """Returns the common first steps of the membership theorems."""
    return [
        ("g", "simp1", "", f"|- ( {C} -> G e. Grp )"),
        ("ss", "simp2", "", f"|- ( {C} -> S C_ B )"),
        ("x", "simp3", "", f"|- ( {C} -> X e. B )"),
        ("sx", "snssd", "x", f"|- ( {C} -> {{ X }} C_ B )"),
        ("mni", "grpmnd", "", "|- ( G e. Grp -> G e. Mnd )"),
        ("mn", "syl", "g mni"),
        ("li", "lsmssv", "b s",
         f"|- ( ( G e. Mnd /\\ {coset[1]} C_ B /\\ {coset[2]} C_ B ) -> "
         f"{coset[0]} C_ B )"),
        ("l", "syl3anc", f"mn {coset[3]} li"),
        ("yi", "ssel", "", f"|- ( {coset[0]} C_ B -> "
         f"( Y e. {coset[0]} -> Y e. B ) )"),
        ("yb", "syl", "l yi"),
        ("a1", "pm4.71rd", "yb",
         f"|- ( {C} -> ( Y e. {coset[0]} <-> "
         f"( Y e. B /\\ Y e. {coset[0]} ) ) )"),
        ("gd", "simpl1", "", f"|- ( {D} -> G e. Grp )"),
        ("ssd", "simpl2", "", f"|- ( {D} -> S C_ B )"),
        ("xd", "simpl3", "", f"|- ( {D} -> X e. B )"),
        ("yd", "simpr", "", f"|- ( {D} -> Y e. B )"),
        ("sxd", "snssd", "xd", f"|- ( {D} -> {{ X }} C_ B )"),
        ("nxi", "grpinvcl", "b n",
         f"|- ( ( G e. Grp /\\ X e. B ) -> {inv('X')} e. B )"),
        ("nx", "syl2anc", "gd xd nxi"),
        ("m1i", "lsmelvalx", "b p s",
         f"|- ( ( G e. Grp /\\ {coset[1]} C_ B /\\ {coset[2]} C_ B ) -> "
         f"( Y e. {coset[0]} <-> "
         f"E. y e. {coset[1]} E. z e. {coset[2]} Y = ( y .+ z ) ) )"),
        ("m1", "syl3anc", f"gd {coset[4]} m1i"),
    ]


def tail(coset, cond):
    """Returns the common last steps of the membership theorems."""
    return [
        ("m6", "3bitrd", "m1 m2 m5",
         f"|- ( {D} -> ( Y e. {coset[0]} <-> {cond} ) )"),
        ("a2", "pm5.32da", "m6"),
        ("qed", "bitrd", "a1 a2"),
    ]


NXY = f"( {inv('X')} .+ Y )"
E1 = f"( {D} /\\ z e. S )"
lsmsnel1 = dict(
    label="lsmsnel1", lean="mem__leftCoset__iff", module=CBASIC,
    text="Membership in the left coset of a subset of a group, written as "
    "the subgroup sum of a singleton and the subset.",
    dvlines=["$d y z $."] + dvs(("y", "z"), VARS),
    hyps=[HB, HP, HN, HS],
    concl=f"|- ( {C} -> ( Y e. {LC} <-> ( Y e. B /\\ {NXY} e. S ) ) )",
    steps=[
        *head((LC, "{ X }", "S", "sx ss", "sxd ssd"), f"{NXY} e. S"),
        ("q1", "oveq1", "", "|- ( y = X -> ( y .+ z ) = ( X .+ z ) )"),
        ("q2", "eqeq2d", "q1",
         "|- ( y = X -> ( Y = ( y .+ z ) <-> Y = ( X .+ z ) ) )"),
        ("q", "rexbidv", "q2",
         "|- ( y = X -> ( E. z e. S Y = ( y .+ z ) <-> "
         "E. z e. S Y = ( X .+ z ) ) )"),
        ("m2i", "rexsng", "q",
         "|- ( X e. B -> ( E. y e. { X } E. z e. S Y = ( y .+ z ) <-> "
         "E. z e. S Y = ( X .+ z ) ) )"),
        ("m2", "syl", "xd m2i"),
        ("ge", "adantr", "gd", f"|- ( {E1} -> G e. Grp )"),
        ("sse", "adantr", "ssd", f"|- ( {E1} -> S C_ B )"),
        ("xe", "adantr", "xd", f"|- ( {E1} -> X e. B )"),
        ("ze", "simpr", "", f"|- ( {E1} -> z e. S )"),
        ("zb", "sseldd", "sse ze", f"|- ( {E1} -> z e. B )"),
        ("nxyi", "grpcl", "b p",
         f"|- ( ( G e. Grp /\\ {inv('X')} e. B /\\ Y e. B ) -> {NXY} e. B )"),
        ("nxyd", "syl3anc", "gd nx yd nxyi"),
        ("nxye", "adantr", "nxyd", f"|- ( {E1} -> {NXY} e. B )"),
        ("ye", "adantr", "yd", f"|- ( {E1} -> Y e. B )"),
        ("f1i", "grplcan", "b p",
         f"|- ( ( G e. Grp /\\ ( z e. B /\\ {NXY} e. B /\\ X e. B ) ) -> "
         f"( ( X .+ z ) = ( X .+ {NXY} ) <-> z = {NXY} ) )"),
        ("f1", "syl13anc", "ge zb nxye xe f1i"),
        ("f2i", "grpasscan1", "b p n",
         f"|- ( ( G e. Grp /\\ X e. B /\\ Y e. B ) -> "
         f"( X .+ {NXY} ) = Y )"),
        ("f2", "syl3anc", "ge xe ye f2i"),
        ("f3", "eqeq2d", "f2",
         f"|- ( {E1} -> ( ( X .+ z ) = ( X .+ {NXY} ) <-> "
         f"( X .+ z ) = Y ) )"),
        ("f4", "bitr3d", "f3 f1"),
        ("f5", "eqcom", "", "|- ( Y = ( X .+ z ) <-> ( X .+ z ) = Y )"),
        ("f6", "bitrid", "f5 f4"),
        ("m3", "rexbidva", "f6",
         f"|- ( {D} -> ( E. z e. S Y = ( X .+ z ) <-> "
         f"E. z e. S z = {NXY} ) )"),
        ("m4", "risset", "", f"|- ( {NXY} e. S <-> E. z e. S z = {NXY} )"),
        ("m5", "bitr4di", "m3 m4"),
        *tail((LC,), f"{NXY} e. S"),
    ],
)

YNX = f"( Y .+ {inv('X')} )"
E2 = f"( {D} /\\ y e. S )"
lsmsnel2 = dict(
    label="lsmsnel2", lean="mem__rightCoset__iff", module=CBASIC,
    text="Membership in the right coset of a subset of a group, written as "
    "the subgroup sum of the subset and a singleton.",
    dvlines=["$d y z $."] + dvs(("y", "z"), VARS),
    hyps=[HB, HP, HN, HS],
    concl=f"|- ( {C} -> ( Y e. {RC} <-> ( Y e. B /\\ {YNX} e. S ) ) )",
    steps=[
        *head((RC, "S", "{ X }", "ss sx", "ssd sxd"), f"{YNX} e. S"),
        ("q1", "oveq2", "", "|- ( z = X -> ( y .+ z ) = ( y .+ X ) )"),
        ("q", "eqeq2d", "q1",
         "|- ( z = X -> ( Y = ( y .+ z ) <-> Y = ( y .+ X ) ) )"),
        ("r1i", "rexsng", "q",
         "|- ( X e. B -> ( E. z e. { X } Y = ( y .+ z ) <-> "
         "Y = ( y .+ X ) ) )"),
        ("ge", "adantr", "gd", f"|- ( {E2} -> G e. Grp )"),
        ("sse", "adantr", "ssd", f"|- ( {E2} -> S C_ B )"),
        ("xe", "adantr", "xd", f"|- ( {E2} -> X e. B )"),
        ("ye", "adantr", "yd", f"|- ( {E2} -> Y e. B )"),
        ("ys", "simpr", "", f"|- ( {E2} -> y e. S )"),
        ("yb2", "sseldd", "sse ys", f"|- ( {E2} -> y e. B )"),
        ("r1", "syl", "xe r1i"),
        ("ynxi", "grpcl", "b p",
         f"|- ( ( G e. Grp /\\ Y e. B /\\ {inv('X')} e. B ) -> {YNX} e. B )"),
        ("ynxd", "syl3anc", "gd yd nx ynxi"),
        ("ynxe", "adantr", "ynxd", f"|- ( {E2} -> {YNX} e. B )"),
        ("f1i", "grprcan", "b p",
         f"|- ( ( G e. Grp /\\ ( y e. B /\\ {YNX} e. B /\\ X e. B ) ) -> "
         f"( ( y .+ X ) = ( {YNX} .+ X ) <-> y = {YNX} ) )"),
        ("f1", "syl13anc", "ge yb2 ynxe xe f1i"),
        ("f2i", "grpasscan2", "b p n",
         f"|- ( ( G e. Grp /\\ Y e. B /\\ X e. B ) -> "
         f"( {YNX} .+ X ) = Y )"),
        ("f2", "syl3anc", "ge ye xe f2i"),
        ("f3", "eqeq2d", "f2",
         f"|- ( {E2} -> ( ( y .+ X ) = ( {YNX} .+ X ) <-> "
         f"( y .+ X ) = Y ) )"),
        ("f4", "bitr3d", "f3 f1"),
        ("f5", "eqcom", "", "|- ( Y = ( y .+ X ) <-> ( y .+ X ) = Y )"),
        ("f6", "bitrid", "f5 f4"),
        ("f7", "bitrd", "r1 f6"),
        ("m2", "rexbidva", "f7",
         f"|- ( {D} -> ( E. y e. S E. z e. {{ X }} Y = ( y .+ z ) <-> "
         f"E. y e. S y = {YNX} ) )"),
        ("m4", "risset", "", f"|- ( {YNX} e. S <-> E. y e. S y = {YNX} )"),
        ("m5", "bitr4di", "m2 m4",
         f"|- ( {D} -> ( E. y e. S E. z e. {{ X }} Y = ( y .+ z ) <-> "
         f"{YNX} e. S ) )"),
        ("m6", "bitrd", "m1 m5",
         f"|- ( {D} -> ( Y e. {RC} <-> {YNX} e. S ) )"),
        ("a2", "pm5.32da", "m6"),
        ("qed", "bitrd", "a1 a2"),
    ],
)

C2 = f"( {SM} /\\ X e. B )"


def own(label, lean, side, ub):
    """Packs the theorem that an element lies in its own coset."""
    coset = LC if side == 1 else RC
    hyp = (f"( {{ X }} C_ B /\\ {SM} )" if side == 1
           else f"( {SM} /\\ {{ X }} C_ B )")
    return dict(
        label=label, lean=lean, module=CBASIC,
        text=f"An element lies in its own {'left' if side == 1 else 'right'}"
        " coset of a submonoid.",
        hyps=[HB, HS],
        concl=f"|- ( {C2} -> X e. {coset} )",
        steps=[
            ("x", "simpr", "", f"|- ( {C2} -> X e. B )"),
            ("sm", "simpl", "", f"|- ( {C2} -> {SM} )"),
            ("sx", "snssd", "x", f"|- ( {C2} -> {{ X }} C_ B )"),
            ("ui", ub, "b s", f"|- ( {hyp} -> {{ X }} C_ {coset} )"),
            ("u", "syl2anc", "sx sm ui" if side == 1 else "sm sx ui"),
            ("xi", "snidg", "", "|- ( X e. B -> X e. { X } )"),
            ("xs", "syl", "x xi"),
            ("qed", "sseldd", "u xs"),
        ],
    )


lsmsnid1 = own("lsmsnid1", "mem__own__leftCoset", 1, "lsmub1x")
lsmsnid2 = own("lsmsnid2", "mem__own__rightCoset", 2, "lsmub2x")

C3E = "( S e. ( SubMnd ` G ) /\\ X e. B /\\ {} = S )"


def eqel(label, lean, side, idl):
    """Packs the theorem that a coset equal to the submonoid has its point."""
    coset = LC if side == 1 else RC
    ctx = C3E.format(coset)
    return dict(
        label=label, lean=lean, module=CBASIC,
        text="If the " + ("left" if side == 1 else "right") + " coset of a "
        "submonoid by an element is the submonoid itself, the element lies "
        f"in the submonoid.  Compare ~ {idl} .",
        hyps=[HB, HS],
        concl=f"|- ( {ctx} -> X e. S )",
        steps=[
            ("sm", "simp1", "", f"|- ( {ctx} -> {SM} )"),
            ("x", "simp2", "", f"|- ( {ctx} -> X e. B )"),
            ("e", "simp3", "", f"|- ( {ctx} -> {coset} = S )"),
            ("ii", idl, "b s", f"|- ( {C2} -> X e. {coset} )"),
            ("i", "syl2anc", "sm x ii"),
            ("qed", "eleqtrd", "i e"),
        ],
    )


lsmsneqel1 = eqel("lsmsneqel1", "mem__leftCoset__leftCoset", 1, "lsmsnid1")
lsmsneqel2 = eqel("lsmsneqel2", "mem__rightCoset__rightCoset", 2,
                  "lsmsnid2")

C4 = f"( {SG} /\\ X e. S )"
C4W = f"( {C4} /\\ w e. S )"
WNX = f"( w {PG} ( {IG} ` X ) )"
lsmsnsubg2 = dict(
    label="lsmsnsubg2", lean="rightCoset__mem__rightCoset", module=CBASIC,
    text="The right coset of a subgroup by one of its elements is the "
    "subgroup itself.",
    dvlines=dvs(("w",), ("G", "S", "X", ".(+)")),
    hyps=[HS],
    concl=f"|- ( {C4} -> {RC} = S )",
    steps=[
        eqid("b", BG),
        eqid("p", PG),
        eqid("n", IG),
        ("sg", "simpl", "", f"|- ( {C4} -> {SG} )"),
        ("xs", "simpr", "", f"|- ( {C4} -> X e. S )"),
        ("gi", "subgrcl", "", f"|- ( {SG} -> G e. Grp )"),
        ("g", "syl", "sg gi"),
        ("ssi", "subgss", "b", f"|- ( {SG} -> S C_ {BG} )"),
        ("ss", "syl", "sg ssi"),
        ("sx", "snssd", "xs", f"|- ( {C4} -> {{ X }} C_ S )"),
        ("l1i", "lsmless2x", "b s",
         f"|- ( ( ( G e. Grp /\\ S C_ {BG} /\\ S C_ {BG} ) /\\ "
         f"{{ X }} C_ S ) -> {RC} C_ ( S .(+) S ) )"),
        ("l1", "syl31anc", "g ss ss sx l1i"),
        ("l2i", "lsmidm", "s", f"|- ( {SG} -> ( S .(+) S ) = S )"),
        ("l2", "syl", "sg l2i"),
        ("le", "sseqtrd", "l1 l2"),
        ("sgw", "adantr", "sg", f"|- ( {C4W} -> {SG} )"),
        ("gw", "adantr", "g", f"|- ( {C4W} -> G e. Grp )"),
        ("ssw", "adantr", "ss", f"|- ( {C4W} -> S C_ {BG} )"),
        ("xsw", "adantr", "xs", f"|- ( {C4W} -> X e. S )"),
        ("ws", "simpr", "", f"|- ( {C4W} -> w e. S )"),
        ("wb", "sseldd", "ssw ws", f"|- ( {C4W} -> w e. {BG} )"),
        ("xb", "sseldd", "ssw xsw", f"|- ( {C4W} -> X e. {BG} )"),
        ("nxi", "subginvcl", "n",
         f"|- ( ( {SG} /\\ X e. S ) -> ( {IG} ` X ) e. S )"),
        ("nx", "syl2anc", "sgw xsw nxi"),
        ("ci", "subgcl", "p",
         f"|- ( ( {SG} /\\ w e. S /\\ ( {IG} ` X ) e. S ) -> {WNX} e. S )"),
        ("c", "syl3anc", "sgw ws nx ci"),
        ("j", "jca", "wb c",
         f"|- ( {C4W} -> ( w e. {BG} /\\ {WNX} e. S ) )"),
        ("ei", "lsmsnel2", "b p n s",
         f"|- ( ( G e. Grp /\\ S C_ {BG} /\\ X e. {BG} ) -> "
         f"( w e. {RC} <-> ( w e. {BG} /\\ {WNX} e. S ) ) )"),
        ("e", "syl3anc", "gw ssw xb ei"),
        ("wi", "mpbird", "j e"),
        ("we", "ex", "wi", f"|- ( {C4} -> ( w e. S -> w e. {RC} ) )"),
        ("ge", "ssrdv", "we", f"|- ( {C4} -> S C_ {RC} )"),
        ("qed", "eqssd", "le ge"),
    ],
)

C5 = f"( {SG} /\\ X e. B /\\ Y e. B )"
YC = "( { Y } .(+) S )"
YRC = "( S .(+) { Y } )"


def coseq(label, lean, side):
    """Packs the theorem characterizing equality of two cosets."""
    left = side == 1
    xc, yc = (LC, YC) if left else (RC, YRC)
    cond = NXY if left else YNX
    elx = "lsmsnel1" if left else "lsmsnel2"
    idl = "lsmsnid1" if left else "lsmsnid2"
    h1 = f"( {C5} /\\ {xc} = {yc} )"
    h2 = f"( {C5} /\\ {cond} e. S )"
    k = f"( {h2} /\\ w e. B )"

    def cos(a):
        """Returns the coset of an element."""
        return f"( {{ {a} }} .(+) S )" if left else f"( S .(+) {{ {a} }} )"

    if left:
        # ( N ` Y ) .+ X is the inverse of the condition.
        h = f"( {inv('Y')} .+ X )"
        hinv = [
            ("i1i", "grpinvadd", "b p n",
             f"|- ( ( G e. Grp /\\ {inv('X')} e. B /\\ Y e. B ) -> "
             f"{inv(cond)} = ( {inv('Y')} .+ {inv(inv('X'))} ) )"),
            ("i1", "syl3anc", "g2 nx2 y2 i1i"),
            ("i2i", "grpinvinv", "b n",
             f"|- ( ( G e. Grp /\\ X e. B ) -> {inv(inv('X'))} = X )"),
            ("i2", "syl2anc", "g2 x2 i2i"),
            ("i3", "oveq2d", "i2",
             f"|- ( {h2} -> ( {inv('Y')} .+ {inv(inv('X'))} ) = {h} )"),
        ]
        sumv = f"( {inv('X')} .+ w )"
        tot = f"( {h} .+ {sumv} )"
        final = f"( {inv('Y')} .+ w )"
        ass = [
            ("a1i", "grpass", "b p",
             f"|- ( ( G e. Grp /\\ ( {inv('Y')} e. B /\\ X e. B /\\ "
             f"{sumv} e. B ) ) -> {tot} = "
             f"( {inv('Y')} .+ ( X .+ {sumv} ) ) )"),
            ("a1", "syl13anc", "gk nyk xk svk a1i"),
            ("a2i", "grpasscan1", "b p n",
             f"|- ( ( G e. Grp /\\ X e. B /\\ w e. B ) -> "
             f"( X .+ {sumv} ) = w )"),
            ("a2", "syl3anc", "gk xk wk a2i"),
            ("a3", "oveq2d", "a2",
             f"|- ( {k} -> ( {inv('Y')} .+ ( X .+ {sumv} ) ) = {final} )"),
        ]
        sv = [
            ("svi", "grpcl", "b p",
             f"|- ( ( G e. Grp /\\ {inv('X')} e. B /\\ w e. B ) -> "
             f"{sumv} e. B )"),
            ("svk", "syl3anc", "gk nxk wk svi"),
        ]
        cb = ("cbi", "subgaddclb1", "b p",
              f"|- ( ( {SG} /\\ {h} e. S /\\ {sumv} e. B ) -> "
              f"( {tot} e. S <-> {sumv} e. S ) )")
        nyk = "nyk"
    else:
        # X .+ ( N ` Y ) is the inverse of the condition.
        h = f"( X .+ {inv('Y')} )"
        hinv = [
            ("i1i", "grpinvadd", "b p n",
             f"|- ( ( G e. Grp /\\ Y e. B /\\ {inv('X')} e. B ) -> "
             f"{inv(cond)} = ( {inv(inv('X'))} .+ {inv('Y')} ) )"),
            ("i1", "syl3anc", "g2 y2 nx2 i1i"),
            ("i2i", "grpinvinv", "b n",
             f"|- ( ( G e. Grp /\\ X e. B ) -> {inv(inv('X'))} = X )"),
            ("i2", "syl2anc", "g2 x2 i2i"),
            ("i3", "oveq1d", "i2",
             f"|- ( {h2} -> ( {inv(inv('X'))} .+ {inv('Y')} ) = {h} )"),
        ]
        sumv = f"( w .+ {inv('X')} )"
        tot = f"( {sumv} .+ {h} )"
        final = f"( w .+ {inv('Y')} )"
        ass = [
            ("a1i", "grpass", "b p",
             f"|- ( ( G e. Grp /\\ ( w e. B /\\ {inv('X')} e. B /\\ "
             f"{h} e. B ) ) -> {tot} = "
             f"( w .+ ( {inv('X')} .+ {h} ) ) )"),
            ("a1", "syl13anc", "gk wk nxk hbk a1i"),
            ("a2i", "grpinvmulcanl", "b p n",
             f"|- ( ( G e. Grp /\\ X e. B /\\ {inv('Y')} e. B ) -> "
             f"( {inv('X')} .+ {h} ) = {inv('Y')} )"),
            ("a2", "syl3anc", "gk xk nyk a2i"),
            ("a3", "oveq2d", "a2",
             f"|- ( {k} -> ( w .+ ( {inv('X')} .+ {h} ) ) = {final} )"),
        ]
        sv = [
            ("svi", "grpcl", "b p",
             f"|- ( ( G e. Grp /\\ w e. B /\\ {inv('X')} e. B ) -> "
             f"{sumv} e. B )"),
            ("svk", "syl3anc", "gk wk nxk svi"),
            ("hbi", "grpcl", "b p",
             f"|- ( ( G e. Grp /\\ X e. B /\\ {inv('Y')} e. B ) -> "
             f"{h} e. B )"),
            ("hbk", "syl3anc", "gk xk nyk hbi"),
        ]
        cb = ("cbi", "subgaddclb2", "b p",
              f"|- ( ( {SG} /\\ {h} e. S /\\ {sumv} e. B ) -> "
              f"( {tot} e. S <-> {sumv} e. S ) )")
        nyk = "nyk"
    return dict(
        label=label, lean=lean, module=CBASIC,
        text="Two " + ("left" if left else "right") + " cosets of a "
        "subgroup are equal iff the representatives differ by an element "
        "of the subgroup.",
        dvlines=dvs(("w",), VARS),
        hyps=[HB, HP, HN, HS],
        concl=f"|- ( {C5} -> ( {xc} = {yc} <-> {cond} e. S ) )",
        steps=[
            # The forward direction.
            ("s1", "simpl1", "", f"|- ( {h1} -> {SG} )"),
            ("x1", "simpl2", "", f"|- ( {h1} -> X e. B )"),
            ("y1", "simpl3", "", f"|- ( {h1} -> Y e. B )"),
            ("e1", "simpr", "", f"|- ( {h1} -> {xc} = {yc} )"),
            ("gi", "subgrcl", "", f"|- ( {SG} -> G e. Grp )"),
            ("ssi", "subgss", "b", f"|- ( {SG} -> S C_ B )"),
            ("g1", "syl", "s1 gi"),
            ("ss1", "syl", "s1 ssi"),
            ("smi", "subgsubm", "", f"|- ( {SG} -> {SM} )"),
            ("sm1", "syl", "s1 smi"),
            ("o1i", idl, "b s",
             f"|- ( ( {SM} /\\ Y e. B ) -> Y e. {yc} )"),
            ("o1", "syl2anc", "sm1 y1 o1i"),
            ("o2", "eleqtrrd", "o1 e1", f"|- ( {h1} -> Y e. {xc} )"),
            ("o3i", elx, "b p n s",
             f"|- ( ( G e. Grp /\\ S C_ B /\\ X e. B ) -> "
             f"( Y e. {xc} <-> ( Y e. B /\\ {cond} e. S ) ) )"),
            ("o3", "syl3anc", "g1 ss1 x1 o3i"),
            ("o4", "mpbid", "o2 o3"),
            ("d1", "simprd", "o4"),
            # The backward direction.
            ("s2", "simpl1", "", f"|- ( {h2} -> {SG} )"),
            ("x2", "simpl2", "", f"|- ( {h2} -> X e. B )"),
            ("y2", "simpl3", "", f"|- ( {h2} -> Y e. B )"),
            ("c2", "simpr", "", f"|- ( {h2} -> {cond} e. S )"),
            ("g2", "syl", "s2 gi"),
            ("ss2", "syl", "s2 ssi"),
            ("nxi", "grpinvcl", "b n",
             f"|- ( ( G e. Grp /\\ X e. B ) -> {inv('X')} e. B )"),
            ("nx2", "syl2anc", "g2 x2 nxi"),
            ("nyi", "grpinvcl", "b n",
             f"|- ( ( G e. Grp /\\ Y e. B ) -> {inv('Y')} e. B )"),
            ("ny2", "syl2anc", "g2 y2 nyi"),
            ("hc1i", "subginvcl", "n",
             f"|- ( ( {SG} /\\ {cond} e. S ) -> {inv(cond)} e. S )"),
            ("hc1", "syl2anc", "s2 c2 hc1i"),
            *hinv,
            ("i4", "eqtrd", "i1 i3", f"|- ( {h2} -> {inv(cond)} = {h} )"),
            ("hs", "eqeltrrd", "i4 hc1", f"|- ( {h2} -> {h} e. S )"),
            ("gk", "adantr", "g2", f"|- ( {k} -> G e. Grp )"),
            ("sk", "adantr", "s2", f"|- ( {k} -> {SG} )"),
            ("xk", "adantr", "x2", f"|- ( {k} -> X e. B )"),
            ("nxk", "adantr", "nx2", f"|- ( {k} -> {inv('X')} e. B )"),
            (nyk, "adantr", "ny2", f"|- ( {k} -> {inv('Y')} e. B )"),
            ("hk", "adantr", "hs", f"|- ( {k} -> {h} e. S )"),
            ("wk", "simpr", "", f"|- ( {k} -> w e. B )"),
            *sv,
            cb,
            ("cb", "syl3anc", "sk hk svk cbi"),
            *ass,
            ("a4", "eqtrd", "a1 a3"),
            ("a5", "eleq1d", "a4",
             f"|- ( {k} -> ( {tot} e. S <-> {final} e. S ) )"),
            ("mid", "bitr3d", "a5 cb"),
            ("mid2", "pm5.32da", "mid",
             f"|- ( {h2} -> ( ( w e. B /\\ {final} e. S ) <-> "
             f"( w e. B /\\ {sumv} e. S ) ) )"),
            ("ex1i", elx, "b p n s",
             f"|- ( ( G e. Grp /\\ S C_ B /\\ X e. B ) -> "
             f"( w e. {cos('X')} <-> ( w e. B /\\ {sumv} e. S ) ) )"),
            ("ex1", "syl3anc", "g2 ss2 x2 ex1i"),
            ("ey1i", elx, "b p n s",
             f"|- ( ( G e. Grp /\\ S C_ B /\\ Y e. B ) -> "
             f"( w e. {cos('Y')} <-> ( w e. B /\\ {final} e. S ) ) )"),
            ("ey1", "syl3anc", "g2 ss2 y2 ey1i"),
            ("all", "3bitr4d", "mid2 ey1 ex1"),
            ("eq", "eqrdv", "all", f"|- ( {h2} -> {yc} = {xc} )"),
            ("d2", "eqcomd", "eq"),
            ("qed", "impbida", "d1 d2"),
        ],
    )


lsmsneq1 = coseq("lsmsneq1", "leftCoset__eq__iff", 1)
lsmsneq2 = coseq("lsmsneq2", "rightCoset__eq__iff", 2)

C6 = f"( {NS} /\\ X e. B )"
C6W = f"( {C6} /\\ w e. B )"
lsmsncom = dict(
    label="lsmsncom", lean="eq__cosets__of__normal", module=CBASIC,
    text="The left and right cosets of a normal subgroup by an element "
    "are equal.",
    dvlines=dvs(("w",), ("B", "G", "S", "X", ".(+)")),
    hyps=[HB, HS],
    concl=f"|- ( {C6} -> {LC} = {RC} )",
    steps=[
        eqid("p", PG),
        eqid("n", IG),
        ("s0", "simpl", "", f"|- ( {C6} -> {NS} )"),
        ("x", "simpr", "", f"|- ( {C6} -> X e. B )"),
        ("sgi", "nsgsubg", "", f"|- ( {NS} -> {SG} )"),
        ("sg", "syl", "s0 sgi"),
        ("gi", "subgrcl", "", f"|- ( {SG} -> G e. Grp )"),
        ("g", "syl", "sg gi"),
        ("ssi", "subgss", "b", f"|- ( {SG} -> S C_ B )"),
        ("ss", "syl", "sg ssi"),
        ("nxi", "grpinvcl", "b n",
         f"|- ( ( G e. Grp /\\ X e. B ) -> ( {IG} ` X ) e. B )"),
        ("nx", "syl2anc", "g x nxi"),
        ("nw", "adantr", "s0", f"|- ( {C6W} -> {NS} )"),
        ("nxw", "adantr", "nx", f"|- ( {C6W} -> ( {IG} ` X ) e. B )"),
        ("w", "simpr", "", f"|- ( {C6W} -> w e. B )"),
        ("mi", "nsgbi", "b p",
         f"|- ( ( {NS} /\\ ( {IG} ` X ) e. B /\\ w e. B ) -> "
         f"( ( ( {IG} ` X ) {PG} w ) e. S <-> "
         f"( w {PG} ( {IG} ` X ) ) e. S ) )"),
        ("m", "syl3anc", "nw nxw w mi"),
        ("m2", "pm5.32da", "m",
         f"|- ( {C6} -> ( ( w e. B /\\ ( ( {IG} ` X ) {PG} w ) e. S ) <-> "
         f"( w e. B /\\ ( w {PG} ( {IG} ` X ) ) e. S ) ) )"),
        ("l1i", "lsmsnel1", "b p n s",
         f"|- ( ( G e. Grp /\\ S C_ B /\\ X e. B ) -> ( w e. {LC} <-> "
         f"( w e. B /\\ ( ( {IG} ` X ) {PG} w ) e. S ) ) )"),
        ("l1", "syl3anc", "g ss x l1i"),
        ("r1i", "lsmsnel2", "b p n s",
         f"|- ( ( G e. Grp /\\ S C_ B /\\ X e. B ) -> ( w e. {RC} <-> "
         f"( w e. B /\\ ( w {PG} ( {IG} ` X ) ) e. S ) ) )"),
        ("r1", "syl3anc", "g ss x r1i"),
        ("all", "3bitr4d", "m2 l1 r1"),
        ("qed", "eqrdv", "all"),
    ],
)

TU = "( T u. U )"
KTU = f"( K ` {TU} )"
C7 = "( T e. ( SubGrp ` G ) /\\ U e. ( SubGrp ` G ) )"
lsmssmrc = dict(
    label="lsmssmrc", lean="Subgroup.mul__mem__sup", module=SLAT,
    text="The subgroup sum of two subgroups is contained in the subgroup "
    "generated by their union.  Mathlib states this for single elements of "
    "the sum.",
    hyps=[("s", "|- .(+) = ( LSSum ` G )"),
          ("k", "|- K = ( mrCls ` ( SubGrp ` G ) )")],
    concl=f"|- ( {C7} -> ( T .(+) U ) C_ {KTU} )",
    steps=[
        eqid("b", BG),
        ("t", "simpl", "", f"|- ( {C7} -> T e. ( SubGrp ` G ) )"),
        ("u", "simpr", "", f"|- ( {C7} -> U e. ( SubGrp ` G ) )"),
        ("gi", "subgrcl", "", "|- ( T e. ( SubGrp ` G ) -> G e. Grp )"),
        ("g", "syl", "t gi"),
        ("ai", "subgacs", "b",
         f"|- ( G e. Grp -> ( SubGrp ` G ) e. ( ACS ` {BG} ) )"),
        ("a", "syl", "g ai"),
        ("mi", "acsmre", "",
         f"|- ( ( SubGrp ` G ) e. ( ACS ` {BG} ) -> "
         f"( SubGrp ` G ) e. ( Moore ` {BG} ) )"),
        ("m", "syl", "a mi"),
        ("tbi", "subgss", "b", f"|- ( T e. ( SubGrp ` G ) -> T C_ {BG} )"),
        ("tb", "syl", "t tbi"),
        ("ubi", "subgss", "b", f"|- ( U e. ( SubGrp ` G ) -> U C_ {BG} )"),
        ("ub", "syl", "u ubi"),
        ("un", "unssd", "tb ub"),
        ("kci", "mrccl", "k",
         f"|- ( ( ( SubGrp ` G ) e. ( Moore ` {BG} ) /\\ {TU} C_ {BG} ) -> "
         f"{KTU} e. ( SubGrp ` G ) )"),
        ("kc", "syl2anc", "m un kci"),
        ("kii", "mrcssid", "k",
         f"|- ( ( ( SubGrp ` G ) e. ( Moore ` {BG} ) /\\ {TU} C_ {BG} ) -> "
         f"{TU} C_ {KTU} )"),
        ("ki", "syl2anc", "m un kii"),
        ("u1", "ssun1", "", f"|- T C_ {TU}"),
        ("t1", "sstrid", "u1 ki"),
        ("u2", "ssun2", "", f"|- U C_ ( T u. U )"),
        ("t2", "sstrid", "u2 ki"),
        ("j", "jca", "t1 t2"),
        ("li", "lsmlub", "s",
         f"|- ( ( T e. ( SubGrp ` G ) /\\ U e. ( SubGrp ` G ) /\\ "
         f"{KTU} e. ( SubGrp ` G ) ) -> ( ( T C_ {KTU} /\\ U C_ {KTU} ) "
         f"<-> ( T .(+) U ) C_ {KTU} ) )"),
        ("l", "syl3anc", "t u kc li"),
        ("qed", "mpbid", "j l"),
    ],
)

C8 = "( U e. ( SubGrp ` G ) /\\ S C_ U /\\ T C_ U )"
lsmsssubg = dict(
    label="lsmsssubg", lean="Subgroup.mul__subset", module=SPW,
    text="The subgroup sum of two subsets of a subgroup is contained in the "
    "subgroup.  Compare ~ lsmlub .",
    hyps=[("s", "|- .(+) = ( LSSum ` G )")],
    concl=f"|- ( {C8} -> ( S .(+) T ) C_ U )",
    steps=[
        eqid("b", BG),
        ("u", "simp1", "", f"|- ( {C8} -> U e. ( SubGrp ` G ) )"),
        ("su", "simp2", "", f"|- ( {C8} -> S C_ U )"),
        ("tu", "simp3", "", f"|- ( {C8} -> T C_ U )"),
        ("gi", "subgrcl", "", "|- ( U e. ( SubGrp ` G ) -> G e. Grp )"),
        ("g", "syl", "u gi"),
        ("ubi", "subgss", "b", f"|- ( U e. ( SubGrp ` G ) -> U C_ {BG} )"),
        ("ub", "syl", "u ubi"),
        ("tb", "sstrd", "tu ub"),
        ("l1i", "lsmless1x", "b s",
         f"|- ( ( ( G e. Grp /\\ U C_ {BG} /\\ T C_ {BG} ) /\\ S C_ U ) -> "
         "( S .(+) T ) C_ ( U .(+) T ) )"),
        ("l1", "syl31anc", "g ub tb su l1i"),
        ("l2i", "lsmless2x", "b s",
         f"|- ( ( ( G e. Grp /\\ U C_ {BG} /\\ U C_ {BG} ) /\\ T C_ U ) -> "
         "( U .(+) T ) C_ ( U .(+) U ) )"),
        ("l2", "syl31anc", "g ub ub tu l2i"),
        ("l3i", "lsmidm", "s",
         "|- ( U e. ( SubGrp ` G ) -> ( U .(+) U ) = U )"),
        ("l3", "syl", "u l3i"),
        ("l4", "sstrd", "l1 l2"),
        ("qed", "sseqtrd", "l4 l3"),
    ],
)

ALL = [lsmsnel1, lsmsnel2, lsmsnid1, lsmsnid2, lsmsneqel1, lsmsneqel2,
       lsmsnsubg2, lsmsneq1, lsmsneq2, lsmsncom, lsmssmrc, lsmsssubg]
