"""Fourth round of ordered monoid and group facts: mixed strict forms."""
AUTHOR = "opus"
MMON = "Mathlib.Algebra.Order.Monoid.Unbundled.Basic"
MGRP = "Mathlib.Algebra.Order.Group.Unbundled.Basic"

MB = "|- B = ( Base ` M )"
ML = "|- .<_ = ( le ` M )"
MS = "|- .< = ( lt ` M )"
MP = "|- .+ = ( +g ` M )"
MZ = "|- .0. = ( 0g ` M )"
MM = "|- ( ph -> M e. oMnd )"
MX = "|- ( ph -> X e. B )"
MY = "|- ( ph -> Y e. B )"
MW = "|- ( ph -> Z e. B )"

GB = "|- B = ( Base ` G )"
GL = "|- .<_ = ( le ` G )"
GS = "|- .< = ( lt ` G )"
GP = "|- .+ = ( +g ` G )"
GM = "|- .- = ( -g ` G )"
GI = "|- I = ( invg ` G )"
GZ = "|- .0. = ( 0g ` G )"
NAMES = {"b": GB, "l": GL, "s": GS, "p": GP, "m": GM, "i": GI, "z": GZ}
OG = "( G e. oGrp /\\ ( oppG ` G ) e. oGrp )"
AO2 = f"( {OG} /\\ X e. B /\\ Y e. B )"
AO3 = f"( {OG} /\\ ( X e. B /\\ Y e. B /\\ Z e. B ) )"
AO4 = f"( {OG} /\\ ( X e. B /\\ Y e. B ) /\\ ( Z e. B /\\ W e. B ) )"


def mthm(label, lean, text, hyps, concl, steps, lt=False):
    """Packs one deduction form right ordered monoid theorem."""
    base = [("b", MB), ("l", ML)] + ([("s", MS)] if lt else [])
    base += [("p", MP), ("z", MZ), ("m", MM)]
    return dict(
        label=label, lean=lean, module=MMON, text=text,
        hyps=base + hyps, concl=f"|- ( ph -> {concl} )", steps=steps,
    )


def mstart():
    """Returns steps giving the monoid, its identity and its poset."""
    return [
        ("omm", "omndmnd", "", "|- ( M e. oMnd -> M e. Mnd )"),
        ("mn", "syl", "m omm"),
        ("zi", "mndidcl", "b z", "|- ( M e. Mnd -> .0. e. B )"),
        ("zb", "syl", "mn zi"),
        ("omt", "omndtos", "", "|- ( M e. oMnd -> M e. Toset )"),
        ("mt", "syl", "m omt"),
        ("tpi", "tospos", "", "|- ( M e. Toset -> M e. Poset )"),
        ("po", "syl", "mt tpi"),
    ]


def mcl(name, a, b, fa, fb):
    """Returns closure steps of a monoid sum."""
    return [
        (name + "i", "mndcl", "b p", f"|- ( ( M e. Mnd /\\ {a} e. B /\\ "
         f"{b} e. B ) -> ( {a} .+ {b} ) e. B )"),
        (name, "syl3anc", f"mn {fa} {fb} {name}i"),
    ]


def trans(name, ref, hyps, k, r1, r2, a, b, c, fa, fb, fc):
    """Returns a mixed transitivity step a r1 b , b r2 c => a r c."""
    r = ".<_" if r1 == r2 == ".<_" else ".<"
    return [
        (name + "i", ref, hyps, f"|- ( ( {k} e. Poset /\\ ( {a} e. B /\\ "
         f"{b} e. B /\\ {c} e. B ) ) -> ( ( {a} {r1} {b} /\\ {b} {r2} {c} "
         f") -> {a} {r} {c} ) )"),
        (name, "syl13anc", f"po {fa} {fb} {fc} {name}i"),
    ]


def trref(r1, r2):
    """Returns the poset transitivity theorem for two relations."""
    return {(".<_", ".<_"): "postr", (".<", ".<_"): "pltletr",
            (".<_", ".<"): "plelttr", (".<", ".<"): "plttr"}[(r1, r2)]


def mtr(name, r1, r2, a, b, c, fa, fb, fc):
    """Returns a transitivity step in a monoid poset."""
    hy = "b l" if (r1, r2) == (".<_", ".<_") else "b l s"
    return trans(name, trref(r1, r2), hy, "M", r1, r2, a, b, c, fa, fb, fc)


def gtr(name, r1, r2, a, b, c, fa, fb, fc):
    """Returns a transitivity step in a group poset."""
    hy = {(".<", ".<"): "b s", (".<_", ".<_"): "b l"}.get((r1, r2), "b l s")
    return trans(name, trref(r1, r2), hy, "G", r1, r2, a, b, c, fa, fb, fc)


XYZ = [("x", MX), ("y", MY), ("w", MW)]

omndltadd2 = mthm(
    "omndltadd2", "lt__mul__of__one__le__of__lt",
    "In a right ordered monoid, an element strictly below ` Z ` is "
    "strictly below ` Z ` plus a nonnegative element on the left.  "
    "Compare ~ omndleadd2 .",
    XYZ + [("h", "|- ( ph -> .0. .<_ X )"), ("k", "|- ( ph -> Y .< Z )")],
    "Y .< ( X .+ Z )",
    mstart() + mcl("xz", "X", "Z", "x", "w") + [
        ("a", "omndleadd", "b l p z m w x h",
         "|- ( ph -> Z .<_ ( X .+ Z ) )"),
    ] + mtr("tr", ".<", ".<_", "Y", "Z", "( X .+ Z )", "y", "w", "xz") + [
        ("qed", "mp2and", "k a tr"),
    ],
    lt=True,
)

omndaddlt2 = mthm(
    "omndaddlt2", "mul__lt__of__le__one__of__lt",
    "In a right ordered monoid, adding a nonpositive element on the left "
    "of an element strictly below ` Z ` stays strictly below ` Z ` .  "
    "Compare ~ omndaddle2 .",
    XYZ + [("h", "|- ( ph -> X .<_ .0. )"), ("k", "|- ( ph -> Y .< Z )")],
    "( X .+ Y ) .< Z",
    mstart() + mcl("xy", "X", "Y", "x", "y") + [
        ("a", "omndaddle", "b l p z m y x h",
         "|- ( ph -> ( X .+ Y ) .<_ Y )"),
    ] + mtr("tr", ".<_", ".<", "( X .+ Y )", "Y", "Z", "xy", "y", "w") + [
        ("qed", "mp2and", "a k tr"),
    ],
    lt=True,
)


def gthm(label, lean, module, text, hyps, ante, concl, steps):
    """Packs one closed ordered group theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(c, NAMES[c]) for c in hyps],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )


def dthm(label, lean, module, text, hyps, extra, concl, steps):
    """Packs one deduction form ordered group theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(c, NAMES[c]) for c in hyps] + extra,
        concl=f"|- ( ph -> {concl} )", steps=steps,
    )


def grp():
    """Returns steps giving G e. Grp from the step g."""
    return [
        ("ogg", "ogrpgrp", "", "|- ( G e. oGrp -> G e. Grp )"),
        ("gr", "syl", "g ogg"),
    ]


def tos():
    """Returns steps giving the monoid and poset of G from the step g."""
    return [
        ("io", "isogrp", "",
         "|- ( G e. oGrp <-> ( G e. Grp /\\ G e. oMnd ) )"),
        ("om", "simprbi", "io"),
        ("mo", "syl", "g om"),
        ("ot", "omndtos", "", "|- ( G e. oMnd -> G e. Toset )"),
        ("t", "syl", "mo ot"),
        ("tpi", "tospos", "", "|- ( G e. Toset -> G e. Poset )"),
        ("po", "syl", "t tpi"),
    ]


def gzero():
    """Returns steps giving .0. e. B ."""
    return [
        ("zi", "grpidcl", "b z", "|- ( G e. Grp -> .0. e. B )"),
        ("zb", "syl", "gr zi"),
    ]


def inv(name, a, fa):
    """Returns closure steps of an inverse."""
    return [
        (name + "i", "grpinvcl", "b i",
         f"|- ( ( G e. Grp /\\ {a} e. B ) -> ( I ` {a} ) e. B )"),
        (name, "syl2anc", f"gr {fa} {name}i"),
    ]


def pcl(name, a, b, fa, fb):
    """Returns closure steps of a group sum."""
    return [
        (name + "i", "grpcl", "b p", f"|- ( ( G e. Grp /\\ {a} e. B /\\ "
         f"{b} e. B ) -> ( {a} .+ {b} ) e. B )"),
        (name, "syl3anc", f"gr {fa} {fb} {name}i"),
    ]


GXYZ = [("g", "|- ( ph -> G e. oGrp )"), ("x", "|- ( ph -> X e. B )"),
        ("y", "|- ( ph -> Y e. B )"), ("w", "|- ( ph -> Z e. B )")]

ogrpltaddle2 = dthm(
    "ogrpltaddle2", "lt__mul__of__one__lt__of__le", MMON,
    "In a right ordered group, an element below ` Z ` is strictly below "
    "` Z ` plus a positive element on the left.  Compare ~ ogrpltadd2 .",
    "blspz", GXYZ + [("h", "|- ( ph -> .0. .< X )"),
                     ("k", "|- ( ph -> Y .<_ Z )")],
    "Y .< ( X .+ Z )",
    grp() + tos() + gzero() + pcl("xz", "X", "Z", "x", "w") + [
        ("li", "grplid", "b p z",
         "|- ( ( G e. Grp /\\ Z e. B ) -> ( .0. .+ Z ) = Z )"),
        ("ll", "syl2anc", "gr w li"),
        ("ai", "ogrpaddlt", "b s p", "|- ( ( G e. oGrp /\\ ( .0. e. B /\\ "
         "X e. B /\\ Z e. B ) /\\ .0. .< X ) -> ( .0. .+ Z ) .< "
         "( X .+ Z ) )"),
        ("a", "syl131anc", "g zb x w h ai"),
        ("c", "eqbrtrrd", "ll a"),
    ] + gtr("tr", ".<_", ".<", "Y", "Z", "( X .+ Z )", "y", "w", "xz") + [
        ("qed", "mp2and", "k c tr"),
    ],
)

ogrpaddltle2 = dthm(
    "ogrpaddltle2", "mul__lt__of__lt__one__of__le", MMON,
    "In a right ordered group, adding a negative element on the left of "
    "an element below ` Z ` gives an element strictly below ` Z ` .  "
    "Compare ~ ogrpaddlt2 .",
    "blspz", GXYZ + [("h", "|- ( ph -> X .< .0. )"),
                     ("k", "|- ( ph -> Y .<_ Z )")],
    "( X .+ Y ) .< Z",
    grp() + tos() + gzero() + pcl("xy", "X", "Y", "x", "y") + [
        ("li", "grplid", "b p z",
         "|- ( ( G e. Grp /\\ Y e. B ) -> ( .0. .+ Y ) = Y )"),
        ("ll", "syl2anc", "gr y li"),
        ("ai", "ogrpaddlt", "b s p", "|- ( ( G e. oGrp /\\ ( X e. B /\\ "
         ".0. e. B /\\ Y e. B ) /\\ X .< .0. ) -> ( X .+ Y ) .< "
         "( .0. .+ Y ) )"),
        ("a", "syl131anc", "g x zb y h ai"),
        ("c", "breqtrd", "a ll"),
    ] + gtr("tr", ".<", ".<_", "( X .+ Y )", "Y", "Z", "xy", "y", "w") + [
        ("qed", "mp2and", "c k tr"),
    ],
)


def opp(s, label, lean, text, ref, hyp, keep, concl, sum_):
    """Derives a left form from the right form ` ref ` in the opposite.

    ` s ` is the structure letter, ` hyp ` the strict hypothesis to convert,
    ` keep ` the other one, and ` sum_ ` the pair summed in the opposite."""
    o = f"( oppG ` {s} )"
    ol, op = f"( lt ` {o} )", f"( +g ` {o} )"
    a, b = sum_
    kind = "oMnd" if s == "M" else "oGrp"
    hb = [("b", f"|- B = ( Base ` {s} )"), ("l", f"|- .<_ = ( le ` {s} )"),
          ("s", f"|- .< = ( lt ` {s} )"), ("p", f"|- .+ = ( +g ` {s} )"),
          ("z", f"|- .0. = ( 0g ` {s} )"),
          ("v", f"|- ( ph -> {s} e. V )"),
          ("o", f"|- ( ph -> {o} e. {kind} )"),
          ("x", "|- ( ph -> X e. B )"), ("y", "|- ( ph -> Y e. B )"),
          ("w", "|- ( ph -> Z e. B )")] + sorted([hyp, keep])
    hl, hr = hyp[1][len("|- ( ph -> "):-2].split(" .< ")
    oh = f"{hl} {ol} {hr}"
    lhs, rhs = concl.split(" .< ")
    osum = f"( {a} {op} {b} )"
    oc = f"{lhs} {ol} {osum}" if lhs in "XYZ" else f"{osum} {ol} {rhs}"
    hn = hyp[0]
    args = "ob ol os op oz o x y w"
    args += f" {hn}2 {keep[0]}" if hn == "h" else f" h {hn}2"
    return dict(
        label=label, lean=lean, module=MMON, text=text, hyps=hb,
        concl=f"|- ( ph -> {concl} )",
        steps=[
            ("oe", "eqid", "", f"|- {o} = {o}"),
            ("ob", "oppgbas", "oe b", f"|- B = ( Base ` {o} )"),
            ("ol", "oppgle", "oe l", f"|- .<_ = ( le ` {o} )"),
            ("oz", "oppgid", "oe z", f"|- .0. = ( 0g ` {o} )"),
            ("op", "eqid", "", f"|- {op} = {op}"),
            ("os", "eqid", "", f"|- {ol} = {ol}"),
            ("lti", "oppglt", "oe s", f"|- ( {s} e. V -> .< = {ol} )"),
            ("lt", "syl", "v lti"),
            (hn + "b", "breqd", "lt",
             f"|- ( ph -> ( {hl} .< {hr} <-> {oh} ) )"),
            (hn + "2", "mpbid", f"{hn} {hn}b"),
            ("a", ref, args, f"|- ( ph -> {oc} )"),
            ("e", "oppgplus", "p oe op", f"|- {osum} = ( {b} .+ {a} )"),
            ("a2", "breqtrdi" if lhs in "XYZ" else "eqbrtrrid", "a e"
             if lhs in "XYZ" else "e a",
             f"|- ( ph -> {concl.replace(' .< ', f' {ol} ')} )"),
            ("cb", "breqd", "lt",
             f"|- ( ph -> ( {concl} <-> "
             f"{concl.replace(' .< ', f' {ol} ')} ) )"),
            ("qed", "mpbird", "a2 cb"),
        ],
    )


omndltadd2r = opp(
    "M", "omndltadd2r", "lt__mul__of__lt__of__one__le",
    "In a left ordered monoid, an element strictly below ` Z ` is "
    "strictly below ` Z ` plus a nonnegative element on the right.  "
    "Compare ~ omndltadd2 .",
    "omndltadd2", ("k", "|- ( ph -> Y .< Z )"),
    ("h", "|- ( ph -> .0. .<_ X )"), "Y .< ( Z .+ X )", ("X", "Z"),
)

omndaddlt2r = opp(
    "M", "omndaddlt2r", "mul__lt__of__lt__of__le__one",
    "In a left ordered monoid, adding a nonpositive element on the right "
    "of an element strictly below ` Z ` stays strictly below ` Z ` .  "
    "Compare ~ omndaddlt2 .",
    "omndaddlt2", ("k", "|- ( ph -> Y .< Z )"),
    ("h", "|- ( ph -> X .<_ .0. )"), "( Y .+ X ) .< Z", ("X", "Y"),
)

ogrpltaddle2r = opp(
    "G", "ogrpltaddle2r", "lt__mul__of__le__of__one__lt",
    "In a left ordered group, an element below ` Z ` is strictly below "
    "` Z ` plus a positive element on the right.  Compare "
    "~ ogrpltaddle2 .",
    "ogrpltaddle2", ("h", "|- ( ph -> .0. .< X )"),
    ("k", "|- ( ph -> Y .<_ Z )"), "Y .< ( Z .+ X )", ("X", "Z"),
)

ogrpaddltle2r = opp(
    "G", "ogrpaddltle2r", "mul__lt__of__le__of__lt__one",
    "In a left ordered group, adding a negative element on the right of "
    "an element below ` Z ` gives an element strictly below ` Z ` .  "
    "Compare ~ ogrpaddltle2 .",
    "ogrpaddltle2", ("h", "|- ( ph -> X .< .0. )"),
    ("k", "|- ( ph -> Y .<_ Z )"), "( Y .+ X ) .< Z", ("X", "Y"),
)

G2 = [("g", "|- ( ph -> G e. oGrp )"),
      ("o", "|- ( ph -> ( oppG ` G ) e. oGrp )"),
      ("x", "|- ( ph -> X e. B )"), ("y", "|- ( ph -> Y e. B )"),
      ("z", "|- ( ph -> Z e. B )"), ("w", "|- ( ph -> W e. B )")]
XZ, YW = "( X .+ Z )", "( Y .+ W )"


def add2(label, lean, text, r1, r2):
    """Builds ( X + Z ) < ( Y + W ) from X r1 Y and Z r2 W."""
    steps = grp() + tos() + pcl("xz", "X", "Z", "x", "z") + pcl(
        "yw", "Y", "W", "y", "w")
    if r2 == ".<":
        mid, fm = "( Y .+ Z )", "yz"
        steps += pcl("yz", "Y", "Z", "y", "z")
        if r1 == ".<_":
            steps += [
                ("ai", "omndadd", "b l p", "|- ( ( G e. oMnd /\\ ( X e. B "
                 "/\\ Y e. B /\\ Z e. B ) /\\ X .<_ Y ) -> ( X .+ Z ) .<_ "
                 "( Y .+ Z ) )"),
                ("a", "syl131anc", "mo x y z h ai"),
            ]
        else:
            steps += [
                ("ai", "ogrpaddlt", "b s p", "|- ( ( G e. oGrp /\\ ( X e. B "
                 "/\\ Y e. B /\\ Z e. B ) /\\ X .< Y ) -> ( X .+ Z ) .< "
                 "( Y .+ Z ) )"),
                ("a", "syl131anc", "g x y z h ai"),
            ]
        steps += [("c", "ogrpaddltrd", "b s p g o z w y k",
                   f"|- ( ph -> {mid} .< {YW} )")]
        rr = (r1, ".<")
    else:
        mid, fm = "( X .+ W )", "xw"
        steps += pcl("xw", "X", "W", "x", "w") + [
            ("ab", "ogrpaddlerbid", "b l p o z w x",
             f"|- ( ph -> ( Z .<_ W <-> {XZ} .<_ {mid} ) )"),
            ("a", "mpbid", "k ab"),
            ("ci", "ogrpaddlt", "b s p", "|- ( ( G e. oGrp /\\ ( X e. B "
             "/\\ Y e. B /\\ W e. B ) /\\ X .< Y ) -> ( X .+ W ) .< "
             "( Y .+ W ) )"),
            ("c", "syl131anc", "g x y w h ci"),
        ]
        rr = (".<_", ".<")
    steps += gtr("tr", rr[0], rr[1], XZ, mid, YW, "xz", fm, "yw") + [
        ("qed", "mp2and", "a c tr"),
    ]
    hyps = "blsp" if (r1, r2) != (".<", ".<") else "bsp"
    return dthm(
        label, lean, MMON, text, hyps,
        G2 + [("h", f"|- ( ph -> X {r1} Y )"),
              ("k", f"|- ( ph -> Z {r2} W )")],
        f"{XZ} .< {YW}", steps,
    )


ogrpadd2lt = add2(
    "ogrpadd2lt", "mul__lt__mul__of__lt__of__lt",
    "In a left and right ordered group, the sum of two strict "
    "inequalities is strict.  Compare ~ omndadd2rd .",
    ".<", ".<",
)

ogrpadd2lelt = add2(
    "ogrpadd2lelt", "mul__lt__mul__of__le__of__lt",
    "In a left and right ordered group, the sum of an inequality and a "
    "strict inequality is strict.  Compare ~ ogrpadd2lt .",
    ".<_", ".<",
)

ogrpadd2ltle = add2(
    "ogrpadd2ltle", "mul__lt__mul__of__lt__of__le",
    "In a left and right ordered group, the sum of a strict inequality "
    "and an inequality is strict.  Compare ~ ogrpadd2lt .",
    ".<", ".<_",
)

MXY = [("x", MX), ("y", MY)]
C1 = "( ph /\\ ( X .+ Y ) = .0. )"
C2 = "( ph /\\ ( X = .0. /\\ Y = .0. ) )"


def asym(name, a, b, fa, fb):
    """Returns the antisymmetry step of a monoid poset."""
    return [
        (name + "i", "posasymb", "b l", f"|- ( ( M e. Poset /\\ {a} e. B "
         f"/\\ {b} e. B ) -> ( ( {a} .<_ {b} /\\ {b} .<_ {a} ) <-> {a} = "
         f"{b} ) )"),
        (name, "syl3anc", f"po {fa} {fb} {name}i"),
    ]


omndaddeq0 = mthm(
    "omndaddeq0", "mul__eq__one__iff__of__one__le",
    "In a right ordered monoid, a sum of two nonnegative elements is zero "
    "iff both elements are zero.",
    MXY + [("h", "|- ( ph -> .0. .<_ X )"), ("k", "|- ( ph -> .0. .<_ Y )")],
    "( ( X .+ Y ) = .0. <-> ( X = .0. /\\ Y = .0. ) )",
    mstart() + asym("as", "Y", ".0.", "y", "zb") + [
        ("a", "omndleadd", "b l p z m y x h",
         "|- ( ph -> Y .<_ ( X .+ Y ) )"),
        ("a1", "adantr", "a", f"|- ( {C1} -> Y .<_ ( X .+ Y ) )"),
        ("e", "simpr", "", f"|- ( {C1} -> ( X .+ Y ) = .0. )"),
        ("a2", "breqtrd", "a1 e"),
        ("k1", "adantr", "k", f"|- ( {C1} -> .0. .<_ Y )"),
        ("as1", "adantr", "as", f"|- ( {C1} -> ( ( Y .<_ .0. /\\ .0. .<_ "
         "Y ) <-> Y = .0. ) )"),
        ("y0", "mpbi2and", "a2 k1 as1"),
        ("ri", "mndrid", "b p z",
         "|- ( ( M e. Mnd /\\ X e. B ) -> ( X .+ .0. ) = X )"),
        ("r", "syl2anc", "mn x ri"),
        ("r1", "adantr", "r", f"|- ( {C1} -> ( X .+ .0. ) = X )"),
        ("o2", "oveq2d", "y0", f"|- ( {C1} -> ( X .+ Y ) = ( X .+ .0. ) )"),
        ("e2", "eqtr3d", "o2 e"),
        ("x0", "eqtr3d", "r1 e2"),
        ("f", "jca", "x0 y0"),
        ("fw", "ex", "f"),
        ("d1", "simprl", "", f"|- ( {C2} -> X = .0. )"),
        ("d2", "simprr", "", f"|- ( {C2} -> Y = .0. )"),
        ("d3", "oveq12d", "d1 d2",
         f"|- ( {C2} -> ( X .+ Y ) = ( .0. .+ .0. ) )"),
        ("li", "mndlid", "b p z",
         "|- ( ( M e. Mnd /\\ .0. e. B ) -> ( .0. .+ .0. ) = .0. )"),
        ("ll", "syl2anc", "mn zb li"),
        ("l1", "adantr", "ll", f"|- ( {C2} -> ( .0. .+ .0. ) = .0. )"),
        ("d4", "eqtrd", "d3 l1"),
        ("bw", "ex", "d4"),
        ("qed", "impbid", "fw bw"),
    ],
)

omndeq0addge0 = mthm(
    "omndeq0addge0", "eq__zero__of__add__nonneg__right",
    "In a right ordered monoid, if two nonpositive elements have a "
    "nonnegative sum, the right one is zero.",
    MXY + [("h", "|- ( ph -> X .<_ .0. )"), ("k", "|- ( ph -> Y .<_ .0. )"),
           ("j", "|- ( ph -> .0. .<_ ( X .+ Y ) )")],
    "Y = .0.",
    mstart() + mcl("xy", "X", "Y", "x", "y") + asym(
        "as", "Y", ".0.", "y", "zb") + [
        ("a", "omndaddle", "b l p z m y x h",
         "|- ( ph -> ( X .+ Y ) .<_ Y )"),
    ] + mtr("tr", ".<_", ".<_", ".0.", "( X .+ Y )", "Y", "zb", "xy",
            "y") + [
        ("c", "mp2and", "j a tr"),
        ("qed", "mpbi2and", "k c as"),
    ],
)

omndeq0addle0 = mthm(
    "omndeq0addle0", "eq__one__of__mul__le__one__right",
    "In a right ordered monoid, if two nonnegative elements have a "
    "nonpositive sum, the right one is zero.",
    MXY + [("h", "|- ( ph -> .0. .<_ X )"), ("k", "|- ( ph -> .0. .<_ Y )"),
           ("j", "|- ( ph -> ( X .+ Y ) .<_ .0. )")],
    "Y = .0.",
    mstart() + mcl("xy", "X", "Y", "x", "y") + asym(
        "as", "Y", ".0.", "y", "zb") + [
        ("a", "omndleadd", "b l p z m y x h",
         "|- ( ph -> Y .<_ ( X .+ Y ) )"),
    ] + mtr("tr", ".<_", ".<_", "Y", "( X .+ Y )", ".0.", "y", "xy",
            "zb") + [
        ("c", "mp2and", "a j tr"),
        ("qed", "mpbi2and", "c k as"),
    ],
)


def cancel(label, lean, text, rel, inner):
    """Builds the drop-a-summand transitivity lemmas of a right monoid."""
    lt = rel == ".<"
    if inner:
        h = f"|- ( ph -> X {rel} ( Y .+ Z ) )"
        k = "|- ( ph -> Y .<_ .0. )"
        concl = f"X {rel} Z"
        steps = mcl("yz", "Y", "Z", "y", "w") + [
            ("a", "omndaddle", "b l p z m w y k",
             "|- ( ph -> ( Y .+ Z ) .<_ Z )"),
        ] + mtr("tr", rel, ".<_", "X", "( Y .+ Z )", "Z", "x", "yz", "w") + [
            ("qed", "mp2and", "h a tr"),
        ]
    else:
        h = f"|- ( ph -> ( X .+ Y ) {rel} Z )"
        k = "|- ( ph -> .0. .<_ X )"
        concl = f"Y {rel} Z"
        steps = mcl("xy", "X", "Y", "x", "y") + [
            ("a", "omndleadd", "b l p z m y x k",
             "|- ( ph -> Y .<_ ( X .+ Y ) )"),
        ] + mtr("tr", ".<_", rel, "Y", "( X .+ Y )", "Z", "y", "xy", "w") + [
            ("qed", "mp2and", "a h tr"),
        ]
    return mthm(label, lean, text, XYZ + [("h", h), ("k", k)], concl,
                mstart() + steps, lt=lt)


omndaddlele = cancel(
    "omndaddlele", "le__of__mul__le__of__one__le__right",
    "In a right ordered monoid, if a sum with a nonnegative left summand "
    "is below ` Z ` , then so is the right summand.",
    ".<_", False,
)

omndaddltle = cancel(
    "omndaddltle", "lt__of__mul__lt__of__one__le__right",
    "In a right ordered monoid, if a sum with a nonnegative left summand "
    "is strictly below ` Z ` , then so is the right summand.",
    ".<", False,
)

omndleaddle = cancel(
    "omndleaddle", "le__of__le__mul__of__le__one__right",
    "In a right ordered monoid, if ` X ` is below a sum with a "
    "nonpositive left summand, then it is below the right summand.",
    ".<_", True,
)

omndltaddle = cancel(
    "omndltaddle", "lt__of__lt__mul__of__le__one__right",
    "In a right ordered monoid, if ` X ` is strictly below a sum with a "
    "nonpositive left summand, then it is strictly below the right "
    "summand.",
    ".<", True,
)


def starto2():
    """Returns the steps splitting the two-sided antecedent with X , Y."""
    return [
        ("g", "simp1l", "", f"|- ( {AO2} -> G e. oGrp )"),
        ("o", "simp1r", "", f"|- ( {AO2} -> ( oppG ` G ) e. oGrp )"),
        ("x", "simp2", "", f"|- ( {AO2} -> X e. B )"),
        ("y", "simp3", "", f"|- ( {AO2} -> Y e. B )"),
    ] + grp()


def leftbi(rel, a, b, c, fa, fb, fc, ante):
    """Returns the step a of ( a rel b <-> ( c + a ) rel ( c + b ) )."""
    stmt = (f"|- ( {ante} -> ( {a} {rel} {b} <-> ( {c} .+ {a} ) {rel} "
            f"( {c} .+ {b} ) ) )")
    if rel == ".<_":
        return [("a", "ogrpaddlerbid", f"b l p o {fa} {fb} {fc}", stmt)]
    return [("a", "ogrpaddltrbid", f"b s p g o {fa} {fb} {fc}", stmt)]


def invsign(label, lean, text, rel, hyps, pos):
    """Builds 0 rel ( ( I ` Y ) + X ) or ( ( I ` X ) + Y ) rel 0 vs Y rel X."""
    if pos:
        iv, fi, v = "( I ` Y )", "iy", "Y"
        concl = f"( .0. {rel} ( {iv} .+ X ) <-> Y {rel} X )"
        brq = ("breq1d", f"|- ( {AO2} -> ( ( {iv} .+ Y ) {rel} ( {iv} .+ "
               f"X ) <-> .0. {rel} ( {iv} .+ X ) ) )")
        sides = ("Y", "X", "y", "x")
    else:
        iv, fi, v = "( I ` X )", "ix", "X"
        concl = f"( ( {iv} .+ Y ) {rel} .0. <-> Y {rel} X )"
        brq = ("breq2d", f"|- ( {AO2} -> ( ( {iv} .+ Y ) {rel} ( {iv} .+ "
               f"X ) <-> ( {iv} .+ Y ) {rel} .0. ) )")
        sides = ("Y", "X", "y", "x")
    return gthm(
        label, lean, MGRP, text, hyps, AO2, concl,
        starto2() + inv(fi, v, v.lower()) +
        leftbi(rel, sides[0], sides[1], iv, sides[2], sides[3], fi, AO2) + [
            ("ei", "grplinv", "b p z i",
             f"|- ( ( G e. Grp /\\ {v} e. B ) -> ( {iv} .+ {v} ) = .0. )"),
            ("e", "syl2anc", f"gr {v.lower()} ei"),
            ("c", brq[0], "e", brq[1]),
            ("s", "bitrd", "a c"),
            ("qed", "bicomd", "s"),
        ],
    )


ogrpinvaddge0 = invsign(
    "ogrpinvaddge0", "le__inv__mul__iff__le",
    "In a left and right ordered group, the inverse of ` Y ` plus ` X ` "
    "is nonnegative iff ` Y ` is below ` X ` .",
    ".<_", "blpiz", True,
)

ogrpinvaddle0 = invsign(
    "ogrpinvaddle0", "inv__mul__le__one__iff",
    "In a left and right ordered group, the inverse of ` X ` plus ` Y ` "
    "is nonpositive iff ` Y ` is below ` X ` .",
    ".<_", "blpiz", False,
)

ogrpinvaddgt0 = invsign(
    "ogrpinvaddgt0", "lt__inv__mul__iff__lt",
    "In a left and right ordered group, the inverse of ` Y ` plus ` X ` "
    "is positive iff ` Y ` is strictly below ` X ` .",
    ".<", "bspiz", True,
)

ogrpinvaddlt0 = invsign(
    "ogrpinvaddlt0", "inv__mul__lt__one__iff",
    "In a left and right ordered group, the inverse of ` X ` plus ` Y ` "
    "is negative iff ` Y ` is strictly below ` X ` .",
    ".<", "bspiz", False,
)

ogrpinvltsub = gthm(
    "ogrpinvltsub", "inv__lt__div__iff__lt__mul", MGRP,
    "In a left and right ordered group, the inverse of ` X ` is strictly "
    "below ` Y ` minus ` Z ` iff ` Z ` is strictly below ` X ` plus "
    "` Y ` .",
    "bspmi", AO3, "( ( I ` X ) .< ( Y .- Z ) <-> Z .< ( X .+ Y ) )",
    [
        ("og", "simpl", "", f"|- ( {AO3} -> {OG} )"),
        ("g", "simpll", "", f"|- ( {AO3} -> G e. oGrp )"),
        ("x", "simpr1", "", f"|- ( {AO3} -> X e. B )"),
        ("y", "simpr2", "", f"|- ( {AO3} -> Y e. B )"),
        ("z", "simpr3", "", f"|- ( {AO3} -> Z e. B )"),
    ] + grp() + inv("ix", "X", "x") + [
        ("a1i", "ogrpltsub", "b s p m", "|- ( ( G e. oGrp /\\ ( ( I ` X ) "
         "e. B /\\ Z e. B /\\ Y e. B ) ) -> ( ( I ` X ) .< ( Y .- Z ) <-> "
         "( ( I ` X ) .+ Z ) .< Y ) )"),
        ("a1", "syl13anc", "g ix z y a1i"),
        ("a2i", "ogrpinvaddlt", "b s p i", f"|- ( ( {OG} /\\ ( Z e. B /\\ "
         "X e. B /\\ Y e. B ) ) -> ( ( ( I ` X ) .+ Z ) .< Y <-> Z .< "
         "( X .+ Y ) ) )"),
        ("a2", "syl13anc", "og z x y a2i"),
        ("qed", "bitrd", "a1 a2"),
    ],
)


def addinv(label, lean, text, rel, hyps):
    """Builds ( X + ( I ` Y ) ) rel ( ( I ` W ) + Z ) <-> ( W + X ) rel ..."""
    xiy, wxiy, wx = "( X .+ ( I ` Y ) )", "( W .+ ( X .+ ( I ` Y ) ) )", \
        "( W .+ X )"
    if rel == ".<_":
        r1, r2 = "ogrpleaddinv", "ogrpaddlebi"
    else:
        r1, r2 = "ogrpltaddinv", "ogrpaddltbi"
    return gthm(
        label, lean, MGRP, text, hyps, AO4,
        f"( {xiy} {rel} ( ( I ` W ) .+ Z ) <-> {wx} {rel} ( Z .+ Y ) )",
        [
            ("og", "simp1", "", f"|- ( {AO4} -> {OG} )"),
            ("g", "simp1l", "", f"|- ( {AO4} -> G e. oGrp )"),
            ("x", "simp2l", "", f"|- ( {AO4} -> X e. B )"),
            ("y", "simp2r", "", f"|- ( {AO4} -> Y e. B )"),
            ("z", "simp3l", "", f"|- ( {AO4} -> Z e. B )"),
            ("w", "simp3r", "", f"|- ( {AO4} -> W e. B )"),
        ] + grp() + inv("iy", "Y", "y") +
        pcl("xiy", "X", "( I ` Y )", "x", "iy") +
        pcl("wxiy", "W", xiy, "w", "xiy") + pcl("wx", "W", "X", "w", "x") + [
            ("ai", r1, f"b {hyps[1]} p i", f"|- ( ( {OG} /\\ ( W e. B /\\ "
             f"{xiy} e. B /\\ Z e. B ) ) -> ( {xiy} {rel} ( ( I ` W ) .+ Z "
             f") <-> {wxiy} {rel} Z ) )"),
            ("a", "syl13anc", "og w xiy z ai"),
            ("bi", r2, f"b {hyps[1]} p", f"|- ( ( G e. oGrp /\\ ( {wxiy} "
             f"e. B /\\ Z e. B /\\ Y e. B ) ) -> ( {wxiy} {rel} Z <-> "
             f"( {wxiy} .+ Y ) {rel} ( Z .+ Y ) ) )"),
            ("bb", "syl13anc", "g wxiy z y bi"),
            ("e1i", "grpass", "b p", f"|- ( ( G e. Grp /\\ ( W e. B /\\ "
             f"X e. B /\\ ( I ` Y ) e. B ) ) -> ( {wx} .+ ( I ` Y ) ) = "
             f"{wxiy} )"),
            ("e1", "syl13anc", "gr w x iy e1i"),
            ("e2", "oveq1d", "e1", f"|- ( {AO4} -> ( ( {wx} .+ ( I ` Y ) ) "
             f".+ Y ) = ( {wxiy} .+ Y ) )"),
            ("e3i", "grpasscan2", "b p i", f"|- ( ( G e. Grp /\\ {wx} e. B "
             f"/\\ Y e. B ) -> ( ( {wx} .+ ( I ` Y ) ) .+ Y ) = {wx} )"),
            ("e3", "syl3anc", "gr wx y e3i"),
            ("e", "eqtr3d", "e2 e3"),
            ("c", "breq1d", "e", f"|- ( {AO4} -> ( ( {wxiy} .+ Y ) {rel} "
             f"( Z .+ Y ) <-> {wx} {rel} ( Z .+ Y ) ) )"),
            ("s", "bitrd", "a bb"),
            ("qed", "bitrd", "s c"),
        ],
    )


ogrpaddinvle = addinv(
    "ogrpaddinvle", "mul__inv__le__inv__mul__iff",
    "In a left and right ordered group, compare ` X ` minus ` Y ` on the "
    "right with ` Z ` minus ` W ` on the left by cross addition.",
    ".<_", "blpi",
)

ogrpaddinvlt = addinv(
    "ogrpaddinvlt", "mul__inv__lt__inv__mul__iff",
    "In a left and right ordered group, compare strictly ` X ` minus ` Y ` "
    "on the right with ` Z ` minus ` W ` on the left by cross addition.",
    ".<", "bspi",
)

ogrpinvlesub = dthm(
    "ogrpinvlesub", "inv__le__div__iff__le__mul", MGRP,
    "In a commutative ordered group, the inverse of ` Y ` is below ` X ` "
    "minus ` Z ` iff ` Z ` is below ` X ` plus ` Y ` .  Compare "
    "~ ogrpinvltsub .",
    "blpmi",
    [("g", "|- ( ph -> G e. oGrp )"), ("a", "|- ( ph -> G e. Abel )"),
     ("x", "|- ( ph -> X e. B )"), ("y", "|- ( ph -> Y e. B )"),
     ("z", "|- ( ph -> Z e. B )")],
    "( ( I ` Y ) .<_ ( X .- Z ) <-> Z .<_ ( X .+ Y ) )",
    grp() + inv("iy", "Y", "y") + [
        ("c1i", "ogrplesub", "b l p m", "|- ( ( G e. oGrp /\\ ( ( I ` Y ) "
         "e. B /\\ Z e. B /\\ X e. B ) ) -> ( ( I ` Y ) .<_ ( X .- Z ) <-> "
         "( ( I ` Y ) .+ Z ) .<_ X ) )"),
        ("c1", "syl13anc", "g iy z x c1i"),
        ("cmi", "ablcom", "b p", "|- ( ( G e. Abel /\\ ( I ` Y ) e. B /\\ "
         "Z e. B ) -> ( ( I ` Y ) .+ Z ) = ( Z .+ ( I ` Y ) ) )"),
        ("cm", "syl3anc", "a iy z cmi"),
        ("svi", "grpsubval", "b p i m", "|- ( ( Z e. B /\\ Y e. B ) -> "
         "( Z .- Y ) = ( Z .+ ( I ` Y ) ) )"),
        ("sv", "syl2anc", "z y svi"),
        ("e", "eqtr4d", "cm sv"),
        ("c", "breq1d", "e", "|- ( ph -> ( ( ( I ` Y ) .+ Z ) .<_ X <-> "
         "( Z .- Y ) .<_ X ) )"),
        ("c2i", "ogrpsubleadd", "b l p m", "|- ( ( G e. oGrp /\\ ( Z e. B "
         "/\\ X e. B /\\ Y e. B ) ) -> ( ( Z .- Y ) .<_ X <-> Z .<_ "
         "( X .+ Y ) ) )"),
        ("c2", "syl13anc", "g z x y c2i"),
        ("s", "bitrd", "c1 c"),
        ("qed", "bitrd", "s c2"),
    ],
)

ALL = [
    ogrpinvaddge0, ogrpinvaddle0, ogrpinvaddgt0, ogrpinvaddlt0,
    ogrpinvltsub, ogrpaddinvle, ogrpaddinvlt, ogrpinvlesub,
    omndltadd2, omndaddlt2, ogrpltaddle2, ogrpaddltle2,
    omndltadd2r, omndaddlt2r, ogrpltaddle2r, ogrpaddltle2r,
    ogrpadd2lt, ogrpadd2lelt, ogrpadd2ltle,
    omndaddeq0, omndeq0addge0, omndeq0addle0,
    omndaddlele, omndaddltle, omndleaddle, omndltaddle,
]
