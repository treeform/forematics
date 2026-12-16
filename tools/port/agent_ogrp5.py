"""Fifth round of ordered monoid and group facts: left mirrors and splits."""
import re

AUTHOR = "opus"
MMON = "Mathlib.Algebra.Order.Monoid.Unbundled.Basic"
MGRP = "Mathlib.Algebra.Order.Group.Unbundled.Basic"

HB = {
    "b": "|- B = ( Base ` {s} )", "l": "|- .<_ = ( le ` {s} )",
    "s": "|- .< = ( lt ` {s} )", "p": "|- .+ = ( +g ` {s} )",
    "z": "|- .0. = ( 0g ` {s} )", "m": "|- .- = ( -g ` {s} )",
    "i": "|- I = ( invg ` {s} )",
}


def base(s, letters):
    """Returns the definitional hypotheses for structure ` s `."""
    return [(c, HB[c].format(s=s)) for c in letters]


def el(c, v):
    """Returns a membership hypothesis."""
    return (c, f"|- ( ph -> {v} e. B )")


MX, MY, MZ, MW = el("x", "X"), el("y", "Y"), el("w", "Z"), el("u", "W")
MM = ("m", "|- ( ph -> M e. oMnd )")
MO = ("o", "|- ( ph -> ( oppG ` M ) e. oMnd )")
MV = ("v", "|- ( ph -> M e. V )")


def mpo():
    """Returns steps giving the monoid and the poset of M from m."""
    return [
        ("omm", "omndmnd", "", "|- ( M e. oMnd -> M e. Mnd )"),
        ("mn", "syl", "m omm"),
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


def trref(r1, r2):
    """Returns the poset transitivity theorem for two relations."""
    return {(".<_", ".<_"): "postr", (".<", ".<_"): "pltletr",
            (".<_", ".<"): "plelttr", (".<", ".<"): "plttr"}[(r1, r2)]


def tr(name, k, r1, r2, a, b, c, fa, fb, fc):
    """Returns a transitivity step a r1 b , b r2 c => a r c."""
    r = ".<_" if r1 == r2 == ".<_" else ".<"
    hy = {(".<", ".<"): "b s", (".<_", ".<_"): "b l"}.get((r1, r2), "b l s")
    return [
        (name + "i", trref(r1, r2), hy, f"|- ( ( {k} e. Poset /\\ ( {a} e. B "
         f"/\\ {b} e. B /\\ {c} e. B ) ) -> ( ( {a} {r1} {b} /\\ {b} {r2} "
         f"{c} ) -> {a} {r} {c} ) )"),
        (name, "syl13anc", f"po {fa} {fb} {fc} {name}i"),
    ]


def addtr(label, lean, text, rel, inner):
    """Builds the right monotone transitivity lemmas of a right monoid."""
    lt = rel == ".<"
    if inner:
        h = f"|- ( ph -> X {rel} ( Y .+ Z ) )"
        k = "|- ( ph -> Y .<_ W )"
        concl = f"X {rel} ( W .+ Z )"
        steps = mcl("yz", "Y", "Z", "y", "w") + mcl("wz", "W", "Z", "u", "w")
        steps += [
            ("ai", "omndadd", "b l p", "|- ( ( M e. oMnd /\\ ( Y e. B /\\ "
             "W e. B /\\ Z e. B ) /\\ Y .<_ W ) -> ( Y .+ Z ) .<_ "
             "( W .+ Z ) )"),
            ("a", "syl131anc", "m y u w k ai"),
        ] + tr("t", "M", rel, ".<_", "X", "( Y .+ Z )", "( W .+ Z )", "x",
               "yz", "wz") + [("qed", "mp2and", "h a t")]
    else:
        h = f"|- ( ph -> ( X .+ Y ) {rel} Z )"
        k = "|- ( ph -> W .<_ X )"
        concl = f"( W .+ Y ) {rel} Z"
        steps = mcl("xy", "X", "Y", "x", "y") + mcl("wy", "W", "Y", "u", "y")
        steps += [
            ("ai", "omndadd", "b l p", "|- ( ( M e. oMnd /\\ ( W e. B /\\ "
             "X e. B /\\ Y e. B ) /\\ W .<_ X ) -> ( W .+ Y ) .<_ "
             "( X .+ Y ) )"),
            ("a", "syl131anc", "m u x y k ai"),
        ] + tr("t", "M", ".<_", rel, "( W .+ Y )", "( X .+ Y )", "Z", "wy",
               "xy", "w") + [("qed", "mp2and", "a h t")]
    letters = "blsp" if lt else "blp"
    return dict(
        label=label, lean=lean, module=MMON, text=text,
        hyps=base("M", letters) + [MM, MX, MY, MZ, MW, ("h", h), ("k", k)],
        concl=f"|- ( ph -> {concl} )", steps=mpo() + steps,
    )


omndaddletr = addtr(
    "omndaddletr", "mul__le__of__mul__le__right",
    "In a right ordered monoid, if a sum is below ` Z ` , then so is the "
    "sum with a smaller left summand.",
    ".<_", False,
)

omndaddlttr = addtr(
    "omndaddlttr", "mul__lt__of__mul__lt__right",
    "In a right ordered monoid, if a sum is strictly below ` Z ` , then so "
    "is the sum with a smaller left summand.",
    ".<", False,
)

omndleaddtr = addtr(
    "omndleaddtr", "le__mul__of__le__mul__right",
    "In a right ordered monoid, if ` X ` is below a sum, then it is below "
    "the sum with a larger left summand.",
    ".<_", True,
)

omndltaddtr = addtr(
    "omndltaddtr", "lt__mul__of__lt__mul__right",
    "In a right ordered monoid, if ` X ` is strictly below a sum, then it "
    "is strictly below the sum with a larger left summand.",
    ".<", True,
)

OPP = "( oppG ` M )"
OL, OP = f"( lt ` {OPP} )", f"( +g ` {OPP} )"


def conv(f):
    """Rewrites a formula of M into the opposite monoid."""
    f = re.sub(r"\( (\S+) \.\+ (\S+) \)", rf"( \2 {OP} \1 )", f)
    return f.replace(" .< ", f" {OL} ")


def terms(s):
    """Splits ` L r R ` into its two terms and the relation."""
    toks = s.split()
    if toks[0] == "(":
        j = toks.index(")") + 1
    else:
        j = 1
    return " ".join(toks[:j]), toks[j], " ".join(toks[j + 1:])


def bisteps(n, inner):
    """Returns steps proving ( ph -> ( inner <-> conv(inner) ) ) as n."""
    lhs, rel, rhs = terms(inner)
    steps, names = [], []
    for i, t in enumerate((lhs, rhs)):
        g = f"{n}g{i}"
        names.append(g)
        m = re.fullmatch(r"\( (\S+) \.\+ (\S+) \)", t)
        if m:
            a, b = m.groups()
            steps += [
                (f"{n}e{i}", "oppgplus", "p oe op",
                 f"|- ( {b} {OP} {a} ) = {t}"),
                (f"{n}f{i}", "eqcomi", f"{n}e{i}"),
                (g, "a1i", f"{n}f{i}",
                 f"|- ( ph -> {t} = ( {b} {OP} {a} ) )"),
            ]
        else:
            steps.append((g, "eqidd", "", f"|- ( ph -> {t} = {t} )"))
    if rel == ".<":
        r = "lt"
    else:
        r = f"{n}r"
        steps.append((r, "eqidd", "", f"|- ( ph -> {rel} = {rel} )"))
    steps.append((n, "breq123d", f"{names[0]} {r} {names[1]}",
                  f"|- ( ph -> ( {inner} <-> {conv(inner)} ) )"))
    return steps


def mirror(label, lean, text, ref, letters, var, rels, concl, args):
    """Derives a left form from the right form ` ref ` in the opposite.

    ` letters ` are the definitional hypotheses, ` var ` the membership
    ones, ` rels ` the order ones and ` args ` the hypotheses of ` ref `
    after the definitional ones, given by name."""
    lt = "s" in letters
    hyps = base("M", letters) + ([MV] if lt else []) + [MO] + var + rels
    steps = [("oe", "eqid", "", f"|- {OPP} = {OPP}"),
             ("ob", "oppgbas", "oe b", f"|- B = ( Base ` {OPP} )"),
             ("ol", "oppgle", "oe l", f"|- .<_ = ( le ` {OPP} )")]
    pre = "ob ol"
    if lt:
        steps += [("os", "eqid", "", f"|- {OL} = {OL}"),
                  ("lti", "oppglt", "oe s", f"|- ( M e. V -> .< = {OL} )"),
                  ("lt", "syl", "v lti")]
        pre += " os"
    steps.append(("op", "eqid", "", f"|- {OP} = {OP}"))
    pre += " op"
    if "z" in letters:
        steps.append(("oz", "oppgid", "oe z", f"|- .0. = ( 0g ` {OPP} )"))
        pre += " oz"
    pre += " o"
    ren = {}
    for n, f in rels:
        inner = f[len("|- ( ph -> "):-2]
        if conv(inner) != inner:
            steps += bisteps(n + "b", inner) + [(n + "2", "mpbid",
                                                  f"{n} {n}b")]
            ren[n] = n + "2"
    refargs = " ".join(ren.get(a, a) for a in args.split())
    oc = conv(concl)
    steps.append(("a", ref, f"{pre} {refargs}", f"|- ( ph -> {oc} )"))
    if oc != concl:
        steps += bisteps("cb", concl) + [("qed", "mpbird", "a cb")]
    return dict(label=label, lean=lean, module=MMON, text=text, hyps=hyps,
                concl=f"|- ( ph -> {concl} )", steps=steps)


def zrel(n, f):
    """Returns an order hypothesis."""
    return (n, f"|- ( ph -> {f} )")


omndeq0addge0r = mirror(
    "omndeq0addge0r", "eq__zero__of__add__nonneg__left",
    "In a left ordered monoid, if two nonpositive elements have a "
    "nonnegative sum, the left one is zero.  Compare ~ omndeq0addge0 .",
    "omndeq0addge0", "blpz", [MX, MY],
    [zrel("h", "X .<_ .0."), zrel("k", "Y .<_ .0."),
     zrel("j", ".0. .<_ ( X .+ Y )")],
    "X = .0.", "y x k h j",
)

omndeq0addle0r = mirror(
    "omndeq0addle0r", "eq__one__of__mul__le__one__left",
    "In a left ordered monoid, if two nonnegative elements have a "
    "nonpositive sum, the left one is zero.  Compare ~ omndeq0addle0 .",
    "omndeq0addle0", "blpz", [MX, MY],
    [zrel("h", ".0. .<_ X"), zrel("k", ".0. .<_ Y"),
     zrel("j", "( X .+ Y ) .<_ .0.")],
    "X = .0.", "y x k h j",
)

omndaddltler = mirror(
    "omndaddltler", "lt__of__mul__lt__of__one__le__left",
    "In a left ordered monoid, if a sum with a nonnegative right summand "
    "is strictly below ` Z ` , then so is the left summand.  Compare "
    "~ omndaddltle .",
    "omndaddltle", "blspz", [MX, MY, MZ],
    [zrel("h", "( X .+ Y ) .< Z"), zrel("k", ".0. .<_ Y")],
    "X .< Z", "y x w h k",
)

omndaddleler = mirror(
    "omndaddleler", "le__of__mul__le__of__one__le__left",
    "In a left ordered monoid, if a sum with a nonnegative right summand "
    "is below ` Z ` , then so is the left summand.  Compare "
    "~ omndaddlele .",
    "omndaddlele", "blpz", [MX, MY, MZ],
    [zrel("h", "( X .+ Y ) .<_ Z"), zrel("k", ".0. .<_ Y")],
    "X .<_ Z", "y x w h k",
)

omndltaddler = mirror(
    "omndltaddler", "lt__of__lt__mul__of__le__one__left",
    "In a left ordered monoid, if ` X ` is strictly below a sum with a "
    "nonpositive right summand, then it is strictly below the left "
    "summand.  Compare ~ omndltaddle .",
    "omndltaddle", "blspz", [MX, MY, MZ],
    [zrel("h", "X .< ( Y .+ Z )"), zrel("k", "Z .<_ .0.")],
    "X .< Y", "x w y h k",
)

omndleaddler = mirror(
    "omndleaddler", "le__of__le__mul__of__le__one__left",
    "In a left ordered monoid, if ` X ` is below a sum with a nonpositive "
    "right summand, then it is below the left summand.  Compare "
    "~ omndleaddle .",
    "omndleaddle", "blpz", [MX, MY, MZ],
    [zrel("h", "X .<_ ( Y .+ Z )"), zrel("k", "Z .<_ .0.")],
    "X .<_ Y", "x w y h k",
)

omndaddletrr = mirror(
    "omndaddletrr", "mul__le__of__mul__le__left",
    "In a left ordered monoid, if a sum is below ` Z ` , then so is the "
    "sum with a smaller right summand.  Compare ~ omndaddletr .",
    "omndaddletr", "blp", [MX, MY, MZ, MW],
    [zrel("h", "( X .+ Y ) .<_ Z"), zrel("k", "W .<_ Y")],
    "( X .+ W ) .<_ Z", "y x w u h k",
)

omndaddlttrr = mirror(
    "omndaddlttrr", "mul__lt__of__mul__lt__left",
    "In a left ordered monoid, if a sum is strictly below ` Z ` , then so "
    "is the sum with a smaller right summand.  Compare ~ omndaddlttr .",
    "omndaddlttr", "blsp", [MX, MY, MZ, MW],
    [zrel("h", "( X .+ Y ) .< Z"), zrel("k", "W .<_ Y")],
    "( X .+ W ) .< Z", "y x w u h k",
)

omndleaddtrr = mirror(
    "omndleaddtrr", "le__mul__of__le__mul__left",
    "In a left ordered monoid, if ` X ` is below a sum, then it is below "
    "the sum with a larger right summand.  Compare ~ omndleaddtr .",
    "omndleaddtr", "blp", [MX, MY, MZ, MW],
    [zrel("h", "X .<_ ( Y .+ Z )"), zrel("k", "Z .<_ W")],
    "X .<_ ( Y .+ W )", "x w y u h k",
)

omndltaddtrr = mirror(
    "omndltaddtrr", "lt__mul__of__lt__mul__left",
    "In a left ordered monoid, if ` X ` is strictly below a sum, then it "
    "is strictly below the sum with a larger right summand.  Compare "
    "~ omndltaddtr .",
    "omndltaddtr", "blsp", [MX, MY, MZ, MW],
    [zrel("h", "X .< ( Y .+ Z )"), zrel("k", "Z .<_ W")],
    "X .< ( Y .+ W )", "x w y u h k",
)

XY, UV = "( X .+ Y )", "( U .+ V )"
omndadd3rd = dict(
    label="omndadd3rd", lean="mul__le__mul__three", module=MMON,
    text="In a left and right ordered monoid, the sum of three "
    "inequalities holds.  Compare ~ omndadd2rd .",
    hyps=base("M", "blp") + [
        MM, ("c", "|- ( ph -> ( oppG ` M ) e. oMnd )"), MX, MY, MZ,
        el("t", "U"), el("v", "V"), MW,
        ("h1", "|- ( ph -> X .<_ U )"), ("h2", "|- ( ph -> Y .<_ V )"),
        ("h3", "|- ( ph -> Z .<_ W )")],
    concl=f"|- ( ph -> ( {XY} .+ Z ) .<_ ( {UV} .+ W ) )",
    steps=[
        ("omm", "omndmnd", "", "|- ( M e. oMnd -> M e. Mnd )"),
        ("mn", "syl", "m omm"),
    ] + mcl("xy", "X", "Y", "x", "y") + mcl("uv", "U", "V", "t", "v") + [
        ("s1", "omndadd2rd", "b l p m v x y t h1 h2 c",
         f"|- ( ph -> {XY} .<_ {UV} )"),
        ("qed", "omndadd2rd", "b l p m u xy w uv s1 h3 c"),
    ],
)

OG = "( G e. oGrp /\\ ( oppG ` G ) e. oGrp )"
AO2 = f"( {OG} /\\ X e. B /\\ Y e. B )"


def grp():
    """Returns steps giving G e. Grp from the step g."""
    return [
        ("ogg", "ogrpgrp", "", "|- ( G e. oGrp -> G e. Grp )"),
        ("gr", "syl", "g ogg"),
    ]


def tos():
    """Returns steps giving the monoid, total order and poset of G."""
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


def pcl(name, a, b, fa, fb, op=".+"):
    """Returns closure steps of a group sum or difference."""
    ref = "grpcl" if op == ".+" else "grpsubcl"
    hy = "b p" if op == ".+" else "b m"
    return [
        (name + "i", ref, hy, f"|- ( ( G e. Grp /\\ {a} e. B /\\ "
         f"{b} e. B ) -> ( {a} {op} {b} ) e. B )"),
        (name, "syl3anc", f"gr {fa} {fb} {name}i"),
    ]


def rsum(label, lean, text, rel, inside):
    """Builds X rel ( X + Y ) or ( X + Y ) rel X against the sign of Y."""
    lt = rel == ".<"
    ref = "ogrpaddltrbid" if lt else "ogrpaddlerbid"
    if inside:
        a, b, fa, fb = ".0.", "Y", "zb", "y"
        concl = f"( X {rel} ( X .+ Y ) <-> .0. {rel} Y )"
        cref = "breq1d"
        cst = (f"|- ( {AO2} -> ( ( X .+ .0. ) {rel} ( X .+ Y ) <-> X {rel} "
               "( X .+ Y ) ) )")
    else:
        a, b, fa, fb = "Y", ".0.", "y", "zb"
        concl = f"( ( X .+ Y ) {rel} X <-> Y {rel} .0. )"
        cref = "breq2d"
        cst = (f"|- ( {AO2} -> ( ( X .+ Y ) {rel} ( X .+ .0. ) <-> "
               f"( X .+ Y ) {rel} X ) )")
    args = f"b s p g o {fa} {fb} x" if lt else f"b l p o {fa} {fb} x"
    return dict(
        label=label, lean=lean, module=MMON, text=text,
        hyps=base("G", "bspz" if lt else "blpz"),
        concl=f"|- ( {AO2} -> {concl} )",
        steps=[
            ("g", "simp1l", "", f"|- ( {AO2} -> G e. oGrp )"),
            ("o", "simp1r", "", f"|- ( {AO2} -> ( oppG ` G ) e. oGrp )"),
            ("x", "simp2", "", f"|- ( {AO2} -> X e. B )"),
            ("y", "simp3", "", f"|- ( {AO2} -> Y e. B )"),
        ] + grp() + [
            ("zi", "grpidcl", "b z", "|- ( G e. Grp -> .0. e. B )"),
            ("zb", "syl", "gr zi"),
            ("a", ref, args, f"|- ( {AO2} -> ( {a} {rel} {b} <-> "
             f"( X .+ {a} ) {rel} ( X .+ {b} ) ) )"),
            ("ei", "grprid", "b p z",
             "|- ( ( G e. Grp /\\ X e. B ) -> ( X .+ .0. ) = X )"),
            ("e", "syl2anc", "gr x ei"),
            ("c", cref, "e", cst),
            ("sq", "bitrd", "a c"),
            ("qed", "bicomd", "sq"),
        ],
    )


ogrpleaddge0r = rsum(
    "ogrpleaddge0r", "le__add__iff__nonneg__right",
    "In a left ordered group, an element is below its sum with another "
    "element on the right iff that element is nonnegative.  Compare "
    "~ ogrpleaddge0 .",
    ".<_", True,
)

ogrpaddlele0r = rsum(
    "ogrpaddlele0r", "add__le__iff__nonpos__right",
    "In a left ordered group, the sum of two elements is below the left "
    "summand iff the right summand is nonpositive.  Compare "
    "~ ogrpaddlele0 .",
    ".<_", False,
)

ogrpltaddgt0r = rsum(
    "ogrpltaddgt0r", "lt__add__iff__pos__right",
    "In a left ordered group, an element is strictly below its sum with "
    "another element on the right iff that element is positive.  Compare "
    "~ ogrpltaddgt0 .",
    ".<", True,
)

ogrpaddltlt0r = rsum(
    "ogrpaddltlt0r", "add__lt__iff__neg__left",
    "In a left ordered group, the sum of two elements is strictly below "
    "the left summand iff the right summand is negative.  Compare "
    "~ ogrpaddltlt0 .",
    ".<", False,
)

G6 = [("g", "|- ( ph -> G e. oGrp )"),
      ("o", "|- ( ph -> ( oppG ` G ) e. oGrp )"),
      ("x", "|- ( ph -> X e. B )"), ("y", "|- ( ph -> Y e. B )"),
      ("z", "|- ( ph -> Z e. B )"), ("w", "|- ( ph -> W e. B )")]
XZ, YW = "( X .+ Z )", "( Y .+ W )"


def ad(name, src, ctx, stmt):
    """Returns an adantr step."""
    return (name, "adantr", src, f"|- ( {ctx} -> {stmt} )")


def strictcase(n, ref, hlt, args):
    """Returns steps of ( ph -> ( YW <_ XZ -> a = b ) ) from a < b.

    ` hlt ` is the strict inequality ` a .< b ` , ` args ` the order
    hypotheses of ` ref ` ."""
    a, b = hlt.split(" .< ")
    c = f"( ph /\\ {hlt} )"
    steps = [ad(n + v, v, c, f) for v, f in (
        ("g", "G e. oGrp"), ("o", "( oppG ` G ) e. oGrp"), ("x", "X e. B"),
        ("y", "Y e. B"), ("z", "Z e. B"), ("w", "W e. B"),
        ("po", "G e. Poset"), ("xz", f"{XZ} e. B"), ("yw", f"{YW} e. B"),
        ("h", "X .<_ Y"), ("k", "Z .<_ W"))]
    steps += [
        (n + "s", "simpr", "", f"|- ( {c} -> {hlt} )"),
        (n + "a", ref, "b l s p " + " ".join(n + v for v in "goxyzw") + " " +
         " ".join(n + v if v != "s" else n + "s" for v in args.split()),
         f"|- ( {c} -> {XZ} .< {YW} )"),
        (n + "ni", "pltnle", "b l s", f"|- ( ( ( G e. Poset /\\ {XZ} e. B "
         f"/\\ {YW} e. B ) /\\ {XZ} .< {YW} ) -> -. {YW} .<_ {XZ} )"),
        (n + "n", "syl31anc", f"{n}po {n}xz {n}yw {n}a {n}ni"),
        (n + "e", "ex", n + "n"),
        (n + "c", "con2d", n + "e"),
        (n + "vi", "pleval2", "b l s", f"|- ( ( G e. Poset /\\ {a} e. B /\\ "
         f"{b} e. B ) -> ( {a} .<_ {b} <-> ( {a} .< {b} \\/ {a} = {b} ) ) )"),
        (n + "v", "syl3anc", f"po {a.lower()} {b.lower()} {n}vi"),
        (n + "or", "mpbid", f"{'h' if a == 'X' else 'k'} {n}v"),
        (n + "r", "ord", n + "or"),
        (n, "syld", f"{n}c {n}r"),
    ]
    return steps


C3 = "( ph /\\ ( X = Y /\\ Z = W ) )"
ogrpadd2lebi = dict(
    label="ogrpadd2lebi", lean="mul__le__mul__iff__of__ge", module=MMON,
    text="In a left and right ordered group, if ` X ` is below ` Y ` and "
    "` Z ` below ` W ` , then ` Y ` plus ` W ` is below ` X ` plus ` Z ` "
    "iff both inequalities are equalities.",
    hyps=base("G", "blsp") + G6 + [("h", "|- ( ph -> X .<_ Y )"),
                                    ("k", "|- ( ph -> Z .<_ W )")],
    concl=f"|- ( ph -> ( {YW} .<_ {XZ} <-> ( X = Y /\\ Z = W ) ) )",
    steps=grp() + tos() + pcl("xz", "X", "Z", "x", "z") +
    pcl("yw", "Y", "W", "y", "w") +
    strictcase("ca", "ogrpadd2ltle", "X .< Y", "s k") +
    strictcase("cb", "ogrpadd2lelt", "Z .< W", "h s") + [
        ("f", "jcad", "ca cb"),
        ("d1", "simprl", "", f"|- ( {C3} -> X = Y )"),
        ("d2", "simprr", "", f"|- ( {C3} -> Z = W )"),
        ("d3", "oveq12d", "d1 d2", f"|- ( {C3} -> {XZ} = {YW} )"),
        ("ri", "posref", "b l",
         f"|- ( ( G e. Poset /\\ {XZ} e. B ) -> {XZ} .<_ {XZ} )"),
        ("r", "syl2anc", "po xz ri"),
        ad("r1", "r", C3, f"{XZ} .<_ {XZ}"),
        ("d4", "eqbrtrrd", "d3 r1"),
        ("bw", "ex", "d4"),
        ("qed", "impbid", "f bw"),
    ],
)

ogrpadd2eqbi = dict(
    label="ogrpadd2eqbi", lean="mul__eq__mul__iff__eq__and__eq",
    module=MMON,
    text="In a left and right ordered group, if ` X ` is below ` Y ` and "
    "` Z ` below ` W ` , then ` X ` plus ` Z ` equals ` Y ` plus ` W ` "
    "iff both inequalities are equalities.",
    hyps=base("G", "blsp") + G6 + [("h", "|- ( ph -> X .<_ Y )"),
                                    ("k", "|- ( ph -> Z .<_ W )")],
    concl=f"|- ( ph -> ( {XZ} = {YW} <-> ( X = Y /\\ Z = W ) ) )",
    steps=grp() + tos() + pcl("xz", "X", "Z", "x", "z") +
    pcl("yw", "Y", "W", "y", "w") + [
        ("lb", "ogrpadd2lebi", "b l s p g o x y z w h k",
         f"|- ( ph -> ( {YW} .<_ {XZ} <-> ( X = Y /\\ Z = W ) ) )"),
        ("io2", "isogrp", "", "|- ( ( oppG ` G ) e. oGrp <-> ( ( oppG ` G ) "
         "e. Grp /\\ ( oppG ` G ) e. oMnd ) )"),
        ("om2", "simprbi", "io2"),
        ("mo2", "syl", "o om2"),
        ("le", "omndadd2rd", "b l p mo w x z y h k mo2",
         f"|- ( ph -> {XZ} .<_ {YW} )"),
        ("asi", "posasymb", "b l", f"|- ( ( G e. Poset /\\ {XZ} e. B /\\ "
         f"{YW} e. B ) -> ( ( {XZ} .<_ {YW} /\\ {YW} .<_ {XZ} ) <-> "
         f"{XZ} = {YW} ) )"),
        ("as", "syl3anc", "po xz yw asi"),
        ("br", "biantrurd", "le", f"|- ( ph -> ( {YW} .<_ {XZ} <-> "
         f"( {XZ} .<_ {YW} /\\ {YW} .<_ {XZ} ) ) )"),
        ("a", "bitrd", "br as"),
        ("qed", "bitr3d", "a lb"),
    ],
)

CT = "( ph /\\ ( -. X .< Z /\\ -. Y .< W ) )"
TRI = "( ( X = Z /\\ Y = W ) \\/ X .< Z \\/ Y .< W )"


def notlt(n, a, b, sel):
    """Returns steps of ( CT -> b .<_ a ) from -. a .< b in CT."""
    return [
        (n + "i", "tltnle", "b l s", f"|- ( ( G e. Toset /\\ {a} e. B /\\ "
         f"{b} e. B ) -> ( {a} .< {b} <-> -. {b} .<_ {a} ) )"),
        (n + "t", "syl3anc", f"t {a.lower()} {b.lower()} {n}i"),
        (n + "c", "con2bid", n + "t"),
        ad(n + "a", n + "c", CT, f"( {b} .<_ {a} <-> -. {a} .< {b} )"),
        (n + "n", sel, "", f"|- ( {CT} -> -. {a} .< {b} )"),
        (n, "mpbird", f"{n}n {n}a"),
    ]


ogrpadd2tri = dict(
    label="ogrpadd2tri", lean="trichotomy__of__mul__eq__mul", module=MMON,
    text="In a left and right ordered group, if ` X ` plus ` Y ` equals "
    "` Z ` plus ` W ` , then either ` X = Z ` and ` Y = W ` , or ` X ` is "
    "strictly below ` Z ` , or ` Y ` is strictly below ` W ` .",
    hyps=base("G", "blsp") + G6 + [
        ("h", "|- ( ph -> ( X .+ Y ) = ( Z .+ W ) )")],
    concl=f"|- ( ph -> {TRI} )",
    steps=grp() + tos() + notlt("n1", "X", "Z", "simprl") +
    notlt("n2", "Y", "W", "simprr") + [
        ad("c" + v, v, CT, f) for v, f in (
            ("g", "G e. oGrp"), ("o", "( oppG ` G ) e. oGrp"),
            ("x", "X e. B"), ("y", "Y e. B"), ("z", "Z e. B"),
            ("w", "W e. B"), ("h", "( X .+ Y ) = ( Z .+ W )"))
    ] + [
        ("e", "ogrpadd2eqbi", "b l s p cg co cz cx cw cy n1 n2",
         f"|- ( {CT} -> ( ( Z .+ W ) = ( X .+ Y ) <-> ( Z = X /\\ "
         "W = Y ) ) )"),
        ("hc", "eqcomd", "ch"),
        ("m", "mpbid", "hc e"),
        ("q1", "eqcom", "", "|- ( Z = X <-> X = Z )"),
        ("q2", "eqcom", "", "|- ( W = Y <-> Y = W )"),
        ("q", "anbi12i", "q1 q2"),
        ("m2", "sylib", "m q"),
        ("m3", "ex", "m2"),
        ("ior", "ioran", "", "|- ( -. ( X .< Z \\/ Y .< W ) <-> "
         "( -. X .< Z /\\ -. Y .< W ) )"),
        ("m4", "biimtrid", "ior m3"),
        ("m5", "con1d", "m4"),
        ("m6", "orrd", "m5"),
        ("o3", "3orass", "", f"|- ( {TRI} <-> ( ( X = Z /\\ Y = W ) \\/ "
         "( X .< Z \\/ Y .< W ) ) )"),
        ("qed", "sylibr", "m6 o3"),
    ],
)

A3 = "( G e. oGrp /\\ X e. B /\\ Y e. B )"
XMY, YMX = "( X .- Y )", "( Y .- X )"


def b3(name, ref, hy, a, b, stmt):
    """Returns a closed group lemma applied in the A3 context."""
    return [(name + "i", ref, hy, f"|- ( ( G e. oGrp /\\ {a} e. B /\\ "
             f"{b} e. B ) -> {stmt} )"),
            (name, "syl3anc", f"g {a.lower()} {b.lower()} {name}i")]


ogrpsubleswap = dict(
    label="ogrpsubleswap", lean="div__le__div__flip", module=MGRP,
    text="In a right ordered group, ` X ` minus ` Y ` is below ` Y ` minus "
    "` X ` iff ` X ` is below ` Y ` .  Mathlib states this for commutative "
    "groups.",
    hyps=base("G", "blszm"),
    concl=f"|- ( {A3} -> ( {XMY} .<_ {YMX} <-> X .<_ Y ) )",
    steps=[
        ("g", "simp1", "", f"|- ( {A3} -> G e. oGrp )"),
        ("x", "simp2", "", f"|- ( {A3} -> X e. B )"),
        ("y", "simp3", "", f"|- ( {A3} -> Y e. B )"),
    ] + grp() + tos() + [
        ("zi", "grpidcl", "b z", "|- ( G e. Grp -> .0. e. B )"),
        ("zb", "syl", "gr zi"),
    ] + pcl("xy", "X", "Y", "x", "y", ".-") + pcl("yx", "Y", "X", "y", "x",
                                                  ".-") +
    b3("b1", "ogrpsuble0", "b l z m", "X", "Y",
       f"( {XMY} .<_ .0. <-> X .<_ Y )") +
    b3("b2", "ogrpsubge0", "b l z m", "Y", "X",
       f"( .0. .<_ {YMX} <-> X .<_ Y )") +
    b3("b3", "ogrpsubgt0", "b s z m", "X", "Y",
       f"( .0. .< {XMY} <-> Y .< X )") +
    b3("b4", "ogrpsublt0", "b s z m", "Y", "X",
       f"( {YMX} .< .0. <-> Y .< X )") + [
        ("w1", "biimprd", "b1"),
        ("w2", "biimprd", "b2"),
        ("w3", "jcad", "w1 w2"),
        ("w4i", "postr", "b l", f"|- ( ( G e. Poset /\\ ( {XMY} e. B /\\ "
         f".0. e. B /\\ {YMX} e. B ) ) -> ( ( {XMY} .<_ .0. /\\ .0. .<_ "
         f"{YMX} ) -> {XMY} .<_ {YMX} ) )"),
        ("w4", "syl13anc", "po xy zb yx w4i"),
        ("bw", "syld", "w3 w4"),
        ("f1", "biimprd", "b4"),
        ("f2", "biimprd", "b3"),
        ("f3", "jcad", "f1 f2"),
        ("f4i", "plttr", "b s", f"|- ( ( G e. Poset /\\ ( {YMX} e. B /\\ "
         f".0. e. B /\\ {XMY} e. B ) ) -> ( ( {YMX} .< .0. /\\ .0. .< "
         f"{XMY} ) -> {YMX} .< {XMY} ) )"),
        ("f4", "syl13anc", "po yx zb xy f4i"),
        ("f5", "syld", "f3 f4"),
        ("f6i", "pltnle", "b l s", f"|- ( ( ( G e. Poset /\\ {YMX} e. B /\\ "
         f"{XMY} e. B ) /\\ {YMX} .< {XMY} ) -> -. {XMY} .<_ {YMX} )"),
        ("f6e", "ex", "f6i"),
        ("f6", "syl3anc", "po yx xy f6e"),
        ("f7", "syld", "f5 f6"),
        ("f8", "con2d", "f7"),
        ("ti", "tosleorgt", "b l s", "|- ( ( G e. Toset /\\ X e. B /\\ "
         "Y e. B ) -> ( X .<_ Y \\/ Y .< X ) )"),
        ("t1", "syl3anc", "t x y ti"),
        ("t2", "ord", "t1"),
        ("t3", "con1d", "t2"),
        ("fw", "syld", "f8 t3"),
        ("qed", "impbid", "fw bw"),
    ],
)

CO = "( ph /\\ ( -. X .< Y /\\ -. Z .< W ) )"
XW, YZ = "( X .- W )", "( Y .- Z )"


def notlt2(n, a, b, sel):
    """Returns steps of ( CO -> b .<_ a ) from -. a .< b in CO."""
    return [
        (n + "i", "tltnle", "b l s", f"|- ( ( G e. Toset /\\ {a} e. B /\\ "
         f"{b} e. B ) -> ( {a} .< {b} <-> -. {b} .<_ {a} ) )"),
        (n + "t", "syl3anc", f"t {a.lower()} {b.lower()} {n}i"),
        (n + "c", "con2bid", n + "t"),
        ad(n + "a", n + "c", CO, f"( {b} .<_ {a} <-> -. {a} .< {b} )"),
        (n + "n", sel, "", f"|- ( {CO} -> -. {a} .< {b} )"),
        (n, "mpbird", f"{n}n {n}a"),
    ]


ogrpltsubor = dict(
    label="ogrpltsubor", lean="lt__or__lt__of__div__lt__div", module=MGRP,
    text="In a commutative ordered group, if ` X ` minus ` W ` is strictly "
    "below ` Y ` minus ` Z ` , then ` X ` is strictly below ` Y ` or ` Z ` "
    "is strictly below ` W ` .  Compare ~ ogrple2sub .",
    hyps=base("G", "blspm") + [
        ("g", "|- ( ph -> G e. oGrp )"), ("a", "|- ( ph -> G e. Abel )"),
        ("x", "|- ( ph -> X e. B )"), ("y", "|- ( ph -> Y e. B )"),
        ("z", "|- ( ph -> Z e. B )"), ("w", "|- ( ph -> W e. B )"),
        ("h", f"|- ( ph -> {XW} .< {YZ} )")],
    concl="|- ( ph -> ( X .< Y \\/ Z .< W ) )",
    steps=grp() + tos() + pcl("xw", "X", "W", "x", "w", ".-") +
    pcl("yz", "Y", "Z", "y", "z", ".-") + [
        ("ni", "pltnle", "b l s", f"|- ( ( ( G e. Poset /\\ {XW} e. B /\\ "
         f"{YZ} e. B ) /\\ {XW} .< {YZ} ) -> -. {YZ} .<_ {XW} )"),
        ("n", "syl31anc", "po xw yz h ni"),
    ] + notlt2("n1", "X", "Y", "simprl") + notlt2("n2", "Z", "W", "simprr") +
    [ad("c" + v, v, CO, f) for v, f in (
        ("g", "G e. oGrp"), ("a", "G e. Abel"), ("x", "X e. B"),
        ("y", "Y e. B"), ("z", "Z e. B"), ("w", "W e. B"))] + [
        ("sb", "ogrple2sub", "b l p m cg ca cy cx cw cz n1 n2",
         f"|- ( {CO} -> {YZ} .<_ {XW} )"),
        ("se", "ex", "sb"),
        ("mt", "mtod", "n se"),
        ("or", "oran", "", "|- ( ( X .< Y \\/ Z .< W ) <-> -. ( -. X .< Y "
         "/\\ -. Z .< W ) )"),
        ("qed", "sylibr", "mt or"),
    ],
)

ALL = [
    omndeq0addge0r, omndeq0addle0r, omndaddltler, omndaddleler,
    omndltaddler, omndleaddler,
    omndaddletr, omndaddlttr, omndleaddtr, omndltaddtr,
    omndaddletrr, omndaddlttrr, omndleaddtrr, omndltaddtrr, omndadd3rd,
    ogrpleaddge0r, ogrpaddlele0r, ogrpltaddgt0r, ogrpaddltlt0r,
    ogrpadd2lebi, ogrpadd2eqbi, ogrpadd2tri, ogrpsubleswap, ogrpltsubor,
]
