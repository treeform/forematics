"""Sign of a product in an ordered division ring, from Mathlib."""
AUTHOR = "opus"
MRING = "Mathlib.Algebra.Order.Ring.Unbundled.Basic"
XY = "( X .x. Y )"
LT = "( lt ` R )"
PA = "( .0. .<_ X /\\ .0. .<_ Y )"
NA = "( X .<_ .0. /\\ Y .<_ .0. )"
RHS = f"( {PA} \\/ {NA} )"
H = f"( ph /\\ .0. .<_ {XY} )"
C1 = f"( {H} /\\ .0. {LT} X )"
D1 = f"( {C1} /\\ Y {LT} .0. )"
C2 = f"( {H} /\\ X .<_ .0. )"
C2A = f"( {C2} /\\ Y .<_ .0. )"
C2B = f"( {C2} /\\ .0. {LT} Y )"
D2 = f"( {C2B} /\\ X {LT} .0. )"
CP = f"( ph /\\ {PA} )"
CN = f"( ph /\\ {NA} )"


def lift(ref, ctx, pairs):
    """Weakens facts of ` ph ` to a context with the given lemma."""
    return [(n + ctx[0], ref, n, f"|- ( {ctx[1]} -> {f} )")
            for n, f in pairs]


BASE = [("r", "R e. oRing"), ("d", "R e. DivRing"), ("x", "X e. B"),
        ("y", "Y e. B"), ("ts", "R e. Toset"), ("po", "R e. Poset"),
        ("zb", ".0. e. B"), ("xy", f"{XY} e. B")]

orngmulge0bi = dict(
    label="orngmulge0bi", lean="mul__nonneg__iff", module=MRING,
    text="In an ordered division ring, a product is nonnegative iff both "
    "factors are nonnegative or both are nonpositive.  Compare "
    "~ orngmulgt0bi .",
    hyps=[
        ("b", "|- B = ( Base ` R )"),
        ("t", "|- .x. = ( .r ` R )"),
        ("z", "|- .0. = ( 0g ` R )"),
        ("l", "|- .<_ = ( le ` R )"),
        ("r", "|- ( ph -> R e. oRing )"),
        ("d", "|- ( ph -> R e. DivRing )"),
        ("x", "|- ( ph -> X e. B )"),
        ("y", "|- ( ph -> Y e. B )"),
    ],
    concl=f"|- ( ph -> ( .0. .<_ {XY} <-> {RHS} ) )",
    steps=[
        ("s", "eqid", "", f"|- {LT} = {LT}"),
        ("rgi", "orngring", "", "|- ( R e. oRing -> R e. Ring )"),
        ("rg", "syl", "r rgi"),
        ("ogi", "orngogrp", "", "|- ( R e. oRing -> R e. oGrp )"),
        ("og", "syl", "r ogi"),
        ("gri", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("gr", "syl", "rg gri"),
        ("zi", "grpidcl", "b z", "|- ( R e. Grp -> .0. e. B )"),
        ("zb", "syl", "gr zi"),
        ("io", "isogrp", "",
         "|- ( R e. oGrp <-> ( R e. Grp /\\ R e. oMnd ) )"),
        ("om", "simprbi", "io"),
        ("mo", "syl", "og om"),
        ("ot", "omndtos", "", "|- ( R e. oMnd -> R e. Toset )"),
        ("ts", "syl", "mo ot"),
        ("tpi", "tospos", "", "|- ( R e. Toset -> R e. Poset )"),
        ("po", "syl", "ts tpi"),
        ("xyi", "ringcl", "b t", "|- ( ( R e. Ring /\\ X e. B /\\ "
         f"Y e. B ) -> {XY} e. B )"),
        ("xy", "syl3anc", "rg x y xyi"),
        ("nl0", "pltnle", "b l s", f"|- ( ( ( R e. Poset /\\ {XY} e. B /\\ "
         f".0. e. B ) /\\ {XY} {LT} .0. ) -> -. .0. .<_ {XY} )"),
        # A positive left factor forces a nonnegative right factor.
    ] + lift("ad3antrrr", ("a", D1), BASE) + [
        ("ha", "simplr", "", f"|- ( {D1} -> .0. {LT} X )"),
        ("ka", "simpr", "", f"|- ( {D1} -> Y {LT} .0. )"),
        ("ma", "orngmullt0", "b t z s ra da xa ya ha ka",
         f"|- ( {D1} -> {XY} {LT} .0. )"),
        ("na", "syl31anc", "poa xya zba ma nl0"),
        ("ea", "ex", "na"),
    ] + lift("ad2antrr", ("c", C1), BASE) + [
        ("ta0", "tltnle", "b l s", f"|- ( ( R e. Toset /\\ Y e. B /\\ "
         f".0. e. B ) -> ( Y {LT} .0. <-> -. .0. .<_ Y ) )"),
        ("ta", "syl3anc", "tsc yc zbc ta0"),
        ("fa", "sylbird", "ta ea"),
        ("ga", "con4d", "fa"),
        ("hc", "simplr", "", f"|- ( {C1} -> .0. .<_ {XY} )"),
        ("ya1", "mpd", "hc ga"),
        ("xq", "simpr", "", f"|- ( {C1} -> .0. {LT} X )"),
        ("pl0", "pltle", "l s", f"|- ( ( R e. oRing /\\ .0. e. B /\\ "
         f"X e. B ) -> ( .0. {LT} X -> .0. .<_ X ) )"),
        ("pl1", "syl3anc", "rc zbc xc pl0"),
        ("xa1", "mpd", "xq pl1"),
        ("pa1", "jca", "xa1 ya1"),
        ("ca", "orcd", "pa1", f"|- ( {C1} -> {RHS} )"),
        # A nonpositive left factor with a nonpositive right factor.
        ("xb1", "simplr", "", f"|- ( {C2A} -> X .<_ .0. )"),
        ("yb1", "simpr", "", f"|- ( {C2A} -> Y .<_ .0. )"),
        ("nb1", "jca", "xb1 yb1"),
        ("cb1", "olcd", "nb1", f"|- ( {C2A} -> {RHS} )"),
        # A nonpositive left factor with a positive right factor.
    ] + lift("ad4antr", ("e", D2), BASE) + [
        ("he", "simpr", "", f"|- ( {D2} -> X {LT} .0. )"),
        ("ke", "simplr", "", f"|- ( {D2} -> .0. {LT} Y )"),
        ("me", "orngmullt0r", "b t z s re de xe ye he ke",
         f"|- ( {D2} -> {XY} {LT} .0. )"),
        ("ne", "syl31anc", "poe xye zbe me nl0"),
        ("ee", "ex", "ne"),
    ] + lift("ad3antrrr", ("f", C2B), BASE) + [
        ("tf0", "tltnle", "b l s", f"|- ( ( R e. Toset /\\ X e. B /\\ "
         f".0. e. B ) -> ( X {LT} .0. <-> -. .0. .<_ X ) )"),
        ("tf", "syl3anc", "tsf xf zbf tf0"),
        ("ff", "sylbird", "tf ee"),
        ("gf", "con4d", "ff"),
        ("hf", "simpllr", "", f"|- ( {C2B} -> .0. .<_ {XY} )"),
        ("xf1", "mpd", "hf gf"),
        ("yq", "simpr", "", f"|- ( {C2B} -> .0. {LT} Y )"),
        ("pf0", "pltle", "l s", f"|- ( ( R e. oRing /\\ .0. e. B /\\ "
         f"Y e. B ) -> ( .0. {LT} Y -> .0. .<_ Y ) )"),
        ("pf1", "syl3anc", "rf zbf yf pf0"),
        ("yf1", "mpd", "yq pf1"),
        ("pf2", "jca", "xf1 yf1"),
        ("cb2", "orcd", "pf2", f"|- ( {C2B} -> {RHS} )"),
    ] + lift("ad2antrr", ("g", C2), [("ts", "R e. Toset"), ("y", "Y e. B"),
                                      ("zb", ".0. e. B")]) + [
        ("og0", "tosleorgt", "b l s", f"|- ( ( R e. Toset /\\ Y e. B /\\ "
         f".0. e. B ) -> ( Y .<_ .0. \\/ .0. {LT} Y ) )"),
        ("og1", "syl3anc", "tsg yg zbg og0"),
        ("cb", "mpjaodan", "cb1 cb2 og1"),
    ] + lift("adantr", ("h", H), [("ts", "R e. Toset"), ("x", "X e. B"),
                                  ("zb", ".0. e. B")]) + [
        ("oh0", "tosleorgt", "b l s", f"|- ( ( R e. Toset /\\ X e. B /\\ "
         f".0. e. B ) -> ( X .<_ .0. \\/ .0. {LT} X ) )"),
        ("oh1", "syl3anc", "tsh xh zbh oh0"),
        ("cw", "mpjaodan", "cb ca oh1"),
        ("fw", "ex", "cw"),
        # Converse.
        ("pr", "adantr", "r", f"|- ( {CP} -> R e. oRing )"),
        ("px", "adantr", "x", f"|- ( {CP} -> X e. B )"),
        ("py", "adantr", "y", f"|- ( {CP} -> Y e. B )"),
        ("ph1", "simprl", "", f"|- ( {CP} -> .0. .<_ X )"),
        ("ph2", "simprr", "", f"|- ( {CP} -> .0. .<_ Y )"),
        ("pm0", "orngmul", "b l z t", "|- ( ( R e. oRing /\\ ( X e. B /\\ "
         f".0. .<_ X ) /\\ ( Y e. B /\\ .0. .<_ Y ) ) -> .0. .<_ {XY} )"),
        ("pm", "syl122anc", "pr px ph1 py ph2 pm0"),
        ("p", "ex", "pm"),
        ("qr", "adantr", "r", f"|- ( {CN} -> R e. oRing )"),
        ("qx", "adantr", "x", f"|- ( {CN} -> X e. B )"),
        ("qy", "adantr", "y", f"|- ( {CN} -> Y e. B )"),
        ("qh1", "simprl", "", f"|- ( {CN} -> X .<_ .0. )"),
        ("qh2", "simprr", "", f"|- ( {CN} -> Y .<_ .0. )"),
        ("qm", "orngmulge0n", "b t z l qr qx qy qh1 qh2",
         f"|- ( {CN} -> .0. .<_ {XY} )"),
        ("q", "ex", "qm"),
        ("bw", "jaod", "p q"),
        ("qed", "impbid", "fw bw"),
    ],
)

ALL = [orngmulge0bi]
