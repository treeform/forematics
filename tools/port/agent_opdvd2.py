"""Divisibility in a division ring, from Mathlib."""
AUTHOR = "opus"
GZDVD = "Mathlib.Algebra.GroupWithZero.Divisibility"
UN = "( Unit ` R )"
C0 = "( ph /\\ X = .0. )"
C1 = "( ph /\\ -. X = .0. )"
RHS = "( X = .0. -> Y = .0. )"

drngdvdsr = dict(
    label="drngdvdsr", lean="GroupWithZero.dvd__iff", module=GZDVD,
    text="In a division ring, an element divides another iff the second is "
    "zero whenever the first is.  Compare ~ dvdsr02 .",
    hyps=[
        ("b", "|- B = ( Base ` R )"),
        ("0", "|- .0. = ( 0g ` R )"),
        ("d", "|- .|| = ( ||r ` R )"),
        ("r", "|- ( ph -> R e. DivRing )"),
        ("x", "|- ( ph -> X e. B )"),
        ("y", "|- ( ph -> Y e. B )"),
    ],
    concl=f"|- ( ph -> ( X .|| Y <-> {RHS} ) )",
    steps=[
        ("rr0", "drngring", "", "|- ( R e. DivRing -> R e. Ring )"),
        ("rr", "syl", "r rr0"),
        ("a1", "breq1", "", "|- ( X = .0. -> ( X .|| Y <-> .0. .|| Y ) )"),
        ("a2", "adantl", "a1", f"|- ( {C0} -> ( X .|| Y <-> .0. .|| Y ) )"),
        ("a3", "dvdsr02", "b d 0", "|- ( ( R e. Ring /\\ Y e. B ) -> "
         "( .0. .|| Y <-> Y = .0. ) )"),
        ("a4", "syl2anc", "rr y a3"),
        ("a5", "adantr", "a4", f"|- ( {C0} -> ( .0. .|| Y <-> Y = .0. ) )"),
        ("a6", "biimt", "", f"|- ( X = .0. -> ( Y = .0. <-> {RHS} ) )"),
        ("a7", "adantl", "a6", f"|- ( {C0} -> ( Y = .0. <-> {RHS} ) )"),
        ("ca", "3bitrd", "a2 a5 a7"),
        ("u", "eqid", "", f"|- {UN} = {UN}"),
        ("br", "adantr", "rr", f"|- ( {C1} -> R e. Ring )"),
        ("bd", "adantr", "r", f"|- ( {C1} -> R e. DivRing )"),
        ("bx", "adantr", "x", f"|- ( {C1} -> X e. B )"),
        ("by", "adantr", "y", f"|- ( {C1} -> Y e. B )"),
        ("bz", "simpr", "", f"|- ( {C1} -> -. X = .0. )"),
        ("bne", "neqned", "bz"),
        ("du0", "drngunit", "b u 0", f"|- ( R e. DivRing -> ( X e. {UN} <-> "
         "( X e. B /\\ X =/= .0. ) ) )"),
        ("du", "syl", "bd du0"),
        ("bu", "mpbir2and", "bx bne du"),
        ("s0", "unitdvdsr", "b d u", f"|- ( ( R e. Ring /\\ X e. {UN} /\\ "
         "Y e. B ) -> X .|| Y )"),
        ("s", "syl3anc", "br bu by s0"),
        ("im0", "pm2.21", "", f"|- ( -. X = .0. -> {RHS} )"),
        ("im", "syl", "bz im0"),
        ("cb", "2thd", "s im"),
        ("qed", "pm2.61dan", "ca cb"),
    ],
)

ALL = [drngdvdsr]
