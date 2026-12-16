"""Divisibility of powers and divisibility in the opposite ring.

set.mm's ` X ( ||r `` R ) Y ` means ` E. z e. B ( z .x. X ) = Y ` , which is
Mathlib's ` RightDvd ` ; Mathlib's Dvd puts the multiplier on the right.
"""
AUTHOR = "opus"
DBASIC = "Mathlib.Algebra.Divisibility.Basic"
DUNITS = "Mathlib.Algebra.Divisibility.Units"
HYPS = {
    "b": "|- B = ( Base ` R )",
    "d": "|- .|| = ( ||r ` R )",
    "t": "|- .x. = ( .r ` R )",
    "u": "|- U = ( Unit ` R )",
    "e": "|- .^ = ( .g ` ( mulGrp ` R ) )",
    "o": "|- O = ( oppR ` R )",
    "do": "|- .|| = ( ||r ` O )",
}
MG = "( mulGrp ` R )"
ONE = "( 1r ` R )"


def thm(label, lean, module, text, hyps, concl, steps, dvlines=()):
    """Packs one theorem."""
    out = dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(h, HYPS[h]) for h in hyps.split()],
        concl=concl, steps=steps,
    )
    if dvlines:
        out["dvlines"] = list(dvlines)
    return out


A = "( R e. CRing /\\ X .|| Y /\\ ( M e. NN0 /\\ N e. NN0 /\\ M <_ N ) )"
dvdsrexple2 = thm(
    "dvdsrexple2", "pow__dvd__pow__of__dvd__of__le", DBASIC,
    "In a commutative ring, if ` X ` divides ` Y ` , a power of ` X ` "
    "divides every higher power of ` Y ` .  Compare ~ dvdsrexple and "
    "~ dvdsrexp2 .",
    "b d e", f"|- ( {A} -> ( M .^ X ) .|| ( N .^ Y ) )",
    [
        ("c", "simp1", "", f"|- ( {A} -> R e. CRing )"),
        ("h", "simp2", "", f"|- ( {A} -> X .|| Y )"),
        ("t3", "simp3", "", f"|- ( {A} -> ( M e. NN0 /\\ N e. NN0 /\\ "
         "M <_ N ) )"),
        ("nn", "simp32", "", f"|- ( {A} -> N e. NN0 )"),
        ("r0", "crngring", "", "|- ( R e. CRing -> R e. Ring )"),
        ("r", "syl", "c r0"),
        ("x0", "dvdsrcl", "b d", "|- ( X .|| Y -> X e. B )"),
        ("x", "syl", "h x0"),
        ("a0", "dvdsrexple", "b d e", "|- ( ( R e. Ring /\\ X e. B /\\ "
         "( M e. NN0 /\\ N e. NN0 /\\ M <_ N ) ) -> ( M .^ X ) .|| "
         "( N .^ X ) )"),
        ("a", "syl3anc", "r x t3 a0"),
        ("b0", "dvdsrexp2", "b d e", "|- ( ( R e. CRing /\\ X .|| Y /\\ "
         "N e. NN0 ) -> ( N .^ X ) .|| ( N .^ Y ) )"),
        ("bb", "syl3anc", "c h nn b0"),
        ("t0", "dvdsrtr", "b d", "|- ( ( R e. Ring /\\ ( M .^ X ) .|| "
         "( N .^ X ) /\\ ( N .^ X ) .|| ( N .^ Y ) ) -> ( M .^ X ) .|| "
         "( N .^ Y ) )"),
        ("qed", "syl3anc", "r a bb t0"),
    ],
)

A = "( R e. CRing /\\ X e. B /\\ N e. NN0 )"
C0 = f"( {A} /\\ N = 0 )"
C1 = f"( {A} /\\ -. N = 0 )"
RHS = "( N =/= 0 \\/ X e. U )"
dvdsrexpselfb = thm(
    "dvdsrexpselfb", "dvd__pow__self__iff", DUNITS,
    "In a commutative ring, an element divides its ` N ` -th power iff "
    "` N ` is nonzero or the element is a unit.  Compare ~ dvdsrexpself .",
    "b d u e", f"|- ( {A} -> ( X .|| ( N .^ X ) <-> {RHS} ) )",
    [
        ("mg", "eqid", "", f"|- {MG} = {MG}"),
        ("mb", "mgpbas", "mg b", f"|- B = ( Base ` {MG} )"),
        ("on", "eqid", "", f"|- {ONE} = {ONE}"),
        ("o", "ringidval", "mg on", f"|- {ONE} = ( 0g ` {MG} )"),
        ("ac", "simpl1", "", f"|- ( {C0} -> R e. CRing )"),
        ("ax", "simpl2", "", f"|- ( {C0} -> X e. B )"),
        ("an", "simpr", "", f"|- ( {C0} -> N = 0 )"),
        ("p0", "oveq1", "", "|- ( N = 0 -> ( N .^ X ) = ( 0 .^ X ) )"),
        ("p1", "syl", "an p0"),
        ("z0", "mulg0", "mb o e", f"|- ( X e. B -> ( 0 .^ X ) = {ONE} )"),
        ("z1", "syl", "ax z0"),
        ("p2", "eqtrd", "p1 z1"),
        ("p3", "breq2d", "p2", f"|- ( {C0} -> ( X .|| ( N .^ X ) <-> "
         f"X .|| {ONE} ) )"),
        ("cu0", "crngunit", "u on d", f"|- ( R e. CRing -> ( X e. U <-> "
         f"X .|| {ONE} ) )"),
        ("cu", "syl", "ac cu0"),
        ("p4", "bitr4d", "p3 cu"),
        ("nn0", "nne", "", "|- ( -. N =/= 0 <-> N = 0 )"),
        ("nn1", "sylibr", "an nn0"),
        ("bo0", "biorf", "", f"|- ( -. N =/= 0 -> ( X e. U <-> {RHS} ) )"),
        ("bo", "syl", "nn1 bo0"),
        ("ca", "bitrd", "p4 bo"),
        ("bc", "simpl1", "", f"|- ( {C1} -> R e. CRing )"),
        ("bx", "simpl2", "", f"|- ( {C1} -> X e. B )"),
        ("bn", "simpl3", "", f"|- ( {C1} -> N e. NN0 )"),
        ("bz", "simpr", "", f"|- ( {C1} -> -. N = 0 )"),
        ("bne", "neqned", "bz"),
        ("bnn0", "elnnne0", "", "|- ( N e. NN <-> ( N e. NN0 /\\ "
         "N =/= 0 ) )"),
        ("bnn", "sylanbrc", "bn bne bnn0"),
        ("r0", "crngring", "", "|- ( R e. CRing -> R e. Ring )"),
        ("br", "syl", "bc r0"),
        ("s0", "dvdsrexpself", "b d e", "|- ( ( R e. Ring /\\ X e. B /\\ "
         "N e. NN ) -> X .|| ( N .^ X ) )"),
        ("s", "syl3anc", "br bx bnn s0"),
        ("or0", "orc", "", f"|- ( N =/= 0 -> {RHS} )"),
        ("or", "syl", "bne or0"),
        ("cb", "2thd", "s or"),
        ("qed", "pm2.61dan", "ca cb"),
    ],
)

opprdvds = thm(
    "opprdvds", "op__rightDvd__op__iff", DBASIC,
    "Divisibility in the opposite ring is divisibility with the multiplier "
    "on the right.  Here ` .|| ` , like every ` ||r ` relation, is "
    "Mathlib's RightDvd, and the right side is Mathlib's Dvd in ` R ` .  "
    "Compare ~ dvdsr2 .",
    "b t o do",
    "|- ( X e. B -> ( X .|| Y <-> E. z e. B ( X .x. z ) = Y ) )",
    [
        ("ob", "opprbas", "o b", "|- B = ( Base ` O )"),
        ("mo", "eqid", "", "|- ( .r ` O ) = ( .r ` O )"),
        ("d", "dvdsr2", "ob do mo", "|- ( X e. B -> ( X .|| Y <-> "
         "E. z e. B ( z ( .r ` O ) X ) = Y ) )"),
        ("m", "opprmul", "b t o mo", "|- ( z ( .r ` O ) X ) = "
         "( X .x. z )"),
        ("m2", "eqeq1i", "m", "|- ( ( z ( .r ` O ) X ) = Y <-> "
         "( X .x. z ) = Y )"),
        ("m3", "rexbii", "m2", "|- ( E. z e. B ( z ( .r ` O ) X ) = Y "
         "<-> E. z e. B ( X .x. z ) = Y )"),
        ("qed", "bitrdi", "d m3"),
    ],
    [f"$d z {v} $." for v in "B O R X Y .x. .||".split()],
)

ALL = [dvdsrexple2, dvdsrexpselfb, opprdvds]
