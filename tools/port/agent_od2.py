"""Order of a multiple and prime power orders (Mathlib OrderOfElement)."""
AUTHOR = "opus"
OOE = "Mathlib.GroupTheory.OrderOfElement"
NAMES = {
    "b": "|- X = ( Base ` G )",
    "o": "|- O = ( od ` G )",
    "t": "|- .x. = ( .g ` G )",
    "z": "|- .0. = ( 0g ` G )",
    "c": "|- Y = ( Base ` H )",
    "p": "|- P = ( od ` H )",
    "u": "|- .xb = ( .g ` H )",
    "y": "|- .0b = ( 0g ` H )",
}
OA = "( O ` A )"
G3 = "( G e. Grp /\\ A e. X /\\ N e. ZZ )"
NA = "( N .x. A )"
ONA = f"( O ` {NA} )"
GD = f"( {OA} gcd N )"


def thm(label, lean, text, hyps, concl, steps, dv=None):
    """Packs one theorem with hypotheses named by single letters."""
    out = dict(
        label=label, lean=lean, module=OOE, text=text,
        hyps=[(c, NAMES[c]) for c in hyps], concl=concl, steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


def divsteps(ph, nz):
    """Steps proving the order of ` N .x. A ` as a quotient under ` ph `."""
    return [
        ("g3", "simpl", "", f"|- ( {ph} -> {G3} )"),
        ("g", "simpl1", "", f"|- ( {ph} -> G e. Grp )"),
        ("a", "simpl2", "", f"|- ( {ph} -> A e. X )"),
        ("n", "simpl3", "", f"|- ( {ph} -> N e. ZZ )"),
        ("m0", "odmulg", "b o t", f"|- ( {G3} -> {OA} = "
         f"( ( N gcd {OA} ) x. {ONA} ) )"),
        ("m", "syl", "g3 m0"),
        ("c0", "odcl", "b o", f"|- ( A e. X -> {OA} e. NN0 )"),
        ("c", "syl", "a c0"),
        ("cz", "nn0zd", "c"),
        ("gc0", "gcdcom", "", f"|- ( ( {OA} e. ZZ /\\ N e. ZZ ) -> "
         f"{GD} = ( N gcd {OA} ) )"),
        ("gc", "syl2anc", "cz n gc0"),
        ("gm", "oveq1d", "gc", f"|- ( {ph} -> ( {GD} x. {ONA} ) = "
         f"( ( N gcd {OA} ) x. {ONA} ) )"),
        ("e", "eqtr4d", "gm m"),
    ] + nz + [
        ("dn0", "gcdn0cl", "", f"|- ( ( ( {OA} e. ZZ /\\ N e. ZZ ) /\\ "
         f"-. ( {OA} = 0 /\\ N = 0 ) ) -> {GD} e. NN )"),
        ("dn", "syl21anc", "cz n nz dn0"),
        ("dc", "nncnd", "dn"),
        ("d0", "nnne0d", "dn"),
        ("na0", "mulgcl", "b t", f"|- ( ( G e. Grp /\\ N e. ZZ /\\ "
         f"A e. X ) -> {NA} e. X )"),
        ("na", "syl3anc", "g n a na0"),
        ("oc0", "odcl", "b o", f"|- ( {NA} e. X -> {ONA} e. NN0 )"),
        ("oc", "syl", "na oc0"),
        ("occ", "nn0cnd", "oc"),
        ("ocA", "nn0cnd", "c"),
        ("dv", "divmuld", "ocA dc occ d0"),
        ("r", "mpbird", "e dv"),
        ("qed", "eqcomd", "r"),
    ]


PZ = f"( {G3} /\\ N =/= 0 )"
DIV = f"( {OA} / {GD} )"

odmulgdiv = thm(
    "odmulgdiv", "orderOf__pow'",
    "The order of a nonzero multiple ` N ` of a group element is the order "
    "of the element divided by its greatest common divisor with ` N ` .  "
    "Stated for integers, so it also covers orderOf__zpow' .  "
    "Compare ~ odmulg .",
    "bot", f"|- ( {PZ} -> {ONA} = {DIV} )",
    divsteps(PZ, [
        ("n0", "simpr", "", f"|- ( {PZ} -> N =/= 0 )"),
        ("nn", "neneqd", "n0"),
        ("nz", "intnand", "nn", f"|- ( {PZ} -> -. ( {OA} = 0 /\\ "
         "N = 0 ) )"),
    ]),
)

PF = f"( {G3} /\\ {OA} e. NN )"

odmulgdivnn = thm(
    "odmulgdivnn", "IsOfFinOrder.orderOf__pow",
    "The order of a multiple of a group element of finite order is the "
    "order of the element divided by its greatest common divisor with the "
    "multiplier.  Stated for integers.  Compare ~ odmulgdiv .",
    "bot", f"|- ( {PF} -> {ONA} = {DIV} )",
    divsteps(PF, [
        ("on", "simpr", "", f"|- ( {PF} -> {OA} e. NN )"),
        ("o0", "nnne0d", "on"),
        ("nn", "neneqd", "o0"),
        ("nz", "intnanrd", "nn", f"|- ( {PF} -> -. ( {OA} = 0 /\\ "
         "N = 0 ) )"),
    ]),
)

PD = f"( ( G e. Grp /\\ A e. X /\\ N e. NN ) /\\ N || {OA} )"

odmulgdvds = thm(
    "odmulgdvds", "orderOf__pow__of__dvd",
    "The order of a multiple of a group element by a positive divisor ` N ` "
    "of its order is the order divided by ` N ` .",
    "bot", f"|- ( {PD} -> {ONA} = ( {OA} / N ) )",
    [
        ("g", "simpl1", "", f"|- ( {PD} -> G e. Grp )"),
        ("a", "simpl2", "", f"|- ( {PD} -> A e. X )"),
        ("nn", "simpl3", "", f"|- ( {PD} -> N e. NN )"),
        ("n", "nnzd", "nn"),
        ("n0", "nnne0d", "nn"),
        ("g3", "3jca", "g a n"),
        ("d0", "odmulgdiv", "b o t", f"|- ( {PZ} -> {ONA} = {DIV} )"),
        ("d", "syl2anc", "g3 n0 d0"),
        ("c0", "odcl", "b o", f"|- ( A e. X -> {OA} e. NN0 )"),
        ("c", "syl", "a c0"),
        ("cz", "nn0zd", "c"),
        ("gc0", "gcdcom", "", f"|- ( ( {OA} e. ZZ /\\ N e. ZZ ) -> "
         f"{GD} = ( N gcd {OA} ) )"),
        ("gc", "syl2anc", "cz n gc0"),
        ("gz0", "gcdzeq", "", f"|- ( ( N e. NN /\\ {OA} e. ZZ ) -> "
         f"( ( N gcd {OA} ) = N <-> N || {OA} ) )"),
        ("gz", "syl2anc", "nn cz gz0"),
        ("dv", "simpr", "", f"|- ( {PD} -> N || {OA} )"),
        ("ge", "mpbird", "dv gz"),
        ("gg", "eqtrd", "gc ge"),
        ("go", "oveq2d", "gg", f"|- ( {PD} -> {DIV} = ( {OA} / N ) )"),
        ("qed", "eqtrd", "d go"),
    ],
)

PO = (f"( ( G e. Grp /\\ A e. X /\\ N e. NN ) /\\ ( {OA} e. NN /\\ "
      f"N || {OA} ) )")
M = f"( {OA} / N )"

odmulgdivod = thm(
    "odmulgdivod", "orderOf__pow__orderOf__div",
    "If ` N ` divides the finite order of a group element, the multiple by "
    "the order divided by ` N ` has order ` N ` .  Compare ~ odmulgdvds .",
    "bot", f"|- ( {PO} -> ( O ` ( {M} .x. A ) ) = N )",
    [
        ("g", "simpl1", "", f"|- ( {PO} -> G e. Grp )"),
        ("a", "simpl2", "", f"|- ( {PO} -> A e. X )"),
        ("nn", "simpl3", "", f"|- ( {PO} -> N e. NN )"),
        ("on", "simprl", "", f"|- ( {PO} -> {OA} e. NN )"),
        ("dv", "simprr", "", f"|- ( {PO} -> N || {OA} )"),
        ("mn0", "nndivdvds", "", f"|- ( ( {OA} e. NN /\\ N e. NN ) -> "
         f"( N || {OA} <-> {M} e. NN ) )"),
        ("mnb", "syl2anc", "on nn mn0"),
        ("mn", "mpbid", "dv mnb"),
        ("oc", "nncnd", "on"),
        ("nc", "nncnd", "nn"),
        ("o0", "nnne0d", "on"),
        ("n0", "nnne0d", "nn"),
        ("dd", "ddcand", "oc nc o0 n0"),
        ("md0", "nndivdvds", "", f"|- ( ( {OA} e. NN /\\ {M} e. NN ) -> "
         f"( {M} || {OA} <-> ( {OA} / {M} ) e. NN ) )"),
        ("mdb", "syl2anc", "on mn md0"),
        ("en", "eqeltrd", "dd nn"),
        ("md", "mpbird", "en mdb"),
        ("gam", "3jca", "g a mn"),
        ("r0", "odmulgdvds", "b o t", f"|- ( ( ( G e. Grp /\\ A e. X /\\ "
         f"{M} e. NN ) /\\ {M} || {OA} ) -> ( O ` ( {M} .x. A ) ) = "
         f"( {OA} / {M} ) )"),
        ("r", "syl2anc", "gam md r0"),
        ("qed", "eqtrd", "r dd"),
    ],
)

PB = "( P ` B )"
HB = "( ( G e. Mnd /\\ A e. X ) /\\ ( H e. Mnd /\\ B e. Y ) )"
HX = f"( {HB} /\\ x e. NN0 )"
XA = "( x .x. A )"
XB = "( x .xb B )"

odeqodb = thm(
    "odeqodb", "orderOf__eq__orderOf__iff",
    "Two elements of monoids have the same order exactly when the same "
    "multipliers send them to the identity.  Compare ~ oddvdsnn0 .",
    "botzcpuy", f"|- ( {HB} -> ( {OA} = {PB} <-> A. x e. NN0 ( {XA} = .0. "
    f"<-> {XB} = .0b ) ) )",
    [
        ("ea", "simplr", "", f"|- ( {HB} -> A e. X )"),
        ("eb", "simprr", "", f"|- ( {HB} -> B e. Y )"),
        ("ca0", "odcl", "b o", f"|- ( A e. X -> {OA} e. NN0 )"),
        ("ca", "syl", "ea ca0"),
        ("cb0", "odcl", "c p", f"|- ( B e. Y -> {PB} e. NN0 )"),
        ("cb", "syl", "eb cb0"),
        ("x0", "dvdsext", "", f"|- ( ( {OA} e. NN0 /\\ {PB} e. NN0 ) -> "
         f"( {OA} = {PB} <-> A. x e. NN0 ( {OA} || x <-> {PB} || x ) ) )"),
        ("x", "syl2anc", "ca cb x0"),
        ("ig", "simplll", "", f"|- ( {HX} -> G e. Mnd )"),
        ("ia", "simpllr", "", f"|- ( {HX} -> A e. X )"),
        ("ih", "simplrl", "", f"|- ( {HX} -> H e. Mnd )"),
        ("ib", "simplrr", "", f"|- ( {HX} -> B e. Y )"),
        ("ix", "simpr", "", f"|- ( {HX} -> x e. NN0 )"),
        ("va0", "oddvdsnn0", "b o t z", f"|- ( ( G e. Mnd /\\ A e. X /\\ "
         f"x e. NN0 ) -> ( {OA} || x <-> {XA} = .0. ) )"),
        ("va", "syl3anc", "ig ia ix va0"),
        ("vb0", "oddvdsnn0", "c p u y", f"|- ( ( H e. Mnd /\\ B e. Y /\\ "
         f"x e. NN0 ) -> ( {PB} || x <-> {XB} = .0b ) )"),
        ("vb", "syl3anc", "ih ib ix vb0"),
        ("v", "bibi12d", "va vb"),
        ("r", "ralbidva", "v"),
        ("qed", "bitrd", "x r"),
    ],
    ["$d x A $.", "$d x B $.", "$d x G $.", "$d x H $.", "$d x O $.",
     "$d x P $.", "$d x X $.", "$d x Y $.", "$d x .x. $.", "$d x .xb $.",
     "$d x .0. $.", "$d x .0b $."],
)

Q = "( P ^ ( N + 1 ) )"
PN = "( P ^ N )"
PC = "( G e. Mnd /\\ A e. X /\\ P e. Prime )"
PP = (f"( {PC} /\\ ( N e. NN0 /\\ ( {PN} .x. A ) =/= .0. /\\ "
      f"( {Q} .x. A ) = .0. ) )")
PK = f"( {PP} /\\ n e. NN0 )"
CK = f"( {PK} /\\ ( n <_ ( N + 1 ) /\\ {OA} = ( P ^ n ) ) )"

odeqprmpw = thm(
    "odeqprmpw", "orderOf__eq__prime__pow",
    "If the multiple of a monoid element by ` ( P ^ N ) ` is not the "
    "identity but the multiple by ` ( P ^ ( N + 1 ) ) ` is, for a prime "
    "` P ` , then its order is ` ( P ^ ( N + 1 ) ) ` .",
    "botz", f"|- ( {PP} -> {OA} = {Q} )",
    [
        ("g", "simpl1", "", f"|- ( {PP} -> G e. Mnd )"),
        ("a", "simpl2", "", f"|- ( {PP} -> A e. X )"),
        ("p", "simpl3", "", f"|- ( {PP} -> P e. Prime )"),
        ("n", "simpr1", "", f"|- ( {PP} -> N e. NN0 )"),
        ("ne", "simpr2", "", f"|- ( {PP} -> ( {PN} .x. A ) =/= .0. )"),
        ("q1", "simpr3", "", f"|- ( {PP} -> ( {Q} .x. A ) = .0. )"),
        ("pn0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p pn0"),
        ("n1a", "peano2nn0", "", "|- ( N e. NN0 -> ( N + 1 ) e. NN0 )"),
        ("n1", "syl", "n n1a"),
        ("qn", "nnexpcld", "pn n1"),
        ("qn0", "nnnn0d", "qn"),
        ("od0", "oddvdsnn0", "b o t z", f"|- ( ( G e. Mnd /\\ A e. X /\\ "
         f"{Q} e. NN0 ) -> ( {OA} || {Q} <-> ( {Q} .x. A ) = .0. ) )"),
        ("odv", "syl3anc", "g a qn0 od0"),
        ("odq", "mpbird", "q1 odv"),
        ("l0", "odlem2", "b o t z", f"|- ( ( A e. X /\\ {Q} e. NN /\\ "
         f"( {Q} .x. A ) = .0. ) -> {OA} e. ( 1 ... {Q} ) )"),
        ("l1", "syl3anc", "a qn q1 l0"),
        ("l2", "elfznn", "", f"|- ( {OA} e. ( 1 ... {Q} ) -> {OA} e. NN )"),
        ("on", "syl", "l1 l2"),
        ("w0", "dvdsprmpweqle", "", f"|- ( ( P e. Prime /\\ {OA} e. NN /\\ "
         f"( N + 1 ) e. NN0 ) -> ( {OA} || {Q} -> E. n e. NN0 ( "
         f"n <_ ( N + 1 ) /\\ {OA} = ( P ^ n ) ) ) )"),
        ("w", "syl3anc", "p on n1 w0"),
        ("ex1", "mpd", "odq w"),
        ("kp", "ad2antrr", "p", f"|- ( {CK} -> P e. Prime )",),
        ("kp1", "syl", "kp pn0"),
        ("kpz", "nnzd", "kp1"),
        ("kn", "simplr", "", f"|- ( {CK} -> n e. NN0 )"),
        ("kN", "ad2antrr", "n", f"|- ( {CK} -> N e. NN0 )"),
        ("kNz", "nn0zd", "kN"),
        ("knz", "nn0zd", "kn"),
        ("ku0", "eluz", "", "|- ( ( n e. ZZ /\\ N e. ZZ ) -> "
         "( N e. ( ZZ>= ` n ) <-> n <_ N ) )"),
        ("ku1", "syl2anc", "knz kNz ku0"),
        ("ku", "biimprd", "ku1"),
        ("ke0", "dvdsexp", "", "|- ( ( P e. ZZ /\\ n e. NN0 /\\ "
         f"N e. ( ZZ>= ` n ) ) -> ( P ^ n ) || {PN} )"),
        ("ke1", "3expia", "ke0"),
        ("ke", "syl2anc", "kpz kn ke1"),
        ("kd", "syld", "ku ke"),
        ("ko", "simprr", "", f"|- ( {CK} -> {OA} = ( P ^ n ) )"),
        ("kb", "breq1d", "ko", f"|- ( {CK} -> ( {OA} || {PN} <-> "
         f"( P ^ n ) || {PN} ) )"),
        ("kd2", "sylibrd", "kd kb"),
        ("kg", "ad2antrr", "g", f"|- ( {CK} -> G e. Mnd )"),
        ("ka", "ad2antrr", "a", f"|- ( {CK} -> A e. X )"),
        ("kpn", "nnexpcld", "kp1 kN"),
        ("kpn0", "nnnn0d", "kpn"),
        ("kv0", "oddvdsnn0", "b o t z", f"|- ( ( G e. Mnd /\\ A e. X /\\ "
         f"{PN} e. NN0 ) -> ( {OA} || {PN} <-> ( {PN} .x. A ) = .0. ) )"),
        ("kv", "syl3anc", "kg ka kpn0 kv0"),
        ("kd3", "sylibd", "kd2 kv"),
        ("kne", "ad2antrr", "ne", f"|- ( {CK} -> ( {PN} .x. A ) =/= .0. )"),
        ("kne2", "neneqd", "kne"),
        ("knl", "mtod", "kne2 kd3"),
        ("knr", "nn0red", "kn"),
        ("kNr", "nn0red", "kN"),
        ("klt0", "ltnled", "kNr knr"),
        ("klt", "mpbird", "knl klt0"),
        ("kp10", "nn0ltp1le", "", "|- ( ( N e. NN0 /\\ n e. NN0 ) -> "
         "( N < n <-> ( N + 1 ) <_ n ) )"),
        ("kp11", "syl2anc", "kN kn kp10"),
        ("kge", "mpbid", "klt kp11"),
        ("kle", "simprl", "", f"|- ( {CK} -> n <_ ( N + 1 ) )"),
        ("kN1", "peano2nn0", "", "|- ( N e. NN0 -> ( N + 1 ) e. NN0 )"),
        ("kN1a", "syl", "kN kN1"),
        ("kN1r", "nn0red", "kN1a"),
        ("ktr", "letri3d", "knr kN1r"),
        ("keq", "mpbir2and", "kle kge ktr"),
        ("kpw", "oveq2d", "keq", f"|- ( {CK} -> ( P ^ n ) = {Q} )"),
        ("kfin", "eqtrd", "ko kpw"),
        ("kex", "ex", "kfin"),
        ("rl", "rexlimdva", "kex"),
        ("qed", "mpd", "ex1 rl"),
    ],
    ["$d n A $.", "$d n G $.", "$d n N $.", "$d n O $.", "$d n P $.",
     "$d n X $.", "$d n .x. $.", "$d n .0. $."],
)

EK = f"E. k e. NN0 {OA} = ( P ^ k )"
EM = "E. m e. NN0 ( ( P ^ m ) .x. A ) = .0."
FK = f"( {PC} /\\ k e. NN0 )"
FM = f"( ( {PC} /\\ m e. NN0 ) /\\ ( ( P ^ m ) .x. A ) = .0. )"
DVKM = []
for _v in ["A", "G", "O", "P", "X", ".x.", ".0."]:
    DVKM += [f"$d k {_v} $.", f"$d m {_v} $."]

odprmpwb = thm(
    "odprmpwb", "exists__orderOf__eq__prime__pow__iff",
    "The order of a monoid element is a power of the prime ` P ` exactly "
    "when some multiple of it by a power of ` P ` is the identity.",
    "botz", f"|- ( {PC} -> ( {EK} <-> {EM} ) )",
    [
        ("fa", "simpl2", "", f"|- ( {FK} -> A e. X )"),
        ("fk", "simpr", "", f"|- ( {FK} -> k e. NN0 )"),
        ("fd0", "odid", "b o t z", f"|- ( A e. X -> ( {OA} .x. A ) = .0. )"),
        ("fd", "syl", "fa fd0"),
        ("fs0", "oveq1", "", f"|- ( {OA} = ( P ^ k ) -> ( {OA} .x. A ) = "
         "( ( P ^ k ) .x. A ) )"),
        ("fs", "eqeq1d", "fs0", f"|- ( {OA} = ( P ^ k ) -> ( ( {OA} .x. A ) "
         "= .0. <-> ( ( P ^ k ) .x. A ) = .0. ) )"),
        ("f1", "syl5ibcom", "fd fs"),
        ("fm0", "oveq2", "", "|- ( m = k -> ( P ^ m ) = ( P ^ k ) )"),
        ("fm1", "oveq1d", "fm0", "|- ( m = k -> ( ( P ^ m ) .x. A ) = "
         "( ( P ^ k ) .x. A ) )"),
        ("fm", "eqeq1d", "fm1", "|- ( m = k -> ( ( ( P ^ m ) .x. A ) = .0. "
         "<-> ( ( P ^ k ) .x. A ) = .0. ) )"),
        ("fr0", "rspcev", "fm", f"|- ( ( k e. NN0 /\\ ( ( P ^ k ) .x. A ) "
         f"= .0. ) -> {EM} )"),
        ("fr", "sylan", "fk fr0", f"|- ( ( {FK} /\\ ( ( P ^ k ) .x. A ) = "
         f".0. ) -> {EM} )"),
        ("fr2", "ex", "fr"),
        ("f2", "syld", "f1 fr2"),
        ("fw", "rexlimdva", "f2"),
        ("bg", "simpll1", "", f"|- ( {FM} -> G e. Mnd )"),
        ("ba", "simpll2", "", f"|- ( {FM} -> A e. X )"),
        ("bp", "simpll3", "", f"|- ( {FM} -> P e. Prime )"),
        ("bm", "simplr", "", f"|- ( {FM} -> m e. NN0 )"),
        ("bz", "simpr", "", f"|- ( {FM} -> ( ( P ^ m ) .x. A ) = .0. )"),
        ("bpn0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("bpn", "syl", "bp bpn0"),
        ("bq", "nnexpcld", "bpn bm"),
        ("bq0", "nnnn0d", "bq"),
        ("bv0", "oddvdsnn0", "b o t z", f"|- ( ( G e. Mnd /\\ A e. X /\\ "
         f"( P ^ m ) e. NN0 ) -> ( {OA} || ( P ^ m ) <-> "
         "( ( P ^ m ) .x. A ) = .0. ) )"),
        ("bv", "syl3anc", "bg ba bq0 bv0"),
        ("bd", "mpbird", "bz bv"),
        ("bl0", "odlem2", "b o t z", f"|- ( ( A e. X /\\ ( P ^ m ) e. NN /\\ "
         f"( ( P ^ m ) .x. A ) = .0. ) -> {OA} e. ( 1 ... ( P ^ m ) ) )"),
        ("bl1", "syl3anc", "ba bq bz bl0"),
        ("bl2", "elfznn", "", f"|- ( {OA} e. ( 1 ... ( P ^ m ) ) -> "
         f"{OA} e. NN )"),
        ("bon", "syl", "bl1 bl2"),
        ("bw0", "dvdsprmpweqle", "", f"|- ( ( P e. Prime /\\ {OA} e. NN /\\ "
         f"m e. NN0 ) -> ( {OA} || ( P ^ m ) -> E. k e. NN0 ( k <_ m /\\ "
         f"{OA} = ( P ^ k ) ) ) )"),
        ("bw", "syl3anc", "bp bon bm bw0"),
        ("bx", "mpd", "bd bw"),
        ("bs", "simpr", "", f"|- ( ( k <_ m /\\ {OA} = ( P ^ k ) ) -> "
         f"{OA} = ( P ^ k ) )"),
        ("bs2", "reximi", "bs", f"|- ( E. k e. NN0 ( k <_ m /\\ "
         f"{OA} = ( P ^ k ) ) -> {EK} )"),
        ("by", "syl", "bx bs2"),
        ("bex", "ex", "by"),
        ("bw2", "rexlimdva", "bex"),
        ("qed", "impbid", "fw bw2"),
    ],
    DVKM + ["$d k m $."],
)

ALL = [
    odmulgdiv, odmulgdivnn, odmulgdvds, odmulgdivod, odeqodb, odeqprmpw,
    odprmpwb,
]
