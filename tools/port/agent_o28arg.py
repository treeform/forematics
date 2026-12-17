"""The argument ` Im ` ( log ` A ) ` of a nonzero complex number: as an
arcsine or arccosine, when it equals pi/2, -pi/2 or pi, and when its absolute
value is below pi/2."""
AUTHOR = "opus"
MARG = "Mathlib.Analysis.SpecialFunctions.Complex.Arg"

H = "( _pi / 2 )"
IH = f"( -u {H} [,] {H} )"
OH = f"( -u {H} (,) {H} )"
NZ = "( A e. CC /\\ A =/= 0 )"
G = "( Im ` ( log ` A ) )"
RA = "( Re ` A )"
IA = "( Im ` A )"
AA = "( abs ` A )"
RQ = f"( {RA} / {AA} )"
IQ = f"( {IA} / {AA} )"


def thm(label, lean, text, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=MARG, text=text, hyps=[],
        concl=concl, steps=steps,
    )


P3 = f"( A e. CC /\\ A =/= 0 /\\ 0 <_ {RA} )"
argasin = thm(
    "argasin", "Complex.arg__of__re__nonneg",
    "The argument of a nonzero complex number with nonnegative real part is "
    "the arcsine of its imaginary part over its absolute value.",
    f"|- ( {P3} -> {G} = ( arcsin ` {IQ} ) )",
    [
        ("a", "simp1", "", f"|- ( {P3} -> A e. CC )"),
        ("n", "simp2", "", f"|- ( {P3} -> A =/= 0 )"),
        ("m", "argrege0", "", f"|- ( {P3} -> {G} e. {IH} )"),
        ("s0", "reasinsin", "",
         f"|- ( {G} e. {IH} -> ( arcsin ` ( sin ` {G} ) ) = {G} )"),
        ("s", "syl", "m s0"),
        ("q", "sinargd", "a n"),
        ("f", "fveq2d", "q", f"|- ( {P3} -> ( arcsin ` ( sin ` {G} ) ) = "
         f"( arcsin ` {IQ} ) )"),
        ("r", "eqtr3d", "s f"),
    ],
)

P3I = f"( A e. CC /\\ A =/= 0 /\\ 0 <_ {IA} )"
argacos = thm(
    "argacos", "Complex.arg__of__im__nonneg__of__ne__zero",
    "The argument of a nonzero complex number with nonnegative imaginary "
    "part is the arccosine of its real part over its absolute value.",
    f"|- ( {P3I} -> {G} = ( arccos ` {RQ} ) )",
    [
        ("a", "simp1", "", f"|- ( {P3I} -> A e. CC )"),
        ("n", "simp2", "", f"|- ( {P3I} -> A =/= 0 )"),
        ("i", "simp3", "", f"|- ( {P3I} -> 0 <_ {IA} )"),
        ("l", "logcld", "a n"),
        ("g", "imcld", "l"),
        ("b0", "argge0b", "",
         f"|- ( {NZ} -> ( 0 <_ {G} <-> 0 <_ {IA} ) )"),
        ("b", "syl2anc", "a n b0"),
        ("c", "mpbird", "i b"),
        ("d0", "logimcl", "",
         f"|- ( {NZ} -> ( -u _pi < {G} /\\ {G} <_ _pi ) )"),
        ("d", "syl2anc", "a n d0"),
        ("e", "simprd", "d"),
        ("z0", "0re", ""),
        ("p0", "pire", ""),
        ("el", "elicc2i", "z0 p0", f"|- ( {G} e. ( 0 [,] _pi ) <-> "
         f"( {G} e. RR /\\ 0 <_ {G} /\\ {G} <_ _pi ) )"),
        ("eld", "a1i", "el", f"|- ( {P3I} -> ( {G} e. ( 0 [,] _pi ) <-> "
         f"( {G} e. RR /\\ 0 <_ {G} /\\ {G} <_ _pi ) ) )"),
        ("m", "mpbir3and", "g c e eld"),
        ("s0", "reacoscos", "", f"|- ( {G} e. ( 0 [,] _pi ) -> "
         f"( arccos ` ( cos ` {G} ) ) = {G} )"),
        ("s", "syl", "m s0"),
        ("q", "cosargd", "a n"),
        ("f", "fveq2d", "q", f"|- ( {P3I} -> ( arccos ` ( cos ` {G} ) ) = "
         f"( arccos ` {RQ} ) )"),
        ("r", "eqtr3d", "s f"),
    ],
)

PN = f"( A e. CC /\\ {IA} < 0 )"
NG = f"-u {G}"
argacosn = thm(
    "argacosn", "Complex.arg__of__im__neg",
    "The argument of a complex number with negative imaginary part is minus "
    "the arccosine of its real part over its absolute value.",
    f"|- ( {PN} -> {G} = -u ( arccos ` {RQ} ) )",
    [
        ("a", "simpl", "", f"|- ( {PN} -> A e. CC )"),
        ("il", "simpr", "", f"|- ( {PN} -> {IA} < 0 )"),
        ("ir", "imcld", "a"),
        ("ine", "ltned", "ir il"),
        ("n0", "fveq2", "", f"|- ( A = 0 -> {IA} = ( Im ` 0 ) )"),
        ("i0", "im0", ""),
        ("n1", "eqtrdi", "n0 i0"),
        ("n2", "necon3i", "n1"),
        ("n", "syl", "ine n2"),
        ("m0", "argimlt0", "", f"|- ( {PN} -> {G} e. ( -u _pi (,) 0 ) )"),
        ("o0", "eliooord", "", f"|- ( {G} e. ( -u _pi (,) 0 ) -> "
         f"( -u _pi < {G} /\\ {G} < 0 ) )"),
        ("o", "syl", "m0 o0"),
        ("o1", "simpld", "o"),
        ("o2", "simprd", "o"),
        ("l", "logcld", "a n"),
        ("g", "imcld", "l"),
        ("ng", "renegcld", "g"),
        ("z", "0red", "", f"|- ( {PN} -> 0 e. RR )"),
        ("p0", "pire", ""),
        ("p", "a1i", "p0", f"|- ( {PN} -> _pi e. RR )"),
        ("c0", "ltled", "g z o2"),
        ("c1b", "le0neg1d", "g"),
        ("c1", "mpbid", "c0 c1b"),
        ("c2a", "ltnegcon1d", "p g o1"),
        ("c2", "ltled", "ng p c2a"),
        ("z0", "0re", ""),
        ("el", "elicc2i", "z0 p0", f"|- ( {NG} e. ( 0 [,] _pi ) <-> "
         f"( {NG} e. RR /\\ 0 <_ {NG} /\\ {NG} <_ _pi ) )"),
        ("eld", "a1i", "el", f"|- ( {PN} -> ( {NG} e. ( 0 [,] _pi ) <-> "
         f"( {NG} e. RR /\\ 0 <_ {NG} /\\ {NG} <_ _pi ) ) )"),
        ("mm", "mpbir3and", "ng c1 c2 eld"),
        ("s0", "reacoscos", "", f"|- ( {NG} e. ( 0 [,] _pi ) -> "
         f"( arccos ` ( cos ` {NG} ) ) = {NG} )"),
        ("s", "syl", "mm s0"),
        ("gc", "recnd", "g"),
        ("k0", "cosneg", "",
         f"|- ( {G} e. CC -> ( cos ` {NG} ) = ( cos ` {G} ) )"),
        ("k", "syl", "gc k0"),
        ("q", "cosargd", "a n"),
        ("kq", "eqtrd", "k q"),
        ("f", "fveq2d", "kq", f"|- ( {PN} -> ( arccos ` ( cos ` {NG} ) ) = "
         f"( arccos ` {RQ} ) )"),
        ("t", "eqtr3d", "s f"),
        ("u", "negeqd", "t"),
        ("v", "negnegd", "gc"),
        ("r", "eqtr3d", "v u"),
    ],
)

C1H = f"( {NZ} /\\ {G} = {H} )"
C2H = f"( {NZ} /\\ ( {RA} = 0 /\\ 0 < {IA} ) )"
argeqhpi = thm(
    "argeqhpi", "Complex.arg__eq__pi__div__two__iff",
    "A nonzero complex number has argument pi/2 iff its real part is zero "
    "and its imaginary part is positive.",
    f"|- ( {NZ} -> ( {G} = {H} <-> ( {RA} = 0 /\\ 0 < {IA} ) ) )",
    [
        ("n", "simpr", "", f"|- ( {NZ} -> A =/= 0 )"),
        ("na", "adantr", "n", f"|- ( {C1H} -> A =/= 0 )"),
        ("aa", "simpl", "", f"|- ( {NZ} -> A e. CC )"),
        ("ab", "adantr", "aa", f"|- ( {C1H} -> A e. CC )"),
        ("e", "simpr", "", f"|- ( {C1H} -> {G} = {H} )"),
        ("cc", "fveq2d", "e",
         f"|- ( {C1H} -> ( cos ` {G} ) = ( cos ` {H} ) )"),
        ("ch", "coshalfpi", ""),
        ("cz", "eqtrdi", "cc ch"),
        ("cb", "cosarg0d", "ab na"),
        ("re", "mpbid", "cz cb"),
        ("sv", "fveq2d", "e",
         f"|- ( {C1H} -> ( sin ` {G} ) = ( sin ` {H} ) )"),
        ("sh", "sinhalfpi", ""),
        ("s1", "eqtrdi", "sv sh"),
        ("so", "oveq2d", "s1",
         f"|- ( {C1H} -> ( {AA} x. ( sin ` {G} ) ) = ( {AA} x. 1 ) )"),
        ("as", "abssinargd", "ab na"),
        ("ac", "abscld", "ab"),
        ("acc", "recnd", "ac"),
        ("mr", "mulridd", "acc"),
        ("t1", "eqtr3d", "as so"),
        ("t", "eqtrd", "t1 mr"),
        ("ap0", "absrpcl", "", f"|- ( {NZ} -> {AA} e. RR+ )"),
        ("ap", "syl2anc", "ab na ap0"),
        ("ag", "rpgt0d", "ap"),
        ("im", "breqtrrd", "ag t"),
        ("fw", "jca", "re im"),
        ("fx", "ex", "fw"),
        ("a2", "adantr", "aa", f"|- ( {C2H} -> A e. CC )"),
        ("n2", "adantr", "n", f"|- ( {C2H} -> A =/= 0 )"),
        ("r0", "simprl", "", f"|- ( {C2H} -> {RA} = 0 )"),
        ("i0", "simprr", "", f"|- ( {C2H} -> 0 < {IA} )"),
        ("ir", "imcld", "a2"),
        ("z", "0red", "", f"|- ( {C2H} -> 0 e. RR )"),
        ("il", "ltled", "z ir i0"),
        ("k0", "argacos", "", f"|- ( {P3I} -> {G} = ( arccos ` {RQ} ) )"),
        ("k", "syl3anc", "a2 n2 il k0"),
        ("dv", "oveq1d", "r0", f"|- ( {C2H} -> {RQ} = ( 0 / {AA} ) )"),
        ("bx", "abscld", "a2"),
        ("bc", "recnd", "bx"),
        ("bn", "absne0d", "a2 n2"),
        ("d0", "div0d", "bc bn"),
        ("dz", "eqtrd", "dv d0"),
        ("fv", "fveq2d", "dz",
         f"|- ( {C2H} -> ( arccos ` {RQ} ) = ( arccos ` 0 ) )"),
        ("a0", "acos0", ""),
        ("fh", "eqtrdi", "fv a0"),
        ("bk", "eqtrd", "k fh"),
        ("bw", "ex", "bk"),
        ("r", "impbid", "fx bw"),
    ],
)

NH = f"-u {H}"
C1N = f"( {NZ} /\\ {G} = {NH} )"
C2N = f"( {NZ} /\\ ( {RA} = 0 /\\ {IA} < 0 ) )"
argeqnhpi = thm(
    "argeqnhpi", "Complex.arg__eq__neg__pi__div__two__iff",
    "A nonzero complex number has argument -pi/2 iff its real part is zero "
    "and its imaginary part is negative.",
    f"|- ( {NZ} -> ( {G} = {NH} <-> ( {RA} = 0 /\\ {IA} < 0 ) ) )",
    [
        ("n", "simpr", "", f"|- ( {NZ} -> A =/= 0 )"),
        ("na", "adantr", "n", f"|- ( {C1N} -> A =/= 0 )"),
        ("aa", "simpl", "", f"|- ( {NZ} -> A e. CC )"),
        ("ab", "adantr", "aa", f"|- ( {C1N} -> A e. CC )"),
        ("e", "simpr", "", f"|- ( {C1N} -> {G} = {NH} )"),
        ("h0", "halfpire", ""),
        ("h1", "recni", "h0"),
        ("hc", "a1i", "h1", f"|- ( {C1N} -> {H} e. CC )"),
        ("cc", "fveq2d", "e",
         f"|- ( {C1N} -> ( cos ` {G} ) = ( cos ` {NH} ) )"),
        ("cn0", "cosneg", "",
         f"|- ( {H} e. CC -> ( cos ` {NH} ) = ( cos ` {H} ) )"),
        ("cn", "syl", "hc cn0"),
        ("cc2", "eqtrd", "cc cn"),
        ("ch", "coshalfpi", ""),
        ("cz", "eqtrdi", "cc2 ch"),
        ("cb", "cosarg0d", "ab na"),
        ("re", "mpbid", "cz cb"),
        ("sv", "fveq2d", "e",
         f"|- ( {C1N} -> ( sin ` {G} ) = ( sin ` {NH} ) )"),
        ("sn0", "sinneg", "",
         f"|- ( {H} e. CC -> ( sin ` {NH} ) = -u ( sin ` {H} ) )"),
        ("sn", "syl", "hc sn0"),
        ("sv2", "eqtrd", "sv sn"),
        ("sh", "sinhalfpi", ""),
        ("sh2", "negeqi", "sh"),
        ("s1", "eqtrdi", "sv2 sh2"),
        ("so", "oveq2d", "s1",
         f"|- ( {C1N} -> ( {AA} x. ( sin ` {G} ) ) = ( {AA} x. -u 1 ) )"),
        ("as", "abssinargd", "ab na"),
        ("ac", "abscld", "ab"),
        ("acc", "recnd", "ac"),
        ("one", "1cnd", "", f"|- ( {C1N} -> 1 e. CC )"),
        ("mn", "mulneg2d", "acc one"),
        ("mr", "mulridd", "acc"),
        ("mr2", "negeqd", "mr"),
        ("t1", "eqtr3d", "as so"),
        ("t", "3eqtrd", "t1 mn mr2"),
        ("ap0", "absrpcl", "", f"|- ( {NZ} -> {AA} e. RR+ )"),
        ("ap", "syl2anc", "ab na ap0"),
        ("ag", "rpgt0d", "ap"),
        ("ng", "lt0neg2d", "ac"),
        ("ngl", "mpbid", "ag ng"),
        ("im", "eqbrtrd", "t ngl"),
        ("fw", "jca", "re im"),
        ("fx", "ex", "fw"),
        ("a2", "adantr", "aa", f"|- ( {C2N} -> A e. CC )"),
        ("n2", "adantr", "n", f"|- ( {C2N} -> A =/= 0 )"),
        ("r0", "simprl", "", f"|- ( {C2N} -> {RA} = 0 )"),
        ("i0", "simprr", "", f"|- ( {C2N} -> {IA} < 0 )"),
        ("k0", "argacosn", "",
         f"|- ( {PN} -> {G} = -u ( arccos ` {RQ} ) )"),
        ("k", "syl2anc", "a2 i0 k0"),
        ("dv", "oveq1d", "r0", f"|- ( {C2N} -> {RQ} = ( 0 / {AA} ) )"),
        ("bx", "abscld", "a2"),
        ("bc", "recnd", "bx"),
        ("bn", "absne0d", "a2 n2"),
        ("d0", "div0d", "bc bn"),
        ("dz", "eqtrd", "dv d0"),
        ("fv", "fveq2d", "dz",
         f"|- ( {C2N} -> ( arccos ` {RQ} ) = ( arccos ` 0 ) )"),
        ("a0", "acos0", ""),
        ("fh", "eqtrdi", "fv a0"),
        ("fn", "negeqd", "fh"),
        ("bk", "eqtrd", "k fn"),
        ("bw", "ex", "bk"),
        ("r", "impbid", "fx bw"),
    ],
)

C1P = f"( {NZ} /\\ {G} = _pi )"
C2P = f"( {NZ} /\\ ( {RA} < 0 /\\ {IA} = 0 ) )"
argeqpi = thm(
    "argeqpi", "Complex.arg__eq__pi__iff",
    "A nonzero complex number has argument pi iff its real part is negative "
    "and its imaginary part is zero.  Compare ~ lognegb .",
    f"|- ( {NZ} -> ( {G} = _pi <-> ( {RA} < 0 /\\ {IA} = 0 ) ) )",
    [
        ("aa", "simpl", "", f"|- ( {NZ} -> A e. CC )"),
        ("n", "simpr", "", f"|- ( {NZ} -> A =/= 0 )"),
        ("ab", "adantr", "aa", f"|- ( {C1P} -> A e. CC )"),
        ("lb0", "lognegb", "",
         f"|- ( {NZ} -> ( -u A e. RR+ <-> {G} = _pi ) )"),
        ("lb", "adantr", "lb0",
         f"|- ( {C1P} -> ( -u A e. RR+ <-> {G} = _pi ) )"),
        ("e", "simpr", "", f"|- ( {C1P} -> {G} = _pi )"),
        ("ng", "mpbird", "e lb"),
        ("nr", "rpred", "ng"),
        ("ngp", "rpgt0d", "ng"),
        ("rb0", "negreb", "",
         "|- ( A e. CC -> ( -u A e. RR <-> A e. RR ) )"),
        ("rb", "syl", "ab rb0"),
        ("ar", "mpbid", "nr rb"),
        ("ib0", "reim0b", "",
         f"|- ( A e. CC -> ( A e. RR <-> {IA} = 0 ) )"),
        ("ib", "syl", "ab ib0"),
        ("iz", "mpbid", "ar ib"),
        ("lt0", "lt0neg1d", "ar"),
        ("alt", "mpbird", "ngp lt0"),
        ("rr0", "rere", "", f"|- ( A e. RR -> {RA} = A )"),
        ("rr", "syl", "ar rr0"),
        ("rl", "eqbrtrd", "rr alt"),
        ("fw", "jca", "rl iz"),
        ("fx", "ex", "fw"),
        ("a2", "adantr", "aa", f"|- ( {C2P} -> A e. CC )"),
        ("r0", "simprl", "", f"|- ( {C2P} -> {RA} < 0 )"),
        ("i0", "simprr", "", f"|- ( {C2P} -> {IA} = 0 )"),
        ("jb", "syl", "a2 ib0"),
        ("br", "mpbird", "i0 jb"),
        ("bq", "syl", "br rr0"),
        ("bl", "eqbrtrrd", "bq r0"),
        ("bp0", "argrelt0", "",
         f"|- ( ( A e. RR /\\ A < 0 ) -> {G} = _pi )"),
        ("bk", "syl2anc", "br bl bp0"),
        ("bw", "ex", "bk"),
        ("r", "impbid", "fx bw"),
    ],
)

argltpi = thm(
    "argltpi", "Complex.arg__lt__pi__iff",
    "The argument of a nonzero complex number is less than pi iff its real "
    "part is nonnegative or its imaginary part is not zero.",
    f"|- ( {NZ} -> ( {G} < _pi <-> ( 0 <_ {RA} \\/ {IA} =/= 0 ) ) )",
    [
        ("a", "simpl", "", f"|- ( {NZ} -> A e. CC )"),
        ("n", "simpr", "", f"|- ( {NZ} -> A =/= 0 )"),
        ("l", "logcld", "a n"),
        ("g", "imcld", "l"),
        ("p0", "pire", ""),
        ("p", "a1i", "p0", f"|- ( {NZ} -> _pi e. RR )"),
        ("lt", "ltlen", "",
         f"|- ( ( {G} e. RR /\\ _pi e. RR ) -> ( {G} < _pi <-> "
         f"( {G} <_ _pi /\\ _pi =/= {G} ) ) )"),
        ("lt2", "syl2anc", "g p lt"),
        ("d", "logimcl", "",
         f"|- ( {NZ} -> ( -u _pi < {G} /\\ {G} <_ _pi ) )"),
        ("d2", "simprd", "d"),
        ("b", "biantrurd", "d2",
         f"|- ( {NZ} -> ( _pi =/= {G} <-> ( {G} <_ _pi /\\ "
         f"_pi =/= {G} ) ) )"),
        ("c1", "bitr4d", "lt2 b"),
        ("ne1", "necom", "", f"|- ( _pi =/= {G} <-> {G} =/= _pi )"),
        ("ne2", "df-ne", "", f"|- ( {G} =/= _pi <-> -. {G} = _pi )"),
        ("ne", "bitri", "ne1 ne2"),
        ("c2", "bitrdi", "c1 ne"),
        ("q", "argeqpi", "",
         f"|- ( {NZ} -> ( {G} = _pi <-> ( {RA} < 0 /\\ {IA} = 0 ) ) )"),
        ("nq", "notbid", "q"),
        ("c3", "bitrd", "c2 nq"),
        ("o", "ianor", "",
         f"|- ( -. ( {RA} < 0 /\\ {IA} = 0 ) <-> "
         f"( -. {RA} < 0 \\/ -. {IA} = 0 ) )"),
        ("c4", "bitrdi", "c3 o"),
        ("z", "0red", "", f"|- ( {NZ} -> 0 e. RR )"),
        ("ra", "recld", "a"),
        ("t1", "lenltd", "z ra"),
        ("t20", "df-ne", "", f"|- ( {IA} =/= 0 <-> -. {IA} = 0 )"),
        ("t2", "a1i", "t20",
         f"|- ( {NZ} -> ( {IA} =/= 0 <-> -. {IA} = 0 ) )"),
        ("ob", "orbi12d", "t1 t2"),
        ("r", "bitr4d", "c4 ob"),
    ],
)


def absarg(label, lean, text, rel, iv, absl, elo, cosr, prod, back, mid):
    """` abs ` of the argument against pi/2, with ` rel ` and the interval
    ` iv ` ; ` elo ` gives the interval membership equivalence steps."""
    C1 = f"( {NZ} /\\ {G} e. {iv} )"
    C2 = f"( {NZ} /\\ 0 {rel} {RA} )"
    return thm(
        label, lean, text,
        f"|- ( {NZ} -> ( ( abs ` {G} ) {rel} {H} <-> 0 {rel} {RA} ) )",
        [
            ("a", "simpl", "", f"|- ( {NZ} -> A e. CC )"),
            ("n", "simpr", "", f"|- ( {NZ} -> A =/= 0 )"),
            ("l", "logcld", "a n"),
            ("g", "imcld", "l"),
            ("h0", "halfpire", ""),
            ("h", "a1i", "h0", f"|- ( {NZ} -> {H} e. RR )"),
            ("ab0", absl, "",
             f"|- ( ( {G} e. RR /\\ {H} e. RR ) -> ( ( abs ` {G} ) {rel} "
             f"{H} <-> ( {NH} {rel} {G} /\\ {G} {rel} {H} ) ) )"),
            ("ab", "syl2anc", "g h ab0"),
            ("nh", "renegcli", "h0", f"|- {NH} e. RR"),
        ] + elo + [
            ("an3", "3anass", "",
             f"|- ( ( {G} e. RR /\\ {NH} {rel} {G} /\\ {G} {rel} {H} ) <-> "
             f"( {G} e. RR /\\ ( {NH} {rel} {G} /\\ {G} {rel} {H} ) ) )"),
            ("el2", "bitri", "el an3",
             f"|- ( {G} e. {iv} <-> ( {G} e. RR /\\ ( {NH} {rel} {G} /\\ "
             f"{G} {rel} {H} ) ) )"),
            ("bt", "biantrurd", "g",
             f"|- ( {NZ} -> ( ( {NH} {rel} {G} /\\ {G} {rel} {H} ) <-> "
             f"( {G} e. RR /\\ ( {NH} {rel} {G} /\\ {G} {rel} {H} ) ) ) )"),
            ("e1", "bitrd", "ab bt"),
            ("e2", "bitr4di", "e1 el2"),
            ("fa", "adantr", "a", f"|- ( {C1} -> A e. CC )"),
            ("fn", "adantr", "n", f"|- ( {C1} -> A =/= 0 )"),
            ("fm", "simpr", "", f"|- ( {C1} -> {G} e. {iv} )"),
            ("fc0", cosr, "", f"|- ( {G} e. {iv} -> 0 {rel} ( cos ` {G} ) )"),
            ("fc", "syl", "fm fc0"),
            ("fl", "logcld", "fa fn"),
            ("fg", "imcld", "fl"),
            ("fk", "recoscld", "fg", f"|- ( {C1} -> ( cos ` {G} ) e. RR )"),
            ("fb", "abscld", "fa"),
        ] + mid + [
            ("fp", prod, "fb fk fq fc"),
            ("fe", "abscosargd", "fa fn"),
            ("fr", "breqtrd", "fp fe"),
            ("fx", "ex", "fr"),
        ] + back + [
            ("bw", "ex", "bk"),
            ("ib", "impbid", "fx bw"),
            ("r", "bitrd", "e2 ib"),
        ],
    )


absargle = absarg(
    "absargle", "Complex.abs__arg__le__pi__div__two__iff",
    "The argument of a nonzero complex number is at most pi/2 in absolute "
    "value iff its real part is nonnegative.",
    "<_", IH, "absle",
    [
        ("el", "elicc2i", "nh h0",
         f"|- ( {G} e. {IH} <-> ( {G} e. RR /\\ {NH} <_ {G} /\\ "
         f"{G} <_ {H} ) )"),
    ],
    "cosq14ge0", "mulge0d",
    [
        ("bk0", "argrege0", "", f"|- ( {P3} -> {G} e. {IH} )"),
        ("bk", "3expa", "bk0"),
    ],
    [("fq", "absge0d", "fa")],
)

C2L = f"( {NZ} /\\ 0 < {RA} )"
absarglt = absarg(
    "absarglt", "Complex.abs__arg__lt__pi__div__two__iff",
    "The argument of a nonzero complex number is less than pi/2 in absolute "
    "value iff its real part is positive.",
    "<", OH, "abslt",
    [
        ("nx", "rexri", "nh", f"|- {NH} e. RR*"),
        ("hx", "rexri", "h0", f"|- {H} e. RR*"),
        ("el0", "elioo2", "",
         f"|- ( ( {NH} e. RR* /\\ {H} e. RR* ) -> ( {G} e. {OH} <-> "
         f"( {G} e. RR /\\ {NH} < {G} /\\ {G} < {H} ) ) )"),
        ("el", "mp2an", "nx hx el0"),
    ],
    "cosq14gt0", "mulgt0d",
    [
        ("ba", "simpll", "", f"|- ( {C2L} -> A e. CC )"),
        ("bp", "simpr", "", f"|- ( {C2L} -> 0 < {RA} )"),
        ("bk0", "argregt0", "",
         f"|- ( ( A e. CC /\\ 0 < {RA} ) -> {G} e. {OH} )"),
        ("bk", "syl2anc", "ba bp bk0"),
    ],
    [
        ("fq0", "absrpcl", "", f"|- ( {NZ} -> {AA} e. RR+ )"),
        ("fq1", "syl2anc", "fa fn fq0"),
        ("fq", "rpgt0d", "fq1"),
    ],
)

ALL = [
    argasin, argacos, argacosn, argeqhpi, argeqnhpi, argeqpi, argltpi,
    absargle, absarglt,
]
