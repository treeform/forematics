"""The complex exponential with multiples of pi, the complex logarithm and
its imaginary part (the argument ` Im o. log ` ), and the polar form of a
nonzero complex number."""
AUTHOR = "opus"
MLOG = "Mathlib.Analysis.SpecialFunctions.Complex.Log"
MARG = "Mathlib.Analysis.SpecialFunctions.Complex.Arg"
MTRIG = "Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic"

IP = "( _i x. _pi )"
I2P = "( _i x. ( 2 x. _pi ) )"
H = "( _pi / 2 )"
NH = f"-u {H}"
E = "( exp ` A )"
NZ = "( A e. CC /\\ A =/= 0 )"
LA = "( log ` A )"
ARG = f"( Im ` {LA} )"
ARGX = "( Im ` ( log ` X ) )"
ABX = "( abs ` X )"


def thm(label, lean, module, text, concl, steps, hyps=(), dv=()):
    """Packs one theorem."""
    t = dict(
        label=label, lean=lean, module=module, text=text, hyps=list(hyps),
        concl=concl, steps=steps,
    )
    if dv:
        t["dvlines"] = list(dv)
    return t


def imi(r, rre):
    """Steps proving ` ( Im ` ( _i x. r ) ) = r ` for a real constant ` r ` ,
    given a step list ` rre ` ending in ` r e. RR ` named rr."""
    return rre + [
        ("rc", "recni", "rr"),
        ("ri0", "reim", "", f"|- ( {r} e. CC -> ( Re ` {r} ) = "
         f"( Im ` ( _i x. {r} ) ) )"),
        ("ri", "ax-mp", "rc ri0"),
        ("rr0", "rere", "", f"|- ( {r} e. RR -> ( Re ` {r} ) = {r} )"),
        ("rr1", "ax-mp", "rr rr0"),
        ("im", "eqtr3i", "ri rr1"),
    ]


i2pine0 = thm(
    "i2pine0", "Complex.two__pi__I__ne__zero", MLOG,
    "The period ` ( _i x. ( 2 x. _pi ) ) ` of the exponential function is "
    "not zero.  Compare ~ ef2pi .",
    f"|- {I2P} =/= 0",
    [
        ("ic", "ax-icn", ""),
        ("tc", "2cn", ""),
        ("pc", "picn", ""),
        ("tp", "mulcli", "tc pc"),
        ("in", "ine0", ""),
        ("tn", "2ne0", ""),
        ("pn", "pine0", ""),
        ("tpn", "mulne0i", "tc pc tn pn"),
        ("r", "mulne0i", "ic tp in tpn"),
    ],
)

efsubipi = thm(
    "efsubipi", "Complex.exp__sub__pi__mul__I", MTRIG,
    "Subtracting ` _i ` times pi negates the exponential.  Compare "
    "~ efaddipi and ~ efimpi .",
    f"|- ( A e. CC -> ( exp ` ( A - {IP} ) ) = -u {E} )",
    [
        ("a", "id", "", "|- ( A e. CC -> A e. CC )"),
        ("ic", "ax-icn", ""),
        ("pc", "picn", ""),
        ("ip0", "mulcli", "ic pc"),
        ("ip", "a1i", "ip0", f"|- ( A e. CC -> {IP} e. CC )"),
        ("e0", "efsub", "", f"|- ( ( A e. CC /\\ {IP} e. CC ) -> "
         f"( exp ` ( A - {IP} ) ) = ( {E} / ( exp ` {IP} ) ) )"),
        ("e", "syl2anc", "a ip e0"),
        ("o0", "efipi", ""),
        ("o", "oveq2i", "o0", f"|- ( {E} / ( exp ` {IP} ) ) = "
         f"( {E} / -u 1 )"),
        ("ea", "efcld", "a"),
        ("c1", "1cnd", "", "|- ( A e. CC -> 1 e. CC )"),
        ("n1", "ax-1ne0", ""),
        ("n1d", "a1i", "n1", "|- ( A e. CC -> 1 =/= 0 )"),
        ("d0", "divneg2", "", f"|- ( ( {E} e. CC /\\ 1 e. CC /\\ 1 =/= 0 ) "
         f"-> -u ( {E} / 1 ) = ( {E} / -u 1 ) )"),
        ("d", "syl3anc", "ea c1 n1d d0"),
        ("d1", "div1d", "ea"),
        ("d2", "negeqd", "d1"),
        ("g1", "eqtrdi", "e o"),
        ("g2", "eqtr4d", "g1 d"),
        ("r", "eqtrd", "g2 d2"),
    ],
)

EB = "( exp ` B )"
efeqsub1 = thm(
    "efeqsub1", "Complex.exp__eq__exp__iff__exp__sub__eq__one", MLOG,
    "Two exponentials are equal exactly when the exponential of the "
    "difference is 1.  Compare ~ efsub .",
    f"|- ( ( A e. CC /\\ B e. CC ) -> ( {E} = {EB} <-> "
    f"( exp ` ( A - B ) ) = 1 ) )",
    [
        ("a", "simpl", "", "|- ( ( A e. CC /\\ B e. CC ) -> A e. CC )"),
        ("b", "simpr", "", "|- ( ( A e. CC /\\ B e. CC ) -> B e. CC )"),
        ("e", "efsub", "", f"|- ( ( A e. CC /\\ B e. CC ) -> "
         f"( exp ` ( A - B ) ) = ( {E} / {EB} ) )"),
        ("q", "eqeq1d", "e", f"|- ( ( A e. CC /\\ B e. CC ) -> "
         f"( ( exp ` ( A - B ) ) = 1 <-> ( {E} / {EB} ) = 1 ) )"),
        ("ea", "efcld", "a"),
        ("eb", "efcld", "b"),
        ("nb", "efne0d", "b"),
        ("d", "diveq1ad", "ea eb nb"),
        ("r", "bitr2d", "q d"),
    ],
)

N2 = f"( {I2P} x. n )"
efeq1rex = thm(
    "efeq1rex", "Complex.exp__eq__one__iff", MLOG,
    "The exponential is 1 exactly at the integer multiples of "
    f"` {I2P} ` .  Compare ~ efeq1 and ~ eflogeq .",
    f"|- ( A e. CC -> ( {E} = 1 <-> E. n e. ZZ A = {N2} ) )",
    [
        ("c1", "ax-1cn", ""),
        ("n1", "ax-1ne0", ""),
        ("q0", "eflogeq", "", f"|- ( ( A e. CC /\\ 1 e. CC /\\ 1 =/= 0 ) "
         f"-> ( {E} = 1 <-> E. n e. ZZ A = ( ( log ` 1 ) + {N2} ) ) )"),
        ("q", "mp3an23", "c1 n1 q0"),
        ("nc", "zcn", "", "|- ( n e. ZZ -> n e. CC )"),
        ("ic", "ax-icn", ""),
        ("tc", "2cn", ""),
        ("pc", "picn", ""),
        ("tp", "mulcli", "tc pc"),
        ("ip0", "mulcli", "ic tp"),
        ("ip", "a1i", "ip0", f"|- ( n e. ZZ -> {I2P} e. CC )"),
        ("m0", "mulcl", "", f"|- ( ( {I2P} e. CC /\\ n e. CC ) -> "
         f"{N2} e. CC )"),
        ("m", "syl2anc", "ip nc m0"),
        ("l", "log1", ""),
        ("l2", "oveq1i", "l", f"|- ( ( log ` 1 ) + {N2} ) = ( 0 + {N2} )"),
        ("z", "addlidd", "m"),
        ("g", "eqtrid", "l2 z"),
        ("b", "eqeq2d", "g", f"|- ( n e. ZZ -> ( A = ( ( log ` 1 ) + {N2} "
         f") <-> A = {N2} ) )"),
        ("rb", "rexbiia", "b"),
        ("r", "bitrdi", "q rb"),
    ],
    dv=["$d A n $."],
)

EA = "( exp ` A )"
efrnlog11 = thm(
    "efrnlog11", "Complex.exp__inj__of__neg__pi__lt__of__le__pi", MLOG,
    "The exponential is one-to-one on the range of the logarithm, the "
    "strip described by ~ ellogrn .  Stated as an equivalence.",
    f"|- ( ( A e. ran log /\\ B e. ran log ) -> ( {EA} = {EB} <-> A = B ) )",
    [
        ("a", "simpl", "", "|- ( ( A e. ran log /\\ B e. ran log ) -> "
         "A e. ran log )"),
        ("b", "simpr", "", "|- ( ( A e. ran log /\\ B e. ran log ) -> "
         "B e. ran log )"),
        ("la0", "logef", "", f"|- ( A e. ran log -> ( log ` {EA} ) = A )"),
        ("la", "syl", "a la0"),
        ("lb0", "logef", "", f"|- ( B e. ran log -> ( log ` {EB} ) = B )"),
        ("lb", "syl", "b lb0"),
        ("f0", "fveq2", "", f"|- ( {EA} = {EB} -> ( log ` {EA} ) = "
         f"( log ` {EB} ) )"),
        ("q", "eqeq12d", "la lb"),
        ("f", "imbitrid", "f0 q"),
        ("g", "fveq2", "", f"|- ( A = B -> {EA} = {EB} )"),
        ("g2", "a1i", "g", "|- ( ( A e. ran log /\\ B e. ran log ) -> "
         f"( A = B -> {EA} = {EB} ) )"),
        ("r", "impbid", "f g2"),
    ],
)

arg1 = thm(
    "arg1", "Complex.arg__one", MARG,
    "The argument of 1 is 0.  Compare ~ log1 .",
    "|- ( Im ` ( log ` 1 ) ) = 0",
    [
        ("l", "log1", ""),
        ("f", "fveq2i", "l", "|- ( Im ` ( log ` 1 ) ) = ( Im ` 0 )"),
        ("z", "im0", ""),
        ("r", "eqtri", "f z"),
    ],
)

argm1 = thm(
    "argm1", "Complex.arg__neg__one", MARG,
    "The argument of ` -u 1 ` is pi.  Compare ~ logm1 .",
    "|- ( Im ` ( log ` -u 1 ) ) = _pi",
    imi("_pi", [("rr", "pire", "")]) + [
        ("l", "logm1", ""),
        ("f", "fveq2i", "l", f"|- ( Im ` ( log ` -u 1 ) ) = ( Im ` {IP} )"),
        ("r", "eqtri", "f im"),
    ],
)

argi = thm(
    "argi", "Complex.arg__I", MARG,
    "The argument of ` _i ` is half of pi.  Compare ~ logi .",
    f"|- ( Im ` ( log ` _i ) ) = {H}",
    imi(H, [("rr", "halfpire", "")]) + [
        ("l", "logi", ""),
        ("f", "fveq2i", "l", f"|- ( Im ` ( log ` _i ) ) = "
         f"( Im ` ( _i x. {H} ) )"),
        ("r", "eqtri", "f im"),
    ],
)

XI = f"( _i x. {NH} )"
logmi = thm(
    "logmi", "Complex.log__neg__I", MLOG,
    "The natural logarithm of ` -u _i ` .  Compare ~ logi and "
    "~ efmhalfpi .",
    f"|- ( log ` -u _i ) = {XI}",
    imi(NH, [("rr", "neghalfpire", "")]) + [
        ("ic", "ax-icn", ""),
        ("xc", "mulcli", "ic rc"),
        ("pr", "pirp", ""),
        ("hl0", "rphalflt", "", f"|- ( _pi e. RR+ -> {H} < _pi )"),
        ("hl", "ax-mp", "pr hl0"),
        ("hr", "halfpire", ""),
        ("pre", "pire", ""),
        ("nl0", "ltnegi", "hr pre", f"|- ( {H} < _pi <-> -u _pi < {NH} )"),
        ("nl", "mpbi", "hl nl0"),
        ("lo", "breqtrri", "nl im", f"|- -u _pi < ( Im ` {XI} )"),
        ("hp0", "rphalfcl", "", f"|- ( _pi e. RR+ -> {H} e. RR+ )"),
        ("hp", "ax-mp", "pr hp0"),
        ("hg0", "rpgt0", "", f"|- ( {H} e. RR+ -> 0 < {H} )"),
        ("hg", "ax-mp", "hp hg0"),
        ("ng0", "lt0neg2", "", f"|- ( {H} e. RR -> ( 0 < {H} <-> "
         f"{NH} < 0 ) )"),
        ("ng1", "ax-mp", "hr ng0"),
        ("ng", "mpbi", "hg ng1"),
        ("pp", "pipos", ""),
        ("zr", "0re", ""),
        ("nt0", "lttri", "rr zr pre", f"|- ( ( {NH} < 0 /\\ 0 < _pi ) -> "
         f"{NH} < _pi )"),
        ("nt", "mp2an", "ng pp nt0"),
        ("nle", "ltleii", "rr pre nt"),
        ("hi", "eqbrtri", "im nle", f"|- ( Im ` {XI} ) <_ _pi"),
        ("el0", "ellogrn", "", f"|- ( {XI} e. ran log <-> ( {XI} e. CC /\\ "
         f"-u _pi < ( Im ` {XI} ) /\\ ( Im ` {XI} ) <_ _pi ) )"),
        ("el", "mpbir3an", "xc lo hi el0"),
        ("mc", "negcli", "ic", "|- -u _i e. CC"),
        ("in", "ine0", ""),
        ("mn", "negne0i", "ic in", "|- -u _i =/= 0"),
        ("t0", "logeftb", "", f"|- ( ( -u _i e. CC /\\ -u _i =/= 0 /\\ "
         f"{XI} e. ran log ) -> ( ( log ` -u _i ) = {XI} <-> "
         f"( exp ` {XI} ) = -u _i ) )"),
        ("t", "mp3an", "mc mn el t0"),
        ("ef", "efmhalfpi", ""),
        ("r", "mpbir", "ef t"),
    ],
)

argmi = thm(
    "argmi", "Complex.arg__neg__I", MARG,
    "The argument of ` -u _i ` is minus half of pi.  Compare ~ logmi .",
    f"|- ( Im ` ( log ` -u _i ) ) = {NH}",
    imi(NH, [("rr", "neghalfpire", "")]) + [
        ("l", "logmi", ""),
        ("f", "fveq2i", "l", f"|- ( Im ` ( log ` -u _i ) ) = ( Im ` {XI} )"),
        ("r", "eqtri", "f im"),
    ],
)

argrp = thm(
    "argrp", "Complex.arg__ofReal__of__nonneg", MARG,
    "The argument of a positive real number is 0.  Compare ~ relogcl .",
    f"|- ( A e. RR+ -> {ARG} = 0 )",
    [
        ("l", "relogcl", "", f"|- ( A e. RR+ -> {LA} e. RR )"),
        ("z0", "reim0", "", f"|- ( {LA} e. RR -> {ARG} = 0 )"),
        ("r", "syl", "l z0"),
    ],
)

LT0 = "( A e. RR /\\ A < 0 )"
argrelt0 = thm(
    "argrelt0", "Complex.arg__ofReal__of__neg", MARG,
    "The argument of a negative real number is pi.  Compare ~ lognegb .",
    f"|- ( {LT0} -> {ARG} = _pi )",
    [
        ("a", "simpl", "", f"|- ( {LT0} -> A e. RR )"),
        ("l", "simpr", "", f"|- ( {LT0} -> A < 0 )"),
        ("n0", "lt0neg1", "", "|- ( A e. RR -> ( A < 0 <-> 0 < -u A ) )"),
        ("n", "biimpa", "n0"),
        ("nr", "renegcld", "a"),
        ("np", "elrpd", "nr n"),
        ("ac", "recnd", "a"),
        ("an", "lt0ne0d", "l"),
        ("b0", "lognegb", "", f"|- ( {NZ} -> ( -u A e. RR+ <-> "
         f"{ARG} = _pi ) )"),
        ("b", "syl2anc", "ac an b0"),
        ("r", "mpbid", "np b"),
    ],
)

argeq0b = thm(
    "argeq0b", "Complex.arg__eq__zero__iff__zero__le", MARG,
    "A nonzero complex number has argument 0 exactly when it is a positive "
    "real number.  Compare ~ lognegb .",
    f"|- ( {NZ} -> ( {ARG} = 0 <-> A e. RR+ ) )",
    [
        ("lc0", "logcl", "", f"|- ( {NZ} -> {LA} e. CC )"),
        ("b0", "reim0b", "", f"|- ( {LA} e. CC -> ( {LA} e. RR <-> "
         f"{ARG} = 0 ) )"),
        ("b", "syl", "lc0 b0"),
        ("p0", "rpefcl", "", f"|- ( {LA} e. RR -> ( exp ` {LA} ) e. RR+ )"),
        ("e0", "eflog", "", f"|- ( {NZ} -> ( exp ` {LA} ) = A )"),
        ("e1", "eleq1d", "e0", f"|- ( {NZ} -> ( ( exp ` {LA} ) e. RR+ <-> "
         "A e. RR+ ) )"),
        ("f0", "imbitrid", "p0 e1"),
        ("f", "sylbird", "b f0"),
        ("g0", "argrp", "",
         f"|- ( A e. RR+ -> {ARG} = 0 )"),
        ("g", "a1i", "g0", f"|- ( {NZ} -> ( A e. RR+ -> {ARG} = 0 ) )"),
        ("r", "impbid", "f g"),
    ],
)

POL = f"( ( abs ` A ) x. ( exp ` ( _i x. {ARG} ) ) )"
absefiarg = thm(
    "absefiarg", "Complex.norm__mul__exp__arg__mul__I", MARG,
    "Polar form of a nonzero complex number: its absolute value times the "
    "exponential of ` _i ` times its argument.  Compare ~ efiarg .",
    f"|- ( {NZ} -> {POL} = A )",
    [
        ("e", "efiarg", "", f"|- ( {NZ} -> ( exp ` ( _i x. {ARG} ) ) = "
         "( A / ( abs ` A ) ) )"),
        ("o", "oveq2d", "e", f"|- ( {NZ} -> {POL} = ( ( abs ` A ) x. "
         "( A / ( abs ` A ) ) ) )"),
        ("a", "simpl", "", f"|- ( {NZ} -> A e. CC )"),
        ("n", "simpr", "", f"|- ( {NZ} -> A =/= 0 )"),
        ("ar", "abscld", "a"),
        ("ac", "recnd", "ar"),
        ("an", "absne0d", "a n"),
        ("d", "divcan2d", "a ac an"),
        ("r", "eqtrd", "o d"),
    ],
)

HX = [("x", "|- ( ph -> X e. CC )"), ("n", "|- ( ph -> X =/= 0 )")]
abscosargd = thm(
    "abscosargd", "Complex.norm__mul__cos__arg", MARG,
    "The absolute value times the cosine of the argument is the real "
    "part.  Compare ~ cosargd .",
    f"|- ( ph -> ( {ABX} x. ( cos ` {ARGX} ) ) = ( Re ` X ) )",
    [
        ("c", "cosargd", "x n"),
        ("o", "oveq2d", "c", f"|- ( ph -> ( {ABX} x. ( cos ` {ARGX} ) ) = "
         f"( {ABX} x. ( ( Re ` X ) / {ABX} ) ) )"),
        ("rr", "recld", "x"),
        ("rc", "recnd", "rr"),
        ("ar", "abscld", "x"),
        ("ac", "recnd", "ar"),
        ("an", "absne0d", "x n"),
        ("d", "divcan2d", "rc ac an"),
        ("r", "eqtrd", "o d"),
    ],
    hyps=HX,
)

sinargd = thm(
    "sinargd", "Complex.sin__arg", MARG,
    "The sine of the argument is the imaginary part divided by the "
    "absolute value.  Compare ~ cosargd .",
    f"|- ( ph -> ( sin ` {ARGX} ) = ( ( Im ` X ) / {ABX} ) )",
    [
        ("lc", "logcld", "x n"),
        ("t", "imcld", "lc"),
        ("s0", "resinval", "", f"|- ( {ARGX} e. RR -> ( sin ` {ARGX} ) = "
         f"( Im ` ( exp ` ( _i x. {ARGX} ) ) ) )"),
        ("s", "syl", "t s0"),
        ("e0", "efiarg", "", f"|- ( ( X e. CC /\\ X =/= 0 ) -> "
         f"( exp ` ( _i x. {ARGX} ) ) = ( X / {ABX} ) )"),
        ("e", "syl2anc", "x n e0"),
        ("f", "fveq2d", "e", f"|- ( ph -> ( Im ` ( exp ` ( _i x. {ARGX} ) "
         f") ) = ( Im ` ( X / {ABX} ) ) )"),
        ("ar", "abscld", "x"),
        ("an", "absne0d", "x n"),
        ("d", "imdivd", "ar x an"),
        ("g", "eqtrd", "s f"),
        ("r", "eqtrd", "g d"),
    ],
    hyps=HX,
)

abssinargd = thm(
    "abssinargd", "Complex.norm__mul__sin__arg", MARG,
    "The absolute value times the sine of the argument is the imaginary "
    "part.  Compare ~ abscosargd .",
    f"|- ( ph -> ( {ABX} x. ( sin ` {ARGX} ) ) = ( Im ` X ) )",
    [
        ("c", "sinargd", "x n"),
        ("o", "oveq2d", "c", f"|- ( ph -> ( {ABX} x. ( sin ` {ARGX} ) ) = "
         f"( {ABX} x. ( ( Im ` X ) / {ABX} ) ) )"),
        ("rr", "imcld", "x"),
        ("rc", "recnd", "rr"),
        ("ar", "abscld", "x"),
        ("ac", "recnd", "ar"),
        ("an", "absne0d", "x n"),
        ("d", "divcan2d", "rc ac an"),
        ("r", "eqtrd", "o d"),
    ],
    hyps=HX,
)

ARGB = "( Im ` ( log ` B ) )"
POLB = f"( ( abs ` B ) x. ( exp ` ( _i x. {ARGB} ) ) )"
absargeqd = thm(
    "absargeqd", "Complex.ext__norm__arg", MARG,
    "Two nonzero complex numbers with the same absolute value and the same "
    "argument are equal.  Compare ~ absefiarg .",
    "|- ( ph -> A = B )",
    [
        ("pa0", "absefiarg", "", f"|- ( {NZ} -> {POL} = A )"),
        ("pa", "syl2anc", "a an pa0"),
        ("pb0", "absefiarg", "", "|- ( ( B e. CC /\\ B =/= 0 ) -> "
         f"{POLB} = B )"),
        ("pb", "syl2anc", "b bn pb0"),
        ("i", "oveq2d", "q", f"|- ( ph -> ( _i x. {ARG} ) = "
         f"( _i x. {ARGB} ) )"),
        ("f", "fveq2d", "i", f"|- ( ph -> ( exp ` ( _i x. {ARG} ) ) = "
         f"( exp ` ( _i x. {ARGB} ) ) )"),
        ("o", "oveq12d", "m f",
         f"|- ( ph -> {POL} = {POLB} )"),
        ("r", "3eqtr3d", "o pa pb"),
    ],
    hyps=[
        ("a", "|- ( ph -> A e. CC )"),
        ("an", "|- ( ph -> A =/= 0 )"),
        ("b", "|- ( ph -> B e. CC )"),
        ("bn", "|- ( ph -> B =/= 0 )"),
        ("m", "|- ( ph -> ( abs ` A ) = ( abs ` B ) )"),
        ("q", f"|- ( ph -> {ARG} = {ARGB} )"),
    ],
)

RP3 = f"( A e. CC /\\ A =/= 0 /\\ B e. RR+ )"


def argrp2(label, lean, text, op, logthm, imthm, idthm):
    """The argument of ` ( A op B ) ` for a positive real ` B ` ."""
    lop = "+" if op == "x." else "-"
    AB = f"( A {op} B )"
    return thm(
        label, lean, MARG, text,
        f"|- ( {RP3} -> ( Im ` ( log ` {AB} ) ) = {ARG} )",
        [
            ("l", logthm, "", f"|- ( {RP3} -> ( log ` {AB} ) = "
             f"( {LA} {lop} ( log ` B ) ) )"),
            ("f", "fveq2d", "l", f"|- ( {RP3} -> ( Im ` ( log ` {AB} ) ) = "
             f"( Im ` ( {LA} {lop} ( log ` B ) ) ) )"),
            ("a", "simp1", "", f"|- ( {RP3} -> A e. CC )"),
            ("an", "simp2", "", f"|- ( {RP3} -> A =/= 0 )"),
            ("b", "simp3", "", f"|- ( {RP3} -> B e. RR+ )"),
            ("la", "logcld", "a an"),
            ("lb0", "relogcl", "", "|- ( B e. RR+ -> ( log ` B ) e. RR )"),
            ("lb1", "syl", "b lb0"),
            ("lb", "recnd", "lb1"),
            ("i0", imthm, "", f"|- ( ( {LA} e. CC /\\ ( log ` B ) e. CC ) "
             f"-> ( Im ` ( {LA} {lop} ( log ` B ) ) ) = "
             f"( {ARG} {lop} {ARGB} ) )"),
            ("i", "syl2anc", "la lb i0"),
            ("z0", "argrp", "", f"|- ( B e. RR+ -> {ARGB} = 0 )"),
            ("z", "syl", "b z0"),
            ("o", "oveq2d", "z", f"|- ( {RP3} -> ( {ARG} {lop} {ARGB} ) = "
             f"( {ARG} {lop} 0 ) )"),
            ("t", "imcld", "la"),
            ("tc", "recnd", "t"),
            ("d", idthm, "tc"),
            ("g1", "eqtrd", "f i"),
            ("g2", "eqtrd", "g1 o"),
            ("r", "eqtrd", "g2 d"),
        ],
    )


argmulrp = argrp2(
    "argmulrp", "Complex.arg__mul__real",
    "Multiplying by a positive real number does not change the argument.  "
    "Compare ~ logmul2 .",
    "x.", "logmul2", "imadd", "addridd",
)

argdivrp = argrp2(
    "argdivrp", "Complex.arg__div__ofReal",
    "Dividing by a positive real number does not change the argument.  "
    "Compare ~ logdiv2 .",
    "/", "logdiv2", "imsub", "subid1d",
)

SN = f"( sin ` {ARG} )"
PS = f"( {NZ} /\\ {ARG} < 0 )"
NT = f"-u {ARG}"
arglt0b = thm(
    "arglt0b", "Complex.arg__neg__iff", MARG,
    "A nonzero complex number has negative argument exactly when its "
    "imaginary part is negative.  Compare ~ argimlt0 .",
    f"|- ( {NZ} -> ( {ARG} < 0 <-> ( Im ` A ) < 0 ) )",
    [
        ("a", "simpl", "", f"|- ( {NZ} -> A e. CC )"),
        ("n", "simpr", "", f"|- ( {NZ} -> A =/= 0 )"),
        ("lc", "logcld", "a n"),
        ("t", "imcld", "lc"),
        ("sr", "resincld", "t"),
        ("z", "0red", "", f"|- ( {NZ} -> 0 e. RR )"),
        ("ap", "absrpcld", "a n"),
        ("m", "ltmul2d", "sr z ap"),
        ("p", "abssinargd", "a n"),
        ("ac0", "abscld", "a"),
        ("ac", "recnd", "ac0"),
        ("m0", "mul01d", "ac"),
        ("q", "breq12d", "p m0", f"|- ( {NZ} -> ( ( ( abs ` A ) x. {SN} ) "
         f"< ( ( abs ` A ) x. 0 ) <-> ( Im ` A ) < 0 ) )"),
        ("sb", "bitrd", "m q"),
        ("li", "logimcl", "", f"|- ( {NZ} -> ( -u _pi < {ARG} /\\ "
         f"{ARG} <_ _pi ) )"),
        ("lo", "simpld", "li"),
        ("t1", "adantr", "t", f"|- ( {PS} -> {ARG} e. RR )"),
        ("lo1", "adantr", "lo", f"|- ( {PS} -> -u _pi < {ARG} )"),
        ("h", "simpr", "", f"|- ( {PS} -> {ARG} < 0 )"),
        ("nt", "renegcld", "t1"),
        ("g0", "lt0neg1d", "t1"),
        ("g", "mpbid", "h g0"),
        ("pr0", "pire", ""),
        ("pr", "a1i", "pr0", f"|- ( {PS} -> _pi e. RR )"),
        ("hh", "ltnegcon1d", "pr t1 lo1"),
        ("zx", "0xr", ""),
        ("px", "rexri", "pr0"),
        ("e0", "elioo2", "", f"|- ( ( 0 e. RR* /\\ _pi e. RR* ) -> "
         f"( {NT} e. ( 0 (,) _pi ) <-> ( {NT} e. RR /\\ 0 < {NT} /\\ "
         f"{NT} < _pi ) ) )"),
        ("e1", "mp2an", "zx px e0"),
        ("e2", "a1i", "e1", f"|- ( {PS} -> ( {NT} e. ( 0 (,) _pi ) <-> "
         f"( {NT} e. RR /\\ 0 < {NT} /\\ {NT} < _pi ) ) )"),
        ("el", "mpbir3and", "nt g hh e2"),
        ("s0", "sinq12gt0", "", f"|- ( {NT} e. ( 0 (,) _pi ) -> "
         f"0 < ( sin ` {NT} ) )"),
        ("s", "syl", "el s0"),
        ("tc", "recnd", "t1"),
        ("sn0", "sinneg", "", f"|- ( {ARG} e. CC -> ( sin ` {NT} ) = "
         f"-u {SN} )"),
        ("sn", "syl", "tc sn0"),
        ("s2", "breqtrd", "s sn"),
        ("sr1", "adantr", "sr", f"|- ( {PS} -> {SN} e. RR )"),
        ("sl", "lt0neg1d", "sr1"),
        ("s3", "mpbird", "s2 sl"),
        ("sb1", "adantr", "sb", f"|- ( {PS} -> ( {SN} < 0 <-> "
         f"( Im ` A ) < 0 ) )"),
        ("f0", "mpbid", "s3 sb1"),
        ("f", "ex", "f0"),
        ("k0", "argimlt0", "", f"|- ( ( A e. CC /\\ ( Im ` A ) < 0 ) -> "
         f"{ARG} e. ( -u _pi (,) 0 ) )"),
        ("k1", "eliooord", "", f"|- ( {ARG} e. ( -u _pi (,) 0 ) -> "
         f"( -u _pi < {ARG} /\\ {ARG} < 0 ) )"),
        ("k2", "syl", "k0 k1"),
        ("k3", "simprd", "k2"),
        ("k4", "sylan", "a k3"),
        ("k", "ex", "k4"),
        ("r", "impbid", "f k"),
    ],
)

argge0b = thm(
    "argge0b", "Complex.arg__nonneg__iff", MARG,
    "A nonzero complex number has nonnegative argument exactly when its "
    "imaginary part is nonnegative.  Compare ~ arglt0b .",
    f"|- ( {NZ} -> ( 0 <_ {ARG} <-> 0 <_ ( Im ` A ) ) )",
    [
        ("a", "simpl", "", f"|- ( {NZ} -> A e. CC )"),
        ("n", "simpr", "", f"|- ( {NZ} -> A =/= 0 )"),
        ("lc", "logcld", "a n"),
        ("t", "imcld", "lc"),
        ("i", "imcld", "a"),
        ("z", "0red", "", f"|- ( {NZ} -> 0 e. RR )"),
        ("b", "arglt0b", "", f"|- ( {NZ} -> ( {ARG} < 0 <-> "
         f"( Im ` A ) < 0 ) )"),
        ("nb", "notbid", "b"),
        ("l1", "lenltd", "z t"),
        ("l2", "lenltd", "z i"),
        ("r", "3bitr4d", "nb l1 l2"),
    ],
)

ALL = [
    i2pine0, efsubipi, efeqsub1, efeq1rex, efrnlog11, arg1, argm1, argi,
    logmi, argmi, argrp, argrelt0, argeq0b, absefiarg, abscosargd, sinargd,
    abssinargd, absargeqd, argmulrp, argdivrp, arglt0b, argge0b,
]
