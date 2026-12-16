"""Real and imaginary parts and conjugates of complex numbers."""
AUTHOR = "opus"
MB = "Mathlib.Basic.Complex.Basic"
MN = "Mathlib.Analysis.Complex.Norm"
CA = "|- ( A e. CC -> A e. CC )"


def thm(label, lean, module, text, hyps, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )


def h(var, cls="CC"):
    """Returns a deduction form membership hypothesis."""
    return f"|- ( ph -> {var} e. {cls} )"


cnreimeqd = thm(
    "cnreimeqd", "Complex.ext", MB,
    "Two complex numbers with the same real part and the same imaginary "
    "part are equal.  Compare ~ replimd and ~ cj11 .",
    [("a", h("A")), ("b", h("B")),
     ("r", "|- ( ph -> ( Re ` A ) = ( Re ` B ) )"),
     ("i", "|- ( ph -> ( Im ` A ) = ( Im ` B ) )")],
    "|- ( ph -> A = B )",
    [
        ("e1", "replimd", "a"),
        ("e2", "replimd", "b"),
        ("m", "oveq2d", "i",
         "|- ( ph -> ( _i x. ( Im ` A ) ) = ( _i x. ( Im ` B ) ) )"),
        ("s", "oveq12d", "r m",
         "|- ( ph -> ( ( Re ` A ) + ( _i x. ( Im ` A ) ) ) = "
         "( ( Re ` B ) + ( _i x. ( Im ` B ) ) ) )"),
        ("e3", "3eqtr4d", "s e1 e2"),
    ],
)

reitimes = thm(
    "reitimes", "Complex.I__mul__re", MB,
    "The real part of the imaginary unit times a complex number is the "
    "negative of its imaginary part.  Compare ~ reim and ~ imre .",
    [],
    "|- ( A e. CC -> ( Re ` ( _i x. A ) ) = -u ( Im ` A ) )",
    [
        ("a", "id", "", CA),
        ("i0", "ax-icn", "", "|- _i e. CC"),
        ("ic", "a1i", "i0", "|- ( A e. CC -> _i e. CC )"),
        ("ia", "mulcld", "ic a"),
        ("n1", "imre", "",
         "|- ( A e. CC -> ( Im ` A ) = ( Re ` ( -u _i x. A ) ) )"),
        ("n2", "mulneg1d", "ic a"),
        ("n3", "fveq2d", "n2",
         "|- ( A e. CC -> ( Re ` ( -u _i x. A ) ) = "
         "( Re ` -u ( _i x. A ) ) )"),
        ("n4", "renegd", "ia"),
        ("n5", "3eqtrd", "n1 n3 n4"),
        ("n6", "eqcomd", "n5"),
        ("re", "recld", "ia"),
        ("rec", "recnd", "re"),
        ("im", "imcld", "a"),
        ("imc", "recnd", "im"),
        ("n7", "negcon1d", "rec imc"),
        ("n8", "mpbid", "n6 n7"),
        ("n9", "eqcomd", "n8"),
    ],
)


def cjeq(label, lean, base, rhs, text):
    """Returns a characterization of a self-conjugate complex number."""
    return thm(
        label, lean, MB, text, [],
        f"|- ( A e. CC -> ( ( * ` A ) = A <-> {rhs} ) )",
        [
            ("s1", "cjreb", "",
             "|- ( A e. CC -> ( A e. RR <-> ( * ` A ) = A ) )"),
            ("s2", base, "", f"|- ( A e. CC -> ( A e. RR <-> {rhs} ) )"),
            ("s3", "bitr3d", "s1 s2"),
        ],
    )


cjeqim0 = cjeq(
    "cjeqim0", "Complex.conj__eq__iff__im", "reim0b", "( Im ` A ) = 0",
    "A complex number equals its conjugate iff its imaginary part is zero.  "
    "Compare ~ cjreb and ~ reim0b .",
)

cjeqre = cjeq(
    "cjeqre", "Complex.conj__eq__iff__re", "rereb", "( Re ` A ) = A",
    "A complex number equals its conjugate iff it equals its real part.  "
    "Compare ~ cjreb and ~ rereb .",
)

subcj = thm(
    "subcj", "Complex.sub__conj", MB,
    "A complex number minus its conjugate is twice its imaginary part times "
    "the imaginary unit.  Compare ~ addcj and ~ imval2 .",
    [],
    "|- ( A e. CC -> ( A - ( * ` A ) ) = ( ( 2 x. ( Im ` A ) ) x. _i ) )",
    [
        ("a", "id", "", CA),
        ("cj", "cjcld", "a"),
        ("d", "subcld", "a cj"),
        ("tc", "2cnd", "", "|- ( A e. CC -> 2 e. CC )"),
        ("i0", "ax-icn", "", "|- _i e. CC"),
        ("ic", "a1i", "i0", "|- ( A e. CC -> _i e. CC )"),
        ("ti", "mulcld", "tc ic"),
        ("t0", "2muline0", "", "|- ( 2 x. _i ) =/= 0"),
        ("tn", "a1i", "t0", "|- ( A e. CC -> ( 2 x. _i ) =/= 0 )"),
        ("s1", "divcan2d", "d ti tn"),
        ("s2", "imval2", "",
         "|- ( A e. CC -> ( Im ` A ) = "
         "( ( A - ( * ` A ) ) / ( 2 x. _i ) ) )"),
        ("s3", "oveq2d", "s2",
         "|- ( A e. CC -> ( ( 2 x. _i ) x. ( Im ` A ) ) = "
         "( ( 2 x. _i ) x. ( ( A - ( * ` A ) ) / ( 2 x. _i ) ) ) )"),
        ("im", "imcld", "a"),
        ("imc", "recnd", "im"),
        ("s4", "mul32d", "tc ic imc"),
        ("e1", "eqtrd", "s3 s1"),
        ("e2", "eqtr3d", "e1 s4"),
    ],
)

cjrec = thm(
    "cjrec", "Complex.conj__inv", MB,
    "The conjugate of a reciprocal is the reciprocal of the conjugate.  "
    "Compare ~ cjdiv .",
    [],
    "|- ( ( A e. CC /\\ A =/= 0 ) -> ( * ` ( 1 / A ) ) = "
    "( 1 / ( * ` A ) ) )",
    [
        ("a", "simpl", "", "|- ( ( A e. CC /\\ A =/= 0 ) -> A e. CC )"),
        ("n", "simpr", "", "|- ( ( A e. CC /\\ A =/= 0 ) -> A =/= 0 )"),
        ("o", "1cnd", "", "|- ( ( A e. CC /\\ A =/= 0 ) -> 1 e. CC )"),
        ("s1", "cjdivd", "o a n"),
        ("r1", "1re", "", "|- 1 e. RR"),
        ("c0", "cjre", "", "|- ( 1 e. RR -> ( * ` 1 ) = 1 )"),
        ("c1", "ax-mp", "r1 c0"),
        ("c2", "a1i", "c1",
         "|- ( ( A e. CC /\\ A =/= 0 ) -> ( * ` 1 ) = 1 )"),
        ("s2", "oveq1d", "c2",
         "|- ( ( A e. CC /\\ A =/= 0 ) -> ( ( * ` 1 ) / ( * ` A ) ) = "
         "( 1 / ( * ` A ) ) )"),
        ("s3", "eqtrd", "s1 s2"),
    ],
)

divinegmul = thm(
    "divinegmul", "Complex.div__I", MB,
    "Dividing by the imaginary unit is multiplying by it and negating.  "
    "Compare ~ irec .",
    [],
    "|- ( A e. CC -> ( A / _i ) = -u ( A x. _i ) )",
    [
        ("a", "id", "", CA),
        ("i0", "ax-icn", "", "|- _i e. CC"),
        ("ic", "a1i", "i0", "|- ( A e. CC -> _i e. CC )"),
        ("n0", "ine0", "", "|- _i =/= 0"),
        ("in", "a1i", "n0", "|- ( A e. CC -> _i =/= 0 )"),
        ("s1", "divrecd", "a ic in"),
        ("r0", "irec", "", "|- ( 1 / _i ) = -u _i"),
        ("r1", "a1i", "r0", "|- ( A e. CC -> ( 1 / _i ) = -u _i )"),
        ("s2", "oveq2d", "r1",
         "|- ( A e. CC -> ( A x. ( 1 / _i ) ) = ( A x. -u _i ) )"),
        ("s3", "mulneg2d", "a ic"),
        ("s4", "3eqtrd", "s1 s2 s3"),
    ],
)

regt0ne0 = thm(
    "regt0ne0", "Complex.ne__zero__of__re__pos", MN,
    "A number with positive real part is not zero.",
    [],
    "|- ( 0 < ( Re ` A ) -> A =/= 0 )",
    [
        ("f", "fveq2", "", "|- ( A = 0 -> ( Re ` A ) = ( Re ` 0 ) )"),
        ("z", "re0", "", "|- ( Re ` 0 ) = 0"),
        ("g", "eqtrdi", "f z"),
        ("b", "breq2d", "g",
         "|- ( A = 0 -> ( 0 < ( Re ` A ) <-> 0 < 0 ) )"),
        ("l0", "0re", "", "|- 0 e. RR"),
        ("l", "ltnri", "l0", "|- -. 0 < 0"),
        ("m", "mtbiri", "l b"),
        ("n", "necon2ai", "m"),
    ],
)

ALL = [cnreimeqd, reitimes, cjeqim0, cjeqre, subcj, cjrec, divinegmul,
       regt0ne0]
