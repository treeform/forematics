"""Even integer powers of a negative, from Mathlib's Algebra.Ring.Parity."""
AUTHOR = "opus"
PAR = "Mathlib.Algebra.Ring.Parity"
M1A = "( -u 1 x. A )"
PN = "( ( -u 1 ^ N ) x. ( A ^ N ) )"
eexpnegzd = dict(
    label="eexpnegzd", lean="Even.neg__zpow", module=PAR,
    text="An even integer power of the negative of a nonzero complex number "
    "is the power itself.  Compare ~ eexpnegd .",
    hyps=[
        ("a", "|- ( ph -> A e. CC )"),
        ("a0", "|- ( ph -> A =/= 0 )"),
        ("n", "|- ( ph -> N e. ZZ )"),
        ("e", "|- ( ph -> 2 || N )"),
    ],
    concl="|- ( ph -> ( -u A ^ N ) = ( A ^ N ) )",
    steps=[
        ("m", "mulm1d", "a", f"|- ( ph -> {M1A} = -u A )"),
        ("m2", "oveq1d", "m",
         f"|- ( ph -> ( {M1A} ^ N ) = ( -u A ^ N ) )"),
        ("c0", "neg1cn", ""),
        ("c1", "neg1ne0", ""),
        ("c2", "pm3.2i", "c0 c1"),
        ("c", "a1i", "c2", "|- ( ph -> ( -u 1 e. CC /\\ -u 1 =/= 0 ) )"),
        ("d", "jca", "a a0"),
        ("z0", "mulexpz", "", "|- ( ( ( -u 1 e. CC /\\ -u 1 =/= 0 ) /\\ "
         f"( A e. CC /\\ A =/= 0 ) /\\ N e. ZZ ) -> ( {M1A} ^ N ) = {PN} )"),
        ("z", "syl3anc", "c d n z0"),
        ("o0", "m1expe", "", "|- ( 2 || N -> ( -u 1 ^ N ) = 1 )"),
        ("o", "syl", "e o0"),
        ("o2", "oveq1d", "o", f"|- ( ph -> {PN} = ( 1 x. ( A ^ N ) ) )"),
        ("x", "expclzd", "a a0 n"),
        ("l", "mullidd", "x"),
        ("w", "eqtrd", "o2 l"),
        ("zw", "eqtrd", "z w"),
        ("qed", "eqtr3d", "m2 zw"),
    ],
)

ALL = [eexpnegzd]
