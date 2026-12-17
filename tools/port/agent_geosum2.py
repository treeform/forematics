"""Divisibility of differences and sums of powers of integers, from
Mathlib's Algebra.Ring.GeomSum.  Proved from the factorisation ~ pwdif ."""
AUTHOR = "opus"
GEOM = "Mathlib.Algebra.Ring.GeomSum"

AND = "/\\"
K0 = f"( ph {AND} k e. ( 0 ..^ N ) )"
E = "( ( N - k ) - 1 )"
SUM = f"sum_ k e. ( 0 ..^ N ) ( ( A ^ k ) x. ( B ^ {E} ) )"
HA = ("a", "|- ( ph -> A e. ZZ )")
HB = ("b", "|- ( ph -> B e. ZZ )")
HN = ("n", "|- ( ph -> N e. NN0 )")

dvdspwsub = dict(
    label="dvdspwsub", lean="sub__dvd__pow__sub__pow", module=GEOM,
    text="The difference of two integers divides the difference of their "
    "` N ` -th powers.  Compare ~ pwdif .",
    dvlines=["$d k A $.", "$d k B $.", "$d k N $.", "$d k ph $."],
    hyps=[HA, HB, HN],
    concl="|- ( ph -> ( A - B ) || ( ( A ^ N ) - ( B ^ N ) ) )",
    steps=[
        ("ac", "zcnd", "a"),
        ("bc", "zcnd", "b"),
        ("pw0", "pwdif", "", "|- ( ( N e. NN0 /\\ A e. CC /\\ B e. CC ) "
         f"-> ( ( A ^ N ) - ( B ^ N ) ) = ( ( A - B ) x. {SUM} ) )"),
        ("pw", "syl3anc", "n ac bc pw0"),
        ("aa", "adantr", "a", f"|- ( {K0} -> A e. ZZ )"),
        ("k0", "elfzonn0", "", "|- ( k e. ( 0 ..^ N ) -> k e. NN0 )"),
        ("kn", "adantl", "k0", f"|- ( {K0} -> k e. NN0 )"),
        ("za", "zexpcld", "aa kn"),
        ("bb", "adantr", "b", f"|- ( {K0} -> B e. ZZ )"),
        ("um", "ubmelm1fzo", "",
         f"|- ( k e. ( 0 ..^ N ) -> {E} e. ( 0 ..^ N ) )"),
        ("um2", "elfzonn0", "",
         f"|- ( {E} e. ( 0 ..^ N ) -> {E} e. NN0 )"),
        ("en0", "syl", "um um2"),
        ("en", "adantl", "en0", f"|- ( {K0} -> {E} e. NN0 )"),
        ("zb", "zexpcld", "bb en"),
        ("zm", "zmulcld", "za zb"),
        ("f0", "fzofi", "", "|- ( 0 ..^ N ) e. Fin"),
        ("f", "a1i", "f0", "|- ( ph -> ( 0 ..^ N ) e. Fin )"),
        ("sz", "fsumzcl", "f zm"),
        ("ab", "zsubcld", "a b"),
        ("d0", "dvdsmul1", "", "|- ( ( ( A - B ) e. ZZ /\\ "
         f"{SUM} e. ZZ ) -> ( A - B ) || ( ( A - B ) x. {SUM} ) )"),
        ("d", "syl2anc", "ab sz d0"),
        ("qed", "breqtrrd", "d pw"),
    ],
)

dvdspwm1 = dict(
    label="dvdspwm1", lean="sub__one__dvd__pow__sub__one", module=GEOM,
    text="` ( A - 1 ) ` divides ` ( ( A ^ N ) - 1 ) ` for an integer "
    "` A ` .  Compare ~ pwm1geoser .",
    hyps=[HA, HN],
    concl="|- ( ph -> ( A - 1 ) || ( ( A ^ N ) - 1 ) )",
    steps=[
        ("o", "1zzd", "", "|- ( ph -> 1 e. ZZ )"),
        ("d", "dvdspwsub", "a o n"),
        ("nz", "nn0zd", "n"),
        ("e0", "1exp", "", "|- ( N e. ZZ -> ( 1 ^ N ) = 1 )"),
        ("e", "syl", "nz e0"),
        ("e2", "oveq2d", "e", "|- ( ph -> ( ( A ^ N ) - ( 1 ^ N ) ) = "
         "( ( A ^ N ) - 1 ) )"),
        ("qed", "breqtrd", "d e2"),
    ],
)

dvds1mpw = dict(
    label="dvds1mpw", lean="one__sub__dvd__one__sub__pow", module=GEOM,
    text="` ( 1 - A ) ` divides ` ( 1 - ( A ^ N ) ) ` for an integer "
    "` A ` .",
    hyps=[HA, HN],
    concl="|- ( ph -> ( 1 - A ) || ( 1 - ( A ^ N ) ) )",
    steps=[
        ("o", "1zzd", "", "|- ( ph -> 1 e. ZZ )"),
        ("d", "dvdspwsub", "o a n"),
        ("nz", "nn0zd", "n"),
        ("e0", "1exp", "", "|- ( N e. ZZ -> ( 1 ^ N ) = 1 )"),
        ("e", "syl", "nz e0"),
        ("e2", "oveq1d", "e", "|- ( ph -> ( ( 1 ^ N ) - ( A ^ N ) ) = "
         "( 1 - ( A ^ N ) ) )"),
        ("qed", "breqtrd", "d e2"),
    ],
)

dvdspwadd = dict(
    label="dvdspwadd", lean="Odd.add__dvd__pow__add__pow", module=GEOM,
    text="The sum of two integers divides the sum of their ` N ` -th "
    "powers for odd ` N ` .  Compare ~ oddpwp1fsum .",
    hyps=[HA, HB, ("n", "|- ( ph -> N e. NN )"),
          ("o", "|- ( ph -> -. 2 || N )")],
    concl="|- ( ph -> ( A + B ) || ( ( A ^ N ) + ( B ^ N ) ) )",
    steps=[
        ("nb", "znegcld", "b"),
        ("nn", "nnnn0d", "n"),
        ("d", "dvdspwsub", "a nb nn"),
        ("ac", "zcnd", "a"),
        ("bc", "zcnd", "b"),
        ("s1", "subnegd", "ac bc"),
        ("oe0", "oexpneg", "", "|- ( ( B e. CC /\\ N e. NN /\\ -. 2 || N ) "
         "-> ( -u B ^ N ) = -u ( B ^ N ) )"),
        ("oe", "syl3anc", "bc n o oe0"),
        ("s2a", "oveq2d", "oe", "|- ( ph -> ( ( A ^ N ) - ( -u B ^ N ) ) "
         "= ( ( A ^ N ) - -u ( B ^ N ) ) )"),
        ("an", "expcld", "ac nn"),
        ("bn", "expcld", "bc nn"),
        ("s2b", "subnegd", "an bn"),
        ("s2", "eqtrd", "s2a s2b"),
        ("bi", "breq12d", "s1 s2", "|- ( ph -> ( ( A - -u B ) || "
         "( ( A ^ N ) - ( -u B ^ N ) ) <-> ( A + B ) || "
         "( ( A ^ N ) + ( B ^ N ) ) ) )"),
        ("qed", "mpbid", "d bi"),
    ],
)

dvdspwmulm1 = dict(
    label="dvdspwmulm1", lean="pow__one__sub__dvd__pow__mul__sub__one",
    module=GEOM,
    text="` ( ( A ^ M ) - 1 ) ` divides ` ( ( A ^ ( M x. N ) ) - 1 ) ` "
    "for an integer ` A ` .  Compare ~ dvdspwm1 .",
    hyps=[HA, ("m", "|- ( ph -> M e. NN0 )"), HN],
    concl="|- ( ph -> ( ( A ^ M ) - 1 ) || ( ( A ^ ( M x. N ) ) - 1 ) )",
    steps=[
        ("am", "zexpcld", "a m"),
        ("d", "dvdspwm1", "am n"),
        ("ac", "zcnd", "a"),
        ("em", "expmuld", "ac n m"),
        ("o", "oveq1d", "em", "|- ( ph -> ( ( A ^ ( M x. N ) ) - 1 ) = "
         "( ( ( A ^ M ) ^ N ) - 1 ) )"),
        ("qed", "breqtrrd", "d o"),
    ],
)

ALL = [dvdspwsub, dvdspwm1, dvds1mpw, dvdspwadd, dvdspwmulm1]
