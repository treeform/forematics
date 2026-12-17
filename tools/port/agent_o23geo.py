"""Products over consecutive half-open ranges, positivity of geometric sums
and divisibility of differences of powers, from Mathlib's
Algebra.BigOperators.Intervals, Algebra.Order.Ring.GeomSum and
Algebra.Ring.GeomSum.  Mathlib's ` range n ` is ` ( 0 ..^ N ) ` and
` Ico m n ` is ` ( M ..^ N ) ` , as in agent_geosum.py."""
AUTHOR = "opus"
GEOM = "Mathlib.Algebra.Ring.GeomSum"
OGEOM = "Mathlib.Algebra.Order.Ring.GeomSum"
INTV = "Mathlib.Algebra.BigOperators.Intervals"

AND = "/\\"
K0 = f"( ph {AND} k e. ( 0 ..^ N ) )"


def P(rng, body="A"):
    """The product of ` body ` over ` rng ` with bound variable ` k ` ."""
    return f"prod_ k e. {rng} {body}"


fzoprodsplit = dict(
    label="fzoprodsplit", lean="Finset.prod__Ico__consecutive", module=INTV,
    text="Split a finite product over a half-open integer range into two "
    "consecutive pieces.  Compare ~ fzosumsplit and ~ fprodsplit .",
    dvlines=["$d k M $.", "$d k N $.", "$d k P $.", "$d k ph $."],
    hyps=[("n", "|- ( ph -> N e. ( M ... P ) )"),
          ("a", f"|- ( ( ph {AND} k e. ( M ..^ P ) ) -> A e. CC )")],
    concl=f"|- ( ph -> {P('( M ..^ P )')} = "
    f"( {P('( M ..^ N )')} x. {P('( N ..^ P )')} ) )",
    steps=[
        ("d0", "fzodisj", "",
         "|- ( ( M ..^ N ) i^i ( N ..^ P ) ) = (/)"),
        ("d", "a1i", "d0",
         "|- ( ph -> ( ( M ..^ N ) i^i ( N ..^ P ) ) = (/) )"),
        ("u0", "fzosplit", "", "|- ( N e. ( M ... P ) -> ( M ..^ P ) = "
         "( ( M ..^ N ) u. ( N ..^ P ) ) )"),
        ("u", "syl", "n u0"),
        ("f0", "fzofi", "", "|- ( M ..^ P ) e. Fin"),
        ("f", "a1i", "f0", "|- ( ph -> ( M ..^ P ) e. Fin )"),
        ("qed", "fprodsplit", "d u f a"),
    ],
)

SUM = "sum_ k e. ( 0 ..^ N ) ( A ^ k )"
geosumgt0 = dict(
    label="geosumgt0", lean="geom__sum__pos", module=OGEOM,
    text="A nonempty geometric sum of a nonnegative real number is "
    "positive.",
    dvlines=["$d k A $.", "$d k N $.", "$d k ph $."],
    hyps=[("a", "|- ( ph -> A e. RR )"), ("z", "|- ( ph -> 0 <_ A )"),
          ("n", "|- ( ph -> N e. NN )")],
    concl=f"|- ( ph -> 0 < {SUM} )",
    steps=[
        ("f0", "fzofi", "", "|- ( 0 ..^ N ) e. Fin"),
        ("f", "a1i", "f0", "|- ( ph -> ( 0 ..^ N ) e. Fin )"),
        ("k0", "elfzonn0", "", "|- ( k e. ( 0 ..^ N ) -> k e. NN0 )"),
        ("kn", "adantl", "k0", f"|- ( {K0} -> k e. NN0 )"),
        ("aa", "adantr", "a", f"|- ( {K0} -> A e. RR )"),
        ("za", "adantr", "z", f"|- ( {K0} -> 0 <_ A )"),
        ("r", "reexpcld", "aa kn"),
        ("g", "expge0d", "aa kn za"),
        ("e", "oveq2", "", "|- ( k = 0 -> ( A ^ k ) = ( A ^ 0 ) )"),
        ("m0", "lbfzo0", "", "|- ( 0 e. ( 0 ..^ N ) <-> N e. NN )"),
        ("m", "sylibr", "n m0"),
        ("ge", "fsumge1", "f r g e m",
         f"|- ( ph -> ( A ^ 0 ) <_ {SUM} )"),
        ("ac", "recnd", "a"),
        ("e0", "exp0d", "ac"),
        ("ge1", "eqbrtrrd", "e0 ge"),
        ("s", "fsumrecl", "f r"),
        ("z0", "0red", "", "|- ( ph -> 0 e. RR )"),
        ("o", "1red", "", "|- ( ph -> 1 e. RR )"),
        ("l0", "0lt1", ""),
        ("l", "a1i", "l0", "|- ( ph -> 0 < 1 )"),
        ("qed", "ltletrd", "z0 o s l ge1"),
    ],
)

AM, BM = "( A ^ M )", "( B ^ M )"
Q = "( N / M )"
HDA = [("a", "|- ( ph -> A e. ZZ )"), ("b", "|- ( ph -> B e. ZZ )"),
       ("m", "|- ( ph -> M e. NN )"), ("n", "|- ( ph -> N e. NN0 )"),
       ("d", "|- ( ph -> M || N )")]
dvdspwsubdvds = dict(
    label="dvdspwsubdvds", lean=None, module=GEOM,
    text="If ` M ` divides ` N ` , then the difference of the ` M ` -th "
    "powers of two integers divides the difference of their ` N ` -th "
    "powers.  This is the integer form of a Mathlib lemma that is stated "
    "for natural numbers with truncated subtraction.  Compare "
    "~ dvdspwsub .",
    hyps=HDA,
    concl=f"|- ( ph -> ( {AM} - {BM} ) || ( ( A ^ N ) - ( B ^ N ) ) )",
    steps=[
        ("mz", "nnzd", "m"),
        ("m0", "nnne0d", "m"),
        ("nz", "nn0zd", "n"),
        ("q0", "dvdsval2", "",
         f"|- ( ( M e. ZZ /\\ M =/= 0 /\\ N e. ZZ ) -> "
         f"( M || N <-> {Q} e. ZZ ) )"),
        ("q1", "syl3anc", "mz m0 nz q0"),
        ("qz", "mpbid", "d q1"),
        ("g0", "nn0ge0div", "",
         f"|- ( ( N e. NN0 /\\ M e. NN ) -> 0 <_ {Q} )"),
        ("g", "syl2anc", "n m g0"),
        ("qb", "elnn0z", "", f"|- ( {Q} e. NN0 <-> "
         f"( {Q} e. ZZ /\\ 0 <_ {Q} ) )"),
        ("qn", "sylanbrc", "qz g qb"),
        ("mn", "nnnn0d", "m"),
        ("am", "zexpcld", "a mn"),
        ("bm", "zexpcld", "b mn"),
        ("dv", "dvdspwsub", "am bm qn"),
        ("nc", "nn0cnd", "n"),
        ("mc", "nncnd", "m"),
        ("c", "divcan2d", "nc mc m0", f"|- ( ph -> ( M x. {Q} ) = N )"),
        ("ac", "zcnd", "a"),
        ("ea", "expmuld", "ac qn mn"),
        ("ea2", "oveq2d", "c",
         f"|- ( ph -> ( A ^ ( M x. {Q} ) ) = ( A ^ N ) )"),
        ("ea3", "eqtr3d", "ea ea2"),
        ("bc", "zcnd", "b"),
        ("eb", "expmuld", "bc qn mn"),
        ("eb2", "oveq2d", "c",
         f"|- ( ph -> ( B ^ ( M x. {Q} ) ) = ( B ^ N ) )"),
        ("eb3", "eqtr3d", "eb eb2"),
        ("s", "oveq12d", "ea3 eb3",
         f"|- ( ph -> ( ( {AM} ^ {Q} ) - ( {BM} ^ {Q} ) ) = "
         "( ( A ^ N ) - ( B ^ N ) ) )"),
        ("qed", "breqtrd", "dv s"),
    ],
)

dvdspwm1dvds = dict(
    label="dvdspwm1dvds", lean="dvd__pow__sub__one__of__dvd", module=GEOM,
    text="If ` M ` divides ` N ` , then ` ( ( A ^ M ) - 1 ) ` divides "
    "` ( ( A ^ N ) - 1 ) ` for an integer ` A ` .  Mathlib also allows "
    "` M = 0 ` .  Compare ~ dvdspwmulm1 .",
    hyps=[HDA[0]] + HDA[2:],
    concl=f"|- ( ph -> ( {AM} - 1 ) || ( ( A ^ N ) - 1 ) )",
    steps=[
        ("o", "1zzd", "", "|- ( ph -> 1 e. ZZ )"),
        ("dv", "dvdspwsubdvds", "a o m n d"),
        ("mz", "nnzd", "m"),
        ("nz", "nn0zd", "n"),
        ("e0", "1exp", "", "|- ( M e. ZZ -> ( 1 ^ M ) = 1 )"),
        ("e1", "syl", "mz e0"),
        ("e2", "oveq2d", "e1",
         f"|- ( ph -> ( {AM} - ( 1 ^ M ) ) = ( {AM} - 1 ) )"),
        ("f0", "1exp", "", "|- ( N e. ZZ -> ( 1 ^ N ) = 1 )"),
        ("f1", "syl", "nz f0"),
        ("f2", "oveq2d", "f1",
         "|- ( ph -> ( ( A ^ N ) - ( 1 ^ N ) ) = ( ( A ^ N ) - 1 ) )"),
        ("qed", "3brtr3d", "dv e2 f2"),
    ],
)

ALL = [fzoprodsplit, geosumgt0, dvdspwsubdvds, dvdspwm1dvds]
