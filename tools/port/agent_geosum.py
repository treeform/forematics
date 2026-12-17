"""Finite geometric sums ` sum_ k e. ( 0 ..^ N ) ( A ^ k ) ` and sums over
half-open integer ranges, from Mathlib's Algebra.Ring.GeomSum and
Algebra.BigOperators.Intervals.  Mathlib's ` range n ` is ` ( 0 ..^ N ) `
and ` Ico m n ` is ` ( M ..^ N ) `."""
AUTHOR = "opus"
GEOM = "Mathlib.Algebra.Ring.GeomSum"
INTV = "Mathlib.Algebra.BigOperators.Intervals"
LOCF = "Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite"

AND = "/\\"
KC = f"( ph {AND} k e. ( M ..^ N ) )"
K0 = f"( ph {AND} k e. ( 0 ..^ N ) )"
HACC = ("a", "|- ( ph -> A e. CC )")
HN0 = ("n", "|- ( ph -> N e. NN0 )")


def S(rng, body="( A ^ k )"):
    """The sum of ` body ` over ` rng ` with bound variable ` k `."""
    return f"sum_ k e. {rng} {body}"


def nuz(tag, src):
    """From ` ( ph -> N e. NN0 ) ` to ` ( ph -> N e. ( ZZ>= ` 0 ) ) `."""
    return [(tag, "eleqtrdi", f"{src} nn0uz0")]


def kpow(ctx, rng, tag, a="a"):
    """Closure of ` ( A ^ k ) ` for k in ` ( 0 ..^ N ) ` (steps end in
    tag)."""
    return [
        (tag + "k", "elfzonn0", "", f"|- ( k e. {rng} -> k e. NN0 )"),
        (tag + "kn", "adantl", tag + "k", f"|- ( {ctx} -> k e. NN0 )"),
        (tag + "a", "adantr", a, f"|- ( {ctx} -> A e. CC )"),
        (tag, "expcld", f"{tag}a {tag}kn"),
    ]


fzosumsplit = dict(
    label="fzosumsplit", lean="Finset.sum__Ico__consecutive", module=INTV,
    text="Split a finite sum over a half-open integer range into two "
    "consecutive pieces.  Compare ~ fzosplit and ~ fsumsplit .",
    dvlines=["$d k M $.", "$d k N $.", "$d k P $.", "$d k ph $."],
    hyps=[("n", "|- ( ph -> N e. ( M ... P ) )"),
          ("a", f"|- ( ( ph {AND} k e. ( M ..^ P ) ) -> A e. CC )")],
    concl=f"|- ( ph -> {S('( M ..^ P )', 'A')} = "
    f"( {S('( M ..^ N )', 'A')} + {S('( N ..^ P )', 'A')} ) )",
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
        ("qed", "fsumsplit", "d u f a"),
    ],
)

fzosumsub = dict(
    label="fzosumsub", lean="Finset.sum__Ico__eq__sub", module=INTV,
    text="A finite sum over ` ( M ..^ N ) ` is the difference of the sums "
    "over ` ( 0 ..^ N ) ` and ` ( 0 ..^ M ) ` .  Compare ~ fzosumsplit .",
    dvlines=["$d k M $.", "$d k N $.", "$d k ph $."],
    hyps=[("m", "|- ( ph -> M e. ( 0 ... N ) )"),
          ("a", f"|- ( {K0} -> A e. CC )")],
    concl=f"|- ( ph -> {S('( M ..^ N )', 'A')} = "
    f"( {S('( 0 ..^ N )', 'A')} - {S('( 0 ..^ M )', 'A')} ) )",
    steps=[
        ("s", "fzosumsplit", "m a"),
        ("f0", "fzofi", "", "|- ( 0 ..^ M ) e. Fin"),
        ("f", "a1i", "f0", "|- ( ph -> ( 0 ..^ M ) e. Fin )"),
        ("g0", "fzofi", "", "|- ( M ..^ N ) e. Fin"),
        ("g", "a1i", "g0", "|- ( ph -> ( M ..^ N ) e. Fin )"),
        ("u3", "elfzuz3", "", "|- ( M e. ( 0 ... N ) -> "
         "N e. ( ZZ>= ` M ) )"),
        ("u3a", "syl", "m u3"),
        ("ss2", "fzoss2", "", "|- ( N e. ( ZZ>= ` M ) -> "
         "( 0 ..^ M ) C_ ( 0 ..^ N ) )"),
        ("ss2a", "syl", "u3a ss2"),
        ("k2", "sselda", "ss2a",
         f"|- ( ( ph {AND} k e. ( 0 ..^ M ) ) -> k e. ( 0 ..^ N ) )"),
        ("c2", "syldan", "k2 a",
         f"|- ( ( ph {AND} k e. ( 0 ..^ M ) ) -> A e. CC )"),
        ("u1", "elfzuz", "", "|- ( M e. ( 0 ... N ) -> "
         "M e. ( ZZ>= ` 0 ) )"),
        ("u1a", "syl", "m u1"),
        ("ss1", "fzoss1", "", "|- ( M e. ( ZZ>= ` 0 ) -> "
         "( M ..^ N ) C_ ( 0 ..^ N ) )"),
        ("ss1a", "syl", "u1a ss1"),
        ("k1", "sselda", "ss1a", f"|- ( {KC} -> k e. ( 0 ..^ N ) )"),
        ("c1", "syldan", "k1 a", f"|- ( {KC} -> A e. CC )"),
        ("sm", "fsumcl", "f c2"),
        ("sn", "fsumcl", "g c1"),
        ("p", "pncan2d", "sm sn"),
        ("o", "oveq1d", "s", f"|- ( ph -> ( {S('( 0 ..^ N )', 'A')} - "
         f"{S('( 0 ..^ M )', 'A')} ) = ( ( {S('( 0 ..^ M )', 'A')} + "
         f"{S('( M ..^ N )', 'A')} ) - {S('( 0 ..^ M )', 'A')} ) )"),
        ("e", "eqtrd", "o p"),
        ("qed", "eqcomd", "e"),
    ],
)

SP1 = S("( 0 ..^ ( N + 1 ) )", "A")
SN = S("( 0 ..^ N )", "A")
fzosump1sub = dict(
    label="fzosump1sub", lean="Finset.sum__range__succ__sub__sum",
    module=INTV,
    text="The difference of consecutive partial sums is the last term.  "
    "Compare ~ fzosump1 .",
    dvlines=["$d k B $.", "$d k N $.", "$d k ph $."],
    hyps=[HN0, ("a", f"|- ( ( ph {AND} k e. ( 0 ... N ) ) -> A e. CC )"),
          ("b", "|- ( k = N -> A = B )")],
    concl=f"|- ( ph -> ( {SP1} - {SN} ) = B )",
    steps=[
        ("nn0uz0", "nn0uz", ""),
    ] + nuz("u", "n") + [
        ("p", "fzosump1", "u a b"),
        ("f0", "fzofi", "", "|- ( 0 ..^ N ) e. Fin"),
        ("f", "a1i", "f0", "|- ( ph -> ( 0 ..^ N ) e. Fin )"),
        ("ss0", "fzossfz", "", "|- ( 0 ..^ N ) C_ ( 0 ... N )"),
        ("ss", "a1i", "ss0", "|- ( ph -> ( 0 ..^ N ) C_ ( 0 ... N ) )"),
        ("kk", "sselda", "ss", f"|- ( {K0} -> k e. ( 0 ... N ) )"),
        ("c", "syldan", "kk a", f"|- ( {K0} -> A e. CC )"),
        ("sc", "fsumcl", "f c"),
        ("r", "ralrimiva", "a",
         "|- ( ph -> A. k e. ( 0 ... N ) A e. CC )"),
        ("q", "eleq1d", "b", "|- ( k = N -> ( A e. CC <-> B e. CC ) )"),
        ("nf0", "nn0fz0", "", "|- ( N e. NN0 <-> N e. ( 0 ... N ) )"),
        ("nf", "sylib", "n nf0"),
        ("bc", "rspcdva", "q r nf"),
        ("o", "oveq1d", "p",
         f"|- ( ph -> ( {SP1} - {SN} ) = ( ( {SN} + B ) - {SN} ) )"),
        ("pc", "pncan2d", "sc bc"),
        ("qed", "eqtrd", "o pc"),
    ],
)

SM1 = S("( ( M + 1 ) ..^ N )", "A")
fzosum1p = dict(
    label="fzosum1p", lean="Finset.sum__eq__sum__Ico__succ__bot",
    module=LOCF,
    text="Separate out the first term in a finite sum over a half-open "
    "integer range.  Compare ~ fsum1p and ~ fzosump1 .",
    dvlines=["$d k B $.", "$d k M $.", "$d k N $.", "$d k ph $."],
    hyps=[("m", "|- ( ph -> M e. ZZ )"),
          ("n", "|- ( ph -> N e. ( ZZ>= ` ( M + 1 ) ) )"),
          ("a", f"|- ( {KC} -> A e. CC )"),
          ("b", "|- ( k = M -> A = B )")],
    concl=f"|- ( ph -> {S('( M ..^ N )', 'A')} = ( B + {SM1} ) )",
    steps=[
        ("u0", "eluzp1m1", "", "|- ( ( M e. ZZ /\\ N e. "
         "( ZZ>= ` ( M + 1 ) ) ) -> ( N - 1 ) e. ( ZZ>= ` M ) )"),
        ("u", "syl2anc", "m n u0"),
        ("nz0", "eluzelz", "", "|- ( N e. ( ZZ>= ` ( M + 1 ) ) -> "
         "N e. ZZ )"),
        ("nz", "syl", "n nz0"),
        ("v0", "fzoval", "", "|- ( N e. ZZ -> ( M ..^ N ) = "
         "( M ... ( N - 1 ) ) )"),
        ("v", "syl", "nz v0"),
        ("ae", "eleq2d", "v", "|- ( ph -> ( k e. ( M ..^ N ) <-> "
         "k e. ( M ... ( N - 1 ) ) ) )"),
        ("ae2", "biimpar", "ae",
         f"|- ( ( ph {AND} k e. ( M ... ( N - 1 ) ) ) -> "
         "k e. ( M ..^ N ) )"),
        ("a2", "syldan", "ae2 a",
         f"|- ( ( ph {AND} k e. ( M ... ( N - 1 ) ) ) -> A e. CC )"),
        ("p", "fsum1p", "u a2 b"),
        ("w0", "fzoval", "", "|- ( N e. ZZ -> ( ( M + 1 ) ..^ N ) = "
         "( ( M + 1 ) ... ( N - 1 ) ) )"),
        ("w", "syl", "nz w0"),
        ("sv", "sumeq1d", "v", f"|- ( ph -> {S('( M ..^ N )', 'A')} = "
         f"{S('( M ... ( N - 1 ) )', 'A')} )"),
        ("sw", "sumeq1d", "w", f"|- ( ph -> {SM1} = "
         f"{S('( ( M + 1 ) ... ( N - 1 ) )', 'A')} )"),
        ("sw2", "oveq2d", "sw", f"|- ( ph -> ( B + {SM1} ) = ( B + "
         f"{S('( ( M + 1 ) ... ( N - 1 ) )', 'A')} ) )"),
        ("qed", "3eqtr4d", "p sv sw2"),
    ],
)


def geoico(neg):
    """` ( sum_ k e. ( M ..^ N ) ( A ^ k ) x. ( A - 1 ) ) ` (or with
    ` ( 1 - A ) ` when neg) as a difference of two powers."""
    f = "( 1 - A )" if neg else "( A - 1 )"
    t = "( ( A ^ k ) - ( A ^ ( k + 1 ) ) )" if neg else \
        "( ( A ^ ( k + 1 ) ) - ( A ^ k ) )"
    r = "( ( A ^ M ) - ( A ^ N ) )" if neg else "( ( A ^ N ) - ( A ^ M ) )"
    sm = S("( M ..^ N )")
    ctx = KC
    jc = f"( ph {AND} j e. ( M ... N ) )"
    steps = [
        ("ku", "elfzouz", "", "|- ( k e. ( M ..^ N ) -> "
         "k e. ( ZZ>= ` M ) )"),
        ("kn0", "eluznn0", "", "|- ( ( M e. NN0 /\\ k e. ( ZZ>= ` M ) ) "
         "-> k e. NN0 )"),
        ("kn", "syl2an", "m ku kn0"),
        ("aa", "adantr", "a", f"|- ( {ctx} -> A e. CC )"),
        ("ek", "expcld", "aa kn"),
        ("ep", "expp1d", "aa kn"),
        ("one", "1cnd", "", f"|- ( {ctx} -> 1 e. CC )"),
        ("mr", "mulridd", "ek"),
        ("mr2", "eqcomd", "mr"),
    ]
    if neg:
        steps += [
            ("sd", "subdid", "ek one aa"),
            ("t1", "oveq12d", "mr2 ep",
             f"|- ( {ctx} -> {t} = ( ( ( A ^ k ) x. 1 ) - "
             "( ( A ^ k ) x. A ) ) )"),
        ]
    else:
        steps += [
            ("sd", "subdid", "ek aa one"),
            ("t1", "oveq12d", "ep mr2",
             f"|- ( {ctx} -> {t} = ( ( ( A ^ k ) x. A ) - "
             "( ( A ^ k ) x. 1 ) ) )"),
        ]
    eqs = [
        ("hj", "oveq2", "", "|- ( j = k -> ( A ^ j ) = ( A ^ k ) )"),
        ("hj1", "oveq2", "",
         "|- ( j = ( k + 1 ) -> ( A ^ j ) = ( A ^ ( k + 1 ) ) )"),
        ("hm", "oveq2", "", "|- ( j = M -> ( A ^ j ) = ( A ^ M ) )"),
        ("hn", "oveq2", "", "|- ( j = N -> ( A ^ j ) = ( A ^ N ) )"),
        ("ju", "elfzuz", "", "|- ( j e. ( M ... N ) -> "
         "j e. ( ZZ>= ` M ) )"),
        ("jn0", "eluznn0", "", "|- ( ( M e. NN0 /\\ j e. ( ZZ>= ` M ) ) "
         "-> j e. NN0 )"),
        ("jn", "syl2an", "m ju jn0"),
        ("ja", "adantr", "a", f"|- ( {jc} -> A e. CC )"),
        ("jc", "expcld", "ja jn"),
    ]
    tel = "telfsumo" if neg else "telfsumo2"
    steps += [
        ("t2", "eqtr4d", "sd t1"),
        ("s2", "sumeq2dv", "t2"),
        ("o1", "1cnd", "", "|- ( ph -> 1 e. CC )"),
        ("am1", "subcld", "o1 a" if neg else "a o1"),
        ("fi0", "fzofi", "", "|- ( M ..^ N ) e. Fin"),
        ("fi", "a1i", "fi0", "|- ( ph -> ( M ..^ N ) e. Fin )"),
        ("mc", "fsummulc1", "fi am1 ek"),
    ] + eqs + [
        ("tl", tel, "hj hj1 hm hn n jc",
         f"|- ( ph -> {S('( M ..^ N )', t)} = {r} )"),
        ("qed", "3eqtrd", "mc s2 tl"),
    ]
    return dict(
        label="geofzomulneg" if neg else "geofzomul",
        lean="geom__sum__Ico__mul__neg" if neg else "geom__sum__Ico__mul",
        module=GEOM,
        text=("A finite geometric sum over ` ( M ..^ N ) ` times "
              f"` {f} ` is ` {r} ` .  Unlike ~ geoserg , no hypothesis "
              "` A =/= 1 ` is needed."),
        dvlines=["$d j k A $.", "$d j k M $.", "$d j k N $.",
                 "$d j k ph $."],
        hyps=[HACC, ("m", "|- ( ph -> M e. NN0 )"),
              ("n", "|- ( ph -> N e. ( ZZ>= ` M ) )")],
        concl=f"|- ( ph -> ( {sm} x. {f} ) = {r} )",
        steps=steps,
    )


geofzomul = geoico(False)
geofzomulneg = geoico(True)

G0 = S("( 0 ..^ N )")
DVG = ["$d k A $.", "$d k N $.", "$d k ph $."]
geomulneg = dict(
    label="geomulneg", lean="geom__sum__mul__neg", module=GEOM,
    text="A finite geometric sum times ` ( 1 - A ) ` .  Unlike ~ geoser , "
    "no hypothesis ` A =/= 1 ` is needed.  Compare ~ pwm1geoser .",
    dvlines=DVG,
    hyps=[HACC, HN0],
    concl=f"|- ( ph -> ( {G0} x. ( 1 - A ) ) = ( 1 - ( A ^ N ) ) )",
    steps=[
        ("nn0uz0", "nn0uz", ""),
        ("z0", "0nn0", ""),
        ("z", "a1i", "z0", "|- ( ph -> 0 e. NN0 )"),
    ] + nuz("u", "n") + [
        ("g", "geofzomulneg", "a z u", f"|- ( ph -> ( {G0} x. ( 1 - A ) ) = "
         "( ( A ^ 0 ) - ( A ^ N ) ) )"),
        ("e0", "exp0d", "a"),
        ("e", "oveq1d", "e0", "|- ( ph -> ( ( A ^ 0 ) - ( A ^ N ) ) = "
         "( 1 - ( A ^ N ) ) )"),
        ("qed", "eqtrd", "g e"),
    ],
)

GP1 = S("( 0 ..^ ( N + 1 ) )")
geosump1 = dict(
    label="geosump1", lean="geom__sum__succ'", module=GEOM,
    text="Separate out the last term of a finite geometric sum.  Compare "
    "~ fzosump1 .",
    dvlines=DVG,
    hyps=[HACC, HN0],
    concl=f"|- ( ph -> {GP1} = ( ( A ^ N ) + {G0} ) )",
    steps=[
        ("nn0uz0", "nn0uz", ""),
    ] + nuz("u", "n") + [
        ("fk", "elfznn0", "", "|- ( k e. ( 0 ... N ) -> k e. NN0 )"),
        ("fkn", "adantl", "fk",
         f"|- ( ( ph {AND} k e. ( 0 ... N ) ) -> k e. NN0 )"),
        ("fa", "adantr", "a",
         f"|- ( ( ph {AND} k e. ( 0 ... N ) ) -> A e. CC )"),
        ("fc", "expcld", "fa fkn"),
        ("h", "oveq2", "", "|- ( k = N -> ( A ^ k ) = ( A ^ N ) )"),
        ("p", "fzosump1", "u fc h"),
        ("f0", "fzofi", "", "|- ( 0 ..^ N ) e. Fin"),
        ("f", "a1i", "f0", "|- ( ph -> ( 0 ..^ N ) e. Fin )"),
    ] + kpow(K0, "( 0 ..^ N )", "c") + [
        ("sc", "fsumcl", "f c"),
        ("an", "expcld", "a n"),
        ("ac", "addcomd", "sc an"),
        ("qed", "eqtrd", "p ac"),
    ],
)

geosump1b = dict(
    label="geosump1b", lean="geom__sum__succ", module=GEOM,
    text="A finite geometric sum with one more term is ` A ` times the "
    "shorter sum plus one.  Compare ~ geosump1 .",
    dvlines=DVG,
    hyps=[HACC, HN0],
    concl=f"|- ( ph -> {GP1} = ( ( A x. {G0} ) + 1 ) )",
    steps=[
        ("nn0uz0", "nn0uz", ""),
        ("z0", "0nn0", ""),
        ("z", "a1i", "z0", "|- ( ph -> 0 e. NN0 )"),
    ] + nuz("u", "n") + [
        ("g", "geofzomul", "a z u", f"|- ( ph -> ( {G0} x. ( A - 1 ) ) = "
         "( ( A ^ N ) - ( A ^ 0 ) ) )"),
        ("e0", "exp0d", "a"),
        ("g2", "oveq2d", "e0", "|- ( ph -> ( ( A ^ N ) - ( A ^ 0 ) ) = "
         "( ( A ^ N ) - 1 ) )"),
        ("g3", "eqtrd", "g g2"),
        ("f0", "fzofi", "", "|- ( 0 ..^ N ) e. Fin"),
        ("f", "a1i", "f0", "|- ( ph -> ( 0 ..^ N ) e. Fin )"),
    ] + kpow(K0, "( 0 ..^ N )", "c") + [
        ("sc", "fsumcl", "f c"),
        ("one", "1cnd", "", "|- ( ph -> 1 e. CC )"),
        ("sd", "subdid", "sc a one"),
        ("mr", "mulridd", "sc"),
        ("sd2", "oveq2d", "mr", f"|- ( ph -> ( ( {G0} x. A ) - "
         f"( {G0} x. 1 ) ) = ( ( {G0} x. A ) - {G0} ) )"),
        ("t", "eqtrd", "sd sd2"),
        ("h", "eqtr3d", "t g3"),
        ("mc", "mulcomd", "a sc"),
        ("mc2", "oveq1d", "mc", f"|- ( ph -> ( ( A x. {G0} ) - {G0} ) = "
         f"( ( {G0} x. A ) - {G0} ) )"),
        ("h2", "eqtrd", "mc2 h"),
        ("an", "expcld", "a n"),
        ("as", "mulcld", "a sc"),
        ("bi", "addsubeq4d", "sc an as one"),
        ("e", "mpbird", "h2 bi"),
        ("p", "geosump1", "a n", f"|- ( ph -> {GP1} = ( ( A ^ N ) + {G0} ) )"),
        ("ac", "addcomd", "an sc"),
        ("qed", "3eqtrd", "p ac e"),
    ],
)

geosum1 = dict(
    label="geosum1", lean="geom__sum__one", module=GEOM,
    text="A finite geometric sum with one term is one.",
    dvlines=["$d k A $."],
    hyps=[],
    concl=f"|- ( A e. CC -> {S('( 0 ..^ 1 )')} = 1 )",
    steps=[
        ("fzo01", "fzo01", ""),
        ("s1", "sumeq1i", "fzo01", f"|- {S('( 0 ..^ 1 )')} = "
         f"{S('{ 0 }')}"),
        ("h", "oveq2", "", "|- ( k = 0 -> ( A ^ k ) = ( A ^ 0 ) )"),
        ("sn", "sumsn", "h", f"|- ( ( 0 e. ZZ /\\ ( A ^ 0 ) e. CC ) -> "
         f"{S('{ 0 }')} = ( A ^ 0 ) )"),
        ("z", "0z", ""),
        ("e0", "exp0", "", "|- ( A e. CC -> ( A ^ 0 ) = 1 )"),
        ("ax", "ax-1cn", ""),
        ("c", "eqeltrdi", "e0 ax"),
        ("sn2", "sylancr", "z c sn"),
        ("t", "eqtrid", "s1 sn2"),
        ("qed", "eqtrd", "t e0"),
    ],
)

geosum2 = dict(
    label="geosum2", lean="geom__sum__two", module=GEOM,
    text="A finite geometric sum with two terms.",
    dvlines=["$d k A $."],
    hyps=[],
    concl=f"|- ( A e. CC -> {S('( 0 ..^ 2 )')} = ( A + 1 ) )",
    steps=[
        ("i", "id", "", "|- ( A e. CC -> A e. CC )"),
        ("o0", "1nn0", ""),
        ("o", "a1i", "o0", "|- ( A e. CC -> 1 e. NN0 )"),
        ("p", "geosump1", "i o", f"|- ( A e. CC -> "
         f"{S('( 0 ..^ ( 1 + 1 ) )')} = ( ( A ^ 1 ) + "
         f"{S('( 0 ..^ 1 )')} ) )"),
        ("r0", "1p1e2", ""),
        ("r", "oveq2i", "r0", "|- ( 0 ..^ ( 1 + 1 ) ) = ( 0 ..^ 2 )"),
        ("s", "sumeq1i", "r", f"|- {S('( 0 ..^ ( 1 + 1 ) )')} = "
         f"{S('( 0 ..^ 2 )')}"),
        ("q", "eqtr3id", "s p"),
        ("e1", "exp1", "", "|- ( A e. CC -> ( A ^ 1 ) = A )"),
        ("g1", "geosum1", "", f"|- ( A e. CC -> {S('( 0 ..^ 1 )')} = 1 )"),
        ("e", "oveq12d", "e1 g1", f"|- ( A e. CC -> ( ( A ^ 1 ) + "
         f"{S('( 0 ..^ 1 )')} ) = ( A + 1 ) )"),
        ("qed", "eqtrd", "q e"),
    ],
)

G1 = S("( 0 ..^ N )", "( 1 ^ k )")
geo1sum = dict(
    label="geo1sum", lean="one__geom__sum", module=GEOM,
    text="A finite geometric sum with ratio one counts its terms.",
    dvlines=["$d k N $."],
    hyps=[],
    concl=f"|- ( N e. NN0 -> {G1} = N )",
    steps=[
        ("kz", "elfzoelz", "", "|- ( k e. ( 0 ..^ N ) -> k e. ZZ )"),
        ("ex", "1exp", "", "|- ( k e. ZZ -> ( 1 ^ k ) = 1 )"),
        ("e", "syl", "kz ex"),
        ("e2", "adantl", "e",
         f"|- ( ( N e. NN0 {AND} k e. ( 0 ..^ N ) ) -> ( 1 ^ k ) = 1 )"),
        ("s", "sumeq2dv", "e2"),
        ("fi", "fzofi", "", "|- ( 0 ..^ N ) e. Fin"),
        ("ax", "ax-1cn", ""),
        ("c0", "fsumconst", "", f"|- ( ( ( 0 ..^ N ) e. Fin {AND} "
         f"1 e. CC ) -> {S('( 0 ..^ N )', '1')} = "
         "( ( # ` ( 0 ..^ N ) ) x. 1 ) )"),
        ("c", "mp2an", "fi ax c0"),
        ("t", "eqtrdi", "s c"),
        ("h0", "hashfzo0", "",
         "|- ( N e. NN0 -> ( # ` ( 0 ..^ N ) ) = N )"),
        ("h", "oveq1d", "h0", "|- ( N e. NN0 -> "
         "( ( # ` ( 0 ..^ N ) ) x. 1 ) = ( N x. 1 ) )"),
        ("nc", "nn0cn", "", "|- ( N e. NN0 -> N e. CC )"),
        ("mr0", "mulrid", "", "|- ( N e. CC -> ( N x. 1 ) = N )"),
        ("mr", "syl", "nc mr0"),
        ("qed", "3eqtrd", "t h mr"),
    ],
)

GA = S("( 0 ..^ N )", "( ( A + 1 ) ^ k )")
geop1mul = dict(
    label="geop1mul", lean="geom__sum__mul__add", module=GEOM,
    text="A finite geometric sum with ratio ` ( A + 1 ) ` times ` A ` , "
    "plus one, is ` ( ( A + 1 ) ^ N ) ` .  Compare ~ geofzomul .",
    dvlines=DVG,
    hyps=[HACC, HN0],
    concl=f"|- ( ph -> ( ( {GA} x. A ) + 1 ) = ( ( A + 1 ) ^ N ) )",
    steps=[
        ("nn0uz0", "nn0uz", ""),
        ("z0", "0nn0", ""),
        ("z", "a1i", "z0", "|- ( ph -> 0 e. NN0 )"),
    ] + nuz("u", "n") + [
        ("one", "1cnd", "", "|- ( ph -> 1 e. CC )"),
        ("b", "addcld", "a one"),
        ("g", "geofzomul", "b z u", f"|- ( ph -> ( {GA} x. ( ( A + 1 ) - 1 ) ) "
         "= ( ( ( A + 1 ) ^ N ) - ( ( A + 1 ) ^ 0 ) ) )"),
        ("pc", "pncand", "a one"),
        ("o", "oveq2d", "pc", f"|- ( ph -> ( {GA} x. ( ( A + 1 ) - 1 ) ) "
         f"= ( {GA} x. A ) )"),
        ("e0", "exp0d", "b"),
        ("r", "oveq2d", "e0", "|- ( ph -> ( ( ( A + 1 ) ^ N ) - "
         "( ( A + 1 ) ^ 0 ) ) = ( ( ( A + 1 ) ^ N ) - 1 ) )"),
        ("t", "eqtr3d", "o g"),
        ("t2", "eqtrd", "t r"),
        ("t3", "oveq1d", "t2", f"|- ( ph -> ( ( {GA} x. A ) + 1 ) = "
         "( ( ( ( A + 1 ) ^ N ) - 1 ) + 1 ) )"),
        ("bn", "expcld", "b n"),
        ("np", "npcand", "bn one"),
        ("qed", "eqtrd", "t3 np"),
    ],
)

E = "( ( N - k ) - 1 )"
GS = S("( 0 ..^ N )", f"( ( A ^ k ) x. ( A ^ {E} ) )")
geosumself = dict(
    label="geosumself", lean=None, module=GEOM,
    text="A sum of products of two powers of ` A ` whose exponents add up "
    "to ` ( N - 1 ) ` .  This is Mathlib's geom sum two self lemma, "
    "the diagonal case of ~ pwdif .",
    dvlines=DVG,
    hyps=[HACC, ("n", "|- ( ph -> N e. NN )")],
    concl=f"|- ( ph -> {GS} = ( N x. ( A ^ ( N - 1 ) ) ) )",
    steps=[
        ("k0", "elfzonn0", "", "|- ( k e. ( 0 ..^ N ) -> k e. NN0 )"),
        ("kn", "adantl", "k0", f"|- ( {K0} -> k e. NN0 )"),
        ("aa", "adantr", "a", f"|- ( {K0} -> A e. CC )"),
        ("um", "ubmelm1fzo", "",
         f"|- ( k e. ( 0 ..^ N ) -> {E} e. ( 0 ..^ N ) )"),
        ("um2", "elfzonn0", "", f"|- ( {E} e. ( 0 ..^ N ) -> "
         f"{E} e. NN0 )"),
        ("en0", "syl", "um um2"),
        ("en", "adantl", "en0", f"|- ( {K0} -> {E} e. NN0 )"),
        ("ex", "expaddd", "aa en kn"),
        ("kc", "nn0cnd", "kn"),
        ("nc0", "nncnd", "n"),
        ("nc", "adantr", "nc0", f"|- ( {K0} -> N e. CC )"),
        ("nkc", "subcld", "nc kc"),
        ("one", "1cnd", "", f"|- ( {K0} -> 1 e. CC )"),
        ("e1", "addsubassd", "kc nkc one"),
        ("e2a", "pncan3d", "kc nc"),
        ("e2", "oveq1d", "e2a", f"|- ( {K0} -> ( ( k + ( N - k ) ) - 1 ) "
         "= ( N - 1 ) )"),
        ("e3", "eqtr3d", "e1 e2"),
        ("e4", "oveq2d", "e3", f"|- ( {K0} -> ( A ^ ( k + {E} ) ) = "
         "( A ^ ( N - 1 ) ) )"),
        ("t", "eqtr3d", "ex e4"),
        ("s", "sumeq2dv", "t"),
        ("f0", "fzofi", "", "|- ( 0 ..^ N ) e. Fin"),
        ("f", "a1i", "f0", "|- ( ph -> ( 0 ..^ N ) e. Fin )"),
        ("nm0", "nnm1nn0", "", "|- ( N e. NN -> ( N - 1 ) e. NN0 )"),
        ("nm", "syl", "n nm0"),
        ("ac", "expcld", "a nm"),
        ("c0", "fsumconst", "", f"|- ( ( ( 0 ..^ N ) e. Fin {AND} "
         "( A ^ ( N - 1 ) ) e. CC ) -> "
         f"{S('( 0 ..^ N )', '( A ^ ( N - 1 ) )')} = "
         "( ( # ` ( 0 ..^ N ) ) x. ( A ^ ( N - 1 ) ) ) )"),
        ("c", "syl2anc", "f ac c0"),
        ("nn", "nnnn0d", "n"),
        ("h0", "hashfzo0", "",
         "|- ( N e. NN0 -> ( # ` ( 0 ..^ N ) ) = N )"),
        ("h1", "syl", "nn h0"),
        ("h", "oveq1d", "h1", "|- ( ph -> ( ( # ` ( 0 ..^ N ) ) x. "
         "( A ^ ( N - 1 ) ) ) = ( N x. ( A ^ ( N - 1 ) ) ) )"),
        ("qed", "3eqtrd", "s c h"),
    ],
)

ALL = [fzosumsplit, fzosumsub, fzosump1sub, fzosum1p, geofzomul,
       geofzomulneg, geomulneg, geosump1, geosump1b, geosum1, geosum2,
       geo1sum, geop1mul, geosumself]
