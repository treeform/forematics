"""Geometric series, from Mathlib's Analysis.SpecificLimits lemmas, in the
hypothesis style of geolim."""
AUTHOR = "opus"
SBASIC = "Mathlib.Analysis.SpecificLimits.Basic"
SNORMED = "Mathlib.Analysis.SpecificLimits.Normed"

S0 = "seq 0 ( + , F )"
FK = "( F ` k )"
AK = "( A ^ k )"
P = "( ph /\\ k e. NN0 )"
H1 = ("1", "|- ( ph -> A e. CC )")
H3 = ("3", f"|- ( {P} -> {FK} = {AK} )")
HALF = "( 1 / 2 )"

cvggeo = dict(
    label="cvggeo", lean="summable__geometric__of__norm__lt__one",
    module=SNORMED,
    text="A geometric series with ratio of absolute value less than one "
    "converges.  Compare ~ geolim .",
    hyps=[H1, ("2", "|- ( ph -> ( abs ` A ) < 1 )"), H3],
    concl=f"|- ( ph -> {S0} e. dom ~~> )",
    steps=[
        ("l", "geolim", "1 2 3"),
        ("r", "climrel", ""),
        ("ri", "releldmi", "r",
         f"|- ( {S0} ~~> ( 1 / ( 1 - A ) ) -> {S0} e. dom ~~> )"),
        ("qed", "syl", "l ri"),
    ],
    dvlines=["$d k A $.", "$d k F $.", "$d k ph $."],
)

R = f"( ph /\\ {S0} e. dom ~~> )"
W = f"( {R} /\\ 1 <_ ( abs ` A ) )"
WK = f"( {W} /\\ k e. NN0 )"
G = "( n e. NN0 |-> ( abs ` ( F ` n ) ) )"
GK = f"( {G} ` k )"
B = "( ph /\\ ( abs ` A ) < 1 )"

cvggeob = dict(
    label="cvggeob", lean="summable__geometric__iff__norm__lt__one",
    module=SNORMED,
    text="A geometric series converges exactly when its ratio has "
    "absolute value less than one.  Compare ~ cvggeo .",
    hyps=[H1, ("2", "|- ( ph -> F e. V )"), H3],
    concl=f"|- ( ph -> ( {S0} e. dom ~~> <-> ( abs ` A ) < 1 ) )",
    steps=[
        ("ka", "adantr", "1", f"|- ( {P} -> A e. CC )"),
        ("kk", "simpr", "", f"|- ( {P} -> k e. NN0 )"),
        ("ek", "expcld", "ka kk"),
        ("fc", "eqeltrd", "3 ek"),
        ("rfc", "adantlr", "fc", f"|- ( ( {R} /\\ k e. NN0 ) -> {FK} e. CC )"),
        ("nz", "nn0uz", ""),
        ("z0", "0z", ""),
        ("r0", "a1i", "z0", f"|- ( {R} -> 0 e. ZZ )"),
        ("rv", "adantr", "2", f"|- ( {R} -> F e. V )"),
        ("rd", "simpr", "", f"|- ( {R} -> {S0} e. dom ~~> )"),
        ("f0", "serf0", "nz r0 rv rd rfc"),
        # Assuming 1 <_ ( abs ` A ) , the absolute values of the terms are
        # at least 1 but tend to 0 .
        ("wf0", "adantr", "f0", f"|- ( {W} -> F ~~> 0 )"),
        ("w0", "adantr", "r0", f"|- ( {W} -> 0 e. ZZ )"),
        ("gq", "eqid", "", f"|- {G} = {G}"),
        ("n1", "fveq2", "", "|- ( n = k -> ( F ` n ) = ( F ` k ) )"),
        ("n2", "fveq2d", "n1",
         f"|- ( n = k -> ( abs ` ( F ` n ) ) = ( abs ` {FK} ) )"),
        ("wfc", "adantlr", "rfc", f"|- ( {WK} -> {FK} e. CC )"),
        ("wk", "simpr", "", f"|- ( {WK} -> k e. NN0 )"),
        ("wac", "abscld", "wfc"),
        ("gk", "fvmptd3", "gq n2 wk wac"),
        ("n0x", "nn0ex", ""),
        ("gvi", "mptex", "n0x", f"|- {G} e. _V"),
        ("gv", "a1i", "gvi", f"|- ( {W} -> {G} e. _V )"),
        ("ga", "climabs", "nz wf0 gv w0 wfc gk"),
        ("w3a", "adantlr", "3", f"|- ( ( {R} /\\ k e. NN0 ) -> {FK} = {AK} )"),
        ("w3", "adantlr", "w3a", f"|- ( {WK} -> {FK} = {AK} )"),
        ("wa", "ad3antrrr", "1", f"|- ( {WK} -> A e. CC )"),
        ("e1", "fveq2d", "w3", f"|- ( {WK} -> ( abs ` {FK} ) = ( abs ` {AK} ) )"),
        ("e2", "absexpd", "wa wk"),
        ("gk2", "eqtrd", "gk e1"),
        ("gk3", "eqtrd", "gk2 e2"),
        ("war", "abscld", "wa"),
        ("wl", "simplr", "", f"|- ( {WK} -> 1 <_ ( abs ` A ) )"),
        ("ge", "expge1d", "war wk wl"),
        ("gl", "breqtrrd", "ge gk3"),
        ("gr", "eqeltrd", "gk wac"),
        ("w1", "1red", "", f"|- ( {W} -> 1 e. RR )"),
        ("lc", "climlec2", "nz w0 w1 ga gr gl"),
        ("a0", "abs0", ""),
        ("l0", "breqtrdi", "lc a0"),
        ("o1i", "0lt1", ""),
        ("o1", "a1i", "o1i", f"|- ( {W} -> 0 < 1 )"),
        ("wz", "0red", "", f"|- ( {W} -> 0 e. RR )"),
        ("ni", "ltnled", "wz w1"),
        ("nl", "mpbid", "o1 ni"),
        ("pc", "pm2.65da", "l0 nl"),
        ("ra1", "adantr", "1", f"|- ( {R} -> A e. CC )"),
        ("ra", "abscld", "ra1"),
        ("r1", "1red", "", f"|- ( {R} -> 1 e. RR )"),
        ("rl", "ltnled", "ra r1"),
        ("fw", "mpbird", "pc rl"),
        # The converse is cvggeo .
        ("b1", "adantr", "1", f"|- ( {B} -> A e. CC )"),
        ("b2", "simpr", "", f"|- ( {B} -> ( abs ` A ) < 1 )"),
        ("b3", "adantlr", "3", f"|- ( ( {B} /\\ k e. NN0 ) -> {FK} = {AK} )"),
        ("bw", "cvggeo", "b1 b2 b3"),
        ("qed", "impbida", "fw bw"),
    ],
    dvlines=["$d k n $.", "$d k A $.", "$d k F $.", "$d k V $.",
             "$d k ph $.", "$d n F $."],
)

isumgeohalf = dict(
    label="isumgeohalf", lean="tsum__geometric__two", module=SBASIC,
    text="The geometric series 1 + 1/2 + 1/4 + ... sums to 2.  "
    "Compare ~ geoihalfsum .",
    hyps=[],
    concl=f"|- sum_ k e. NN0 ( {HALF} ^ k ) = 2",
    steps=[
        ("hc", "halfcn", ""),
        ("h0", "halfge0", ""),
        ("hr", "halfre", ""),
        ("ai", "absidi", "hr",
         f"|- ( 0 <_ {HALF} -> ( abs ` {HALF} ) = {HALF} )"),
        ("a", "ax-mp", "h0 ai"),
        ("h1", "halflt1", ""),
        ("lt", "eqbrtri", "a h1"),
        ("gi", "geoisum", "",
         f"|- ( ( {HALF} e. CC /\\ ( abs ` {HALF} ) < 1 ) -> "
         f"sum_ k e. NN0 ( {HALF} ^ k ) = ( 1 / ( 1 - {HALF} ) ) )"),
        ("g", "mp2an", "hc lt gi"),
        ("mh", "1mhlfehlf", ""),
        ("m", "oveq2i", "mh",
         f"|- ( 1 / ( 1 - {HALF} ) ) = ( 1 / {HALF} )"),
        ("c2", "2cn", ""),
        ("n2", "2ne0", ""),
        ("ri", "recrec", "",
         f"|- ( ( 2 e. CC /\\ 2 =/= 0 ) -> ( 1 / {HALF} ) = 2 )"),
        ("r", "mp2an", "c2 n2 ri"),
        ("qed", "3eqtri", "g m r"),
    ],
)

ALL = [cvggeo, cvggeob, isumgeohalf]
