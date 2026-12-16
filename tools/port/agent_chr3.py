"""Integers in a ring of characteristic two (Mathlib.Algebra.CharP.Two)."""
AUTHOR = "opus"
C2 = "Mathlib.Algebra.CharP.Two"
HC = ("c", "|- C = ( chr ` R )")
HL = ("l", "|- L = ( ZRHom ` R )")
HZ = ("z", "|- .0. = ( 0g ` R )")
HU = ("u", "|- .1. = ( 1r ` R )")
T = "( R e. Ring /\\ C = 2 /\\ N e. ZZ )"
LN = "( L ` N )"
IF = "if ( 2 || N , .0. , .1. )"
TE = f"( {T} /\\ 2 || N )"
TO = f"( {T} /\\ -. 2 || N )"

chrtwozrhif = dict(
    label="chrtwozrhif", lean="CharTwo.intCast__eq__ite", module=C2,
    text="In a ring of characteristic two, the image of an integer is zero "
    "if the integer is even and one otherwise.  Compare ~ chrdvds .",
    hyps=[HC, HL, HZ, HU],
    concl=f"|- ( {T} -> {LN} = {IF} )",
    steps=[
        ("r", "simp1", "", f"|- ( {T} -> R e. Ring )"),
        ("c2", "simp2", "", f"|- ( {T} -> C = 2 )"),
        ("n", "simp3", "", f"|- ( {T} -> N e. ZZ )"),
        ("a1", "simpr", "", f"|- ( {TE} -> 2 || N )"),
        ("a2", "adantr", "c2", f"|- ( {TE} -> C = 2 )"),
        ("a3", "breq1d", "a2", f"|- ( {TE} -> ( C || N <-> 2 || N ) )"),
        ("a4", "mpbird", "a1 a3"),
        ("a5", "adantr", "r", f"|- ( {TE} -> R e. Ring )"),
        ("a6", "adantr", "n", f"|- ( {TE} -> N e. ZZ )"),
        ("a70", "chrdvds", "c l z", f"|- ( ( R e. Ring /\\ N e. ZZ ) -> "
         f"( C || N <-> {LN} = .0. ) )"),
        ("a7", "syl2anc", "a5 a6 a70"),
        ("a8", "mpbid", "a4 a7"),
        ("a9", "iftrued", "a1", f"|- ( {TE} -> {IF} = .0. )"),
        ("ae", "eqtr4d", "a8 a9"),
        ("b1", "simpr", "", f"|- ( {TO} -> -. 2 || N )"),
        ("b5", "adantr", "r", f"|- ( {TO} -> R e. Ring )"),
        ("b6", "adantr", "n", f"|- ( {TO} -> N e. ZZ )"),
        ("b20", "oddm1even", "",
         "|- ( N e. ZZ -> ( -. 2 || N <-> 2 || ( N - 1 ) ) )"),
        ("b21", "syl", "b6 b20"),
        ("b2", "mpbid", "b1 b21"),
        ("b3", "adantr", "c2", f"|- ( {TO} -> C = 2 )"),
        ("b4", "breq1d", "b3",
         f"|- ( {TO} -> ( C || ( N - 1 ) <-> 2 || ( N - 1 ) ) )"),
        ("b7", "mpbird", "b2 b4"),
        ("one", "1zzd", "", f"|- ( {TO} -> 1 e. ZZ )"),
        ("b80", "chrcong", "c l z", "|- ( ( R e. Ring /\\ N e. ZZ /\\ "
         f"1 e. ZZ ) -> ( C || ( N - 1 ) <-> {LN} = ( L ` 1 ) ) )"),
        ("b8", "syl3anc", "b5 b6 one b80"),
        ("b9", "mpbid", "b7 b8"),
        ("b100", "zrh1", "l u", "|- ( R e. Ring -> ( L ` 1 ) = .1. )"),
        ("b10", "syl", "b5 b100"),
        ("b11", "eqtrd", "b9 b10"),
        ("b12", "iffalsed", "b1", f"|- ( {TO} -> {IF} = .1. )"),
        ("be", "eqtr4d", "b11 b12"),
        ("qed", "pm2.61dan", "ae be"),
    ],
)

chrtwozrh01 = dict(
    label="chrtwozrh01", lean="CharTwo.intCast__cases", module=C2,
    text="In a ring of characteristic two, the image of every integer is "
    "zero or one.  Compare ~ chrtwozrhif .",
    hyps=[HC, HL, HZ, HU],
    concl=f"|- ( {T} -> ( {LN} = .0. \\/ {LN} = .1. ) )",
    steps=[
        ("a", "chrtwozrhif", "c l z u", f"|- ( {T} -> {LN} = {IF} )"),
        ("b", "ifeqor", "", f"|- ( {IF} = .0. \\/ {IF} = .1. )"),
        ("c", "a1i", "b", f"|- ( {T} -> ( {IF} = .0. \\/ {IF} = .1. ) )"),
        ("d1", "eqeq1d", "a", f"|- ( {T} -> ( {LN} = .0. <-> "
         f"{IF} = .0. ) )"),
        ("d2", "eqeq1d", "a", f"|- ( {T} -> ( {LN} = .1. <-> "
         f"{IF} = .1. ) )"),
        ("d", "orbi12d", "d1 d2"),
        ("qed", "mpbird", "c d"),
    ],
)

ALL = [chrtwozrhif, chrtwozrh01]
