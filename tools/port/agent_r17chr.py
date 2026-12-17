"""Integers in a ring of characteristic two, second pass
(Mathlib.Algebra.CharP.Two)."""
AUTHOR = "opus"
C2 = "Mathlib.Algebra.CharP.Two"
HC = ("c", "|- C = ( chr ` R )")
HL = ("l", "|- L = ( ZRHom ` R )")
HZ = ("z", "|- .0. = ( 0g ` R )")
HU = ("u", "|- .1. = ( 1r ` R )")
T = "( R e. Ring /\\ C = 2 /\\ N e. ZZ )"
NM = "( N mod 2 )"
DF = f"( N - {NM} )"

chrtwozrhmod = dict(
    label="chrtwozrhmod", lean="CharTwo.natCast__eq__mod", module=C2,
    text="In a ring of characteristic two, the image of an integer equals "
    "the image of its remainder modulo two.  Compare ~ chrtwozrhif .",
    hyps=[HC, HL, HZ],
    concl=f"|- ( {T} -> ( L ` N ) = ( L ` {NM} ) )",
    steps=[
        ("r", "simp1", "", f"|- ( {T} -> R e. Ring )"),
        ("c2", "simp2", "", f"|- ( {T} -> C = 2 )"),
        ("n", "simp3", "", f"|- ( {T} -> N e. ZZ )"),
        ("t0", "2nn", ""),
        ("t", "a1i", "t0", f"|- ( {T} -> 2 e. NN )"),
        ("m0", "zmodcl", "", f"|- ( ( N e. ZZ /\\ 2 e. NN ) -> "
         f"{NM} e. NN0 )"),
        ("m1", "syl2anc", "n t m0"),
        ("m", "nn0zd", "m1"),
        ("nr", "zred", "n"),
        ("p0", "2rp", ""),
        ("p", "a1i", "p0", f"|- ( {T} -> 2 e. RR+ )"),
        ("a0", "modabs2", "", f"|- ( ( N e. RR /\\ 2 e. RR+ ) -> "
         f"( {NM} mod 2 ) = {NM} )"),
        ("a1", "syl2anc", "nr p a0"),
        ("a", "eqcomd", "a1"),
        ("d0", "moddvds", "", f"|- ( ( 2 e. NN /\\ N e. ZZ /\\ {NM} e. ZZ "
         f") -> ( {NM} = ( {NM} mod 2 ) <-> 2 || {DF} ) )"),
        ("d1", "syl3anc", "t n m d0"),
        ("d", "mpbid", "a d1"),
        ("b", "breq1d", "c2", f"|- ( {T} -> ( C || {DF} <-> 2 || {DF} ) )"),
        ("cd", "mpbird", "d b"),
        ("g0", "chrcong", "c l z", f"|- ( ( R e. Ring /\\ N e. ZZ /\\ "
         f"{NM} e. ZZ ) -> ( C || {DF} <-> ( L ` N ) = ( L ` {NM} ) ) )"),
        ("g", "syl3anc", "r n m g0"),
        ("qed", "mpbid", "cd g"),
    ],
)

T2 = "( R e. Ring /\\ C = 2 )"
TX = f"( {T2} /\\ x e. ZZ )"
PR = "{ .0. , .1. }"
chrtwozrhrn = dict(
    label="chrtwozrhrn", lean="CharTwo.range__intCast", module=C2,
    text="In a ring of characteristic two, the image of the integers is the "
    "set of zero and one.  Compare ~ chrtwozrh01 .",
    hyps=[HC, HL, HZ, HU],
    concl=f"|- ( {T2} -> ran L = {PR} )",
    dvlines=["$d x C $.", "$d x L $.", "$d x R $.", "$d x .0. $.",
             "$d x .1. $."],
    steps=[
        ("r", "simpl", "", f"|- ( {T2} -> R e. Ring )"),
        ("h0", "zrhrhm", "l",
         "|- ( R e. Ring -> L e. ( ZZring RingHom R ) )"),
        ("h", "syl", "r h0"),
        ("zb", "zringbas", ""),
        ("rb", "eqid", "", "|- ( Base ` R ) = ( Base ` R )"),
        ("f0", "rhmf", "zb rb", "|- ( L e. ( ZZring RingHom R ) -> "
         "L : ZZ --> ( Base ` R ) )"),
        ("f1", "syl", "h f0"),
        ("fn0", "ffn", "", "|- ( L : ZZ --> ( Base ` R ) -> L Fn ZZ )"),
        ("fn", "syl", "f1 fn0"),
        ("xr", "simpll", "", f"|- ( {TX} -> R e. Ring )"),
        ("xc", "simplr", "", f"|- ( {TX} -> C = 2 )"),
        ("xx", "simpr", "", f"|- ( {TX} -> x e. ZZ )"),
        ("o0", "chrtwozrh01", "c l z u", "|- ( ( R e. Ring /\\ C = 2 /\\ "
         "x e. ZZ ) -> ( ( L ` x ) = .0. \\/ ( L ` x ) = .1. ) )"),
        ("o", "syl3anc", "xr xc xx o0"),
        ("v", "fvex", "", "|- ( L ` x ) e. _V"),
        ("e", "elpr", "v", f"|- ( ( L ` x ) e. {PR} <-> "
         "( ( L ` x ) = .0. \\/ ( L ` x ) = .1. ) )"),
        ("p", "sylibr", "o e"),
        ("ra", "ralrimiva", "p",
         f"|- ( {T2} -> A. x e. ZZ ( L ` x ) e. {PR} )"),
        ("le0", "fnfvrnss", "", f"|- ( ( L Fn ZZ /\\ A. x e. ZZ ( L ` x ) "
         f"e. {PR} ) -> ran L C_ {PR} )"),
        ("le", "syl2anc", "fn ra le0"),
        ("z0", "0z", ""),
        ("z1", "a1i", "z0", f"|- ( {T2} -> 0 e. ZZ )"),
        ("z2", "fnfvelrn", "", "|- ( ( L Fn ZZ /\\ 0 e. ZZ ) -> "
         "( L ` 0 ) e. ran L )"),
        ("z3", "syl2anc", "fn z1 z2"),
        ("z4", "zrh0", "l z", "|- ( R e. Ring -> ( L ` 0 ) = .0. )"),
        ("z5", "syl", "r z4"),
        ("z", "eqeltrrd", "z5 z3"),
        ("u0", "1z", ""),
        ("u1", "a1i", "u0", f"|- ( {T2} -> 1 e. ZZ )"),
        ("u2", "fnfvelrn", "", "|- ( ( L Fn ZZ /\\ 1 e. ZZ ) -> "
         "( L ` 1 ) e. ran L )"),
        ("u3", "syl2anc", "fn u1 u2"),
        ("u4", "zrh1", "l u", "|- ( R e. Ring -> ( L ` 1 ) = .1. )"),
        ("u5", "syl", "r u4"),
        ("u", "eqeltrrd", "u5 u3"),
        ("ge0", "prssi", "", f"|- ( ( .0. e. ran L /\\ .1. e. ran L ) -> "
         f"{PR} C_ ran L )"),
        ("ge", "syl2anc", "z u ge0"),
        ("qed", "eqssd", "le ge"),
    ],
)

ALL = [chrtwozrhmod, chrtwozrhrn]
