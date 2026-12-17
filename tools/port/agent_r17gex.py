"""Groups of prime exponent and elements of order two, from Mathlib's
GroupTheory.Exponent."""
AUTHOR = "opus"
EXP = "Mathlib.GroupTheory.Exponent"
HB = ("b", "|- X = ( Base ` G )")
HE = ("e", "|- E = ( gEx ` G )")
HO = ("o", "|- O = ( od ` G )")
HZ = ("z", "|- .0. = ( 0g ` G )")
HP = ("p", "|- .+ = ( +g ` G )")
HN = ("n", "|- N = ( invg ` G )")
OA = "( O ` A )"
OX = "( O ` x )"


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    return [f"$d {' '.join(bound)} {v} $." for v in names]


C1 = "( G e. Grp /\\ E e. Prime /\\ A e. X )"
gexprmodb = dict(
    label="gexprmodb", lean=None, module=EXP,
    text="In a group whose exponent is a prime, an element has order equal "
    "to the exponent iff it is not the identity.  Common form of "
    "Mathlib's \"orderOf__eq__two__iff\" and the forward direction of "
    "\"Monoid.exponent__eq__prime__iff\".",
    hyps=[HB, HE, HO, HZ],
    concl=f"|- ( {C1} -> ( {OA} = E <-> A =/= .0. ) )",
    steps=[
        ("g", "simp1", "", f"|- ( {C1} -> G e. Grp )"),
        ("ep", "simp2", "", f"|- ( {C1} -> E e. Prime )"),
        ("a", "simp3", "", f"|- ( {C1} -> A e. X )"),
        ("en0", "prmnn", "", "|- ( E e. Prime -> E e. NN )"),
        ("en", "syl", "ep en0"),
        ("dv0", "gexod", "b e o",
         f"|- ( ( G e. Grp /\\ A e. X ) -> {OA} || E )"),
        ("dv", "syl2anc", "g a dv0"),
        ("on0", "gexnnod", "b e o",
         f"|- ( ( G e. Grp /\\ E e. NN /\\ A e. X ) -> {OA} e. NN )"),
        ("on", "syl3anc", "g en a on0"),
        ("dp0", "dvdsprime", "", f"|- ( ( E e. Prime /\\ {OA} e. NN ) -> "
         f"( {OA} || E <-> ( {OA} = E \\/ {OA} = 1 ) ) )"),
        ("dp", "syl2anc", "ep on dp0"),
        ("d", "mpbid", "dv dp"),
        ("d2", "orcomd", "d"),
        ("b1", "ord", "d2"),
        ("e1a", "eleq1", "", "|- ( E = 1 -> ( E e. Prime <-> 1 e. Prime ) )"),
        ("np", "1nprm", ""),
        ("e1b", "mtbiri", "np e1a"),
        ("e1c", "con2i", "e1b"),
        ("ne1", "syl", "ep e1c"),
        ("s1", "eqeq1", "", f"|- ( {OA} = E -> ( {OA} = 1 <-> E = 1 ) )"),
        ("s2", "notbid", "s1"),
        ("s3", "biimprcd", "s2"),
        ("s4", "syl", "ne1 s3"),
        ("bi", "impbid", "s4 b1"),
        ("o10", "odeq1", "o z b",
         f"|- ( ( G e. Grp /\\ A e. X ) -> ( {OA} = 1 <-> A = .0. ) )"),
        ("o1", "syl2anc", "g a o10"),
        ("n1", "notbid", "o1"),
        ("bi2", "bitrd", "bi n1"),
        ("dn", "df-ne", "", "|- ( A =/= .0. <-> -. A = .0. )"),
        ("qed", "bitr4di", "bi2 dn"),
    ],
)

C2 = "( G e. Grp /\\ E = 2 /\\ A e. X )"
gex2od2b = dict(
    label="gex2od2b", lean="orderOf__eq__two__iff", module=EXP,
    text="In a group of exponent two, the elements of order two are "
    "exactly the elements other than the identity.",
    hyps=[HB, HE, HO, HZ],
    concl=f"|- ( {C2} -> ( {OA} = 2 <-> A =/= .0. ) )",
    steps=[
        ("g", "simp1", "", f"|- ( {C2} -> G e. Grp )"),
        ("e2", "simp2", "", f"|- ( {C2} -> E = 2 )"),
        ("a", "simp3", "", f"|- ( {C2} -> A e. X )"),
        ("tp", "2prm", ""),
        ("ep0", "eleq1", "", "|- ( E = 2 -> ( E e. Prime <-> 2 e. Prime ) )"),
        ("ep1", "mpbiri", "tp ep0"),
        ("ep", "syl", "e2 ep1"),
        ("l0", "gexprmodb", "b e o z",
         f"|- ( ( G e. Grp /\\ E e. Prime /\\ A e. X ) -> "
         f"( {OA} = E <-> A =/= .0. ) )"),
        ("l", "syl3anc", "g ep a l0"),
        ("eq", "eqeq2d", "e2", f"|- ( {C2} -> ( {OA} = E <-> {OA} = 2 ) )"),
        ("qed", "bitr3d", "eq l"),
    ],
)

C3 = "( G e. Grp /\\ P e. Prime /\\ 1 < ( # ` X ) )"
R3 = f"A. x e. X ( x =/= .0. -> {OX} = P )"
K3 = f"( ( {C3} /\\ E = P ) /\\ x e. X )"
M3 = f"( {C3} /\\ {R3} )"
N3 = f"( {M3} /\\ y e. X )"
OY = "( O ` y )"
RY = f"A. y e. X ( y =/= .0. -> {OY} = P )"
gexeqprm = dict(
    label="gexeqprm", lean="Monoid.exponent__eq__prime__iff", module=EXP,
    text="A nontrivial group has prime exponent ` P ` iff every element "
    "other than the identity has order ` P ` .",
    hyps=[HB, HE, HO, HZ],
    concl=f"|- ( {C3} -> ( E = P <-> {R3} ) )",
    dvlines=dvs(("x", "y"), ("E", "G", "O", "P", "X", ".0.")),
    steps=[
        ("f1", "simpll1", "", f"|- ( {K3} -> G e. Grp )"),
        ("f2", "simpll2", "", f"|- ( {K3} -> P e. Prime )"),
        ("fe", "simplr", "", f"|- ( {K3} -> E = P )"),
        ("fep0", "eleq1d", "fe",
         f"|- ( {K3} -> ( E e. Prime <-> P e. Prime ) )"),
        ("fep", "mpbird", "f2 fep0"),
        ("fx", "simpr", "", f"|- ( {K3} -> x e. X )"),
        ("fl0", "gexprmodb", "b e o z",
         f"|- ( ( G e. Grp /\\ E e. Prime /\\ x e. X ) -> "
         f"( {OX} = E <-> x =/= .0. ) )"),
        ("fl", "syl3anc", "f1 fep fx fl0"),
        ("fq", "eqeq2d", "fe", f"|- ( {K3} -> ( {OX} = E <-> {OX} = P ) )"),
        ("fb", "bitr3d", "fl fq"),
        ("fi", "biimpd", "fb"),
        ("fr", "ralrimiva", "fi", f"|- ( ( {C3} /\\ E = P ) -> {R3} )"),
        ("fwd", "ex", "fr"),
        ("b1", "simpl1", "", f"|- ( {M3} -> G e. Grp )"),
        ("b2", "simpl2", "", f"|- ( {M3} -> P e. Prime )"),
        ("b3", "simpl3", "", f"|- ( {M3} -> 1 < ( # ` X ) )"),
        ("pz0", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pz", "syl", "b2 pz0"),
        ("h1a", "fveq2", "", f"|- ( y = .0. -> {OY} = ( O ` .0. ) )"),
        ("h1", "breq1d", "h1a", f"|- ( y = .0. -> ( {OY} || P <-> "
         "( O ` .0. ) || P ) )"),
        ("r1", "simpr", "", f"|- ( {M3} -> {R3} )"),
        ("cs1", "neeq1", "", "|- ( x = y -> ( x =/= .0. <-> y =/= .0. ) )"),
        ("cs2", "fveqeq2", "", f"|- ( x = y -> ( {OX} = P <-> {OY} = P ) )"),
        ("cs3", "imbi12d", "cs1 cs2"),
        ("cs", "cbvralvw", "cs3", f"|- ( {R3} <-> {RY} )"),
        ("r1y", "sylib", "r1 cs"),
        ("r2", "r19.21bi", "r1y",
         f"|- ( {N3} -> ( y =/= .0. -> {OY} = P ) )"),
        ("r3", "imp", "r2"),
        ("pzn", "adantr", "pz", f"|- ( {N3} -> P e. ZZ )"),
        ("pzn2", "adantr", "pzn",
         f"|- ( ( {N3} /\\ y =/= .0. ) -> P e. ZZ )"),
        ("pp0", "iddvds", "", "|- ( P e. ZZ -> P || P )"),
        ("pp", "syl", "pzn2 pp0"),
        ("h2", "eqbrtrd", "r3 pp"),
        ("gn", "simpll1", "", f"|- ( {N3} -> G e. Grp )"),
        ("o10", "od1", "o z", "|- ( G e. Grp -> ( O ` .0. ) = 1 )"),
        ("o1", "syl", "gn o10"),
        ("d10", "1dvds", "", "|- ( P e. ZZ -> 1 || P )"),
        ("d1", "syl", "pzn d10"),
        ("h3", "eqbrtrd", "o1 d1"),
        ("h", "pm2.61ne", "h1 h2 h3"),
        ("ha", "ralrimiva", "h", f"|- ( {M3} -> A. y e. X {OY} || P )"),
        ("gd0", "gexdvds2", "b e o", "|- ( ( G e. Grp /\\ P e. ZZ ) -> "
         f"( E || P <-> A. y e. X {OY} || P ) )"),
        ("gd", "syl2anc", "b1 pz gd0"),
        ("ep", "mpbird", "ha gd"),
        ("xv0", "fvexi", "b", "|- X e. _V"),
        ("xv", "a1i", "xv0", f"|- ( {M3} -> X e. _V )"),
        ("zc0", "grpidcl", "b z", "|- ( G e. Grp -> .0. e. X )"),
        ("zc", "syl", "b1 zc0"),
        ("ex0", "hashgt12el2", "", "|- ( ( X e. _V /\\ 1 < ( # ` X ) /\\ "
         ".0. e. X ) -> E. y e. X .0. =/= y )"),
        ("exx", "syl3anc", "xv b3 zc ex0"),
        ("z1", "simpr", "", f"|- ( ( {N3} /\\ .0. =/= y ) -> .0. =/= y )"),
        ("z2", "necomd", "z1"),
        ("r4", "adantr", "r2",
         f"|- ( ( {N3} /\\ .0. =/= y ) -> ( y =/= .0. -> {OY} = P ) )"),
        ("r5", "mpd", "z2 r4"),
        ("xn", "simpr", "", f"|- ( {N3} -> y e. X )"),
        ("go0", "gexod", "b e o",
         f"|- ( ( G e. Grp /\\ y e. X ) -> {OY} || E )"),
        ("go", "syl2anc", "gn xn go0"),
        ("go2", "adantr", "go",
         f"|- ( ( {N3} /\\ .0. =/= y ) -> {OY} || E )"),
        ("pe0", "eqbrtrrd", "r5 go2"),
        ("pe1", "ex", "pe0"),
        ("pe2", "rexlimdva", "pe1",
         f"|- ( {M3} -> ( E. y e. X .0. =/= y -> P || E ) )"),
        ("pe", "mpd", "exx pe2"),
        ("ec0", "gexcl", "b e", "|- ( G e. Grp -> E e. NN0 )"),
        ("ec", "syl", "b1 ec0"),
        ("pn0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "b2 pn0"),
        ("pn2", "nnnn0d", "pn"),
        ("de", "dvdseq", "", "|- ( ( ( E e. NN0 /\\ P e. NN0 ) /\\ "
         "( E || P /\\ P || E ) ) -> E = P )"),
        ("bk0", "syl22anc", "ec pn2 ep pe de"),
        ("bwd", "ex", "bk0"),
        ("qed", "impbid", "fwd bwd"),
    ],
)

C4 = ("( ( G e. Grp /\\ A e. X /\\ B e. X ) /\\ ( ( O ` A ) = 2 /\\ "
      "( O ` B ) = 2 /\\ A =/= B ) )")
S4 = "( A .+ B )"
od2addnel = dict(
    label="od2addnel", lean="mul__notMem__of__orderOf__eq__two", module=EXP,
    text="The sum of two distinct elements of order two differs from both "
    "of them and from the identity.",
    hyps=[HB, HO, HZ, HP, HN],
    concl=f"|- ( {C4} -> -. {S4} e. {{ A , B , .0. }} )",
    steps=[
        ("g", "simpl1", "", f"|- ( {C4} -> G e. Grp )"),
        ("a", "simpl2", "", f"|- ( {C4} -> A e. X )"),
        ("bb", "simpl3", "", f"|- ( {C4} -> B e. X )"),
        ("oa", "simpr1", "", f"|- ( {C4} -> ( O ` A ) = 2 )"),
        ("ob", "simpr2", "", f"|- ( {C4} -> ( O ` B ) = 2 )"),
        ("ne", "simpr3", "", f"|- ( {C4} -> A =/= B )"),
        ("t0", "1ne2", ""),
        ("t1", "necomi", "t0"),
        ("t", "a1i", "t1", f"|- ( {C4} -> 2 =/= 1 )"),
        ("ob1", "eqnetrd", "ob t"),
        ("oq0", "odeq1", "o z b", "|- ( ( G e. Grp /\\ B e. X ) -> "
         "( ( O ` B ) = 1 <-> B = .0. ) )"),
        ("oq", "syl2anc", "g bb oq0"),
        ("oqn", "necon3bid", "oq"),
        ("bz", "mpbid", "ob1 oqn"),
        ("ra0", "grpidrcan", "b p z", "|- ( ( G e. Grp /\\ A e. X /\\ "
         f"B e. X ) -> ( {S4} = A <-> B = .0. ) )"),
        ("ra", "syl3anc", "g a bb ra0"),
        ("ran", "necon3bid", "ra"),
        ("n1a", "mpbird", "bz ran"),
        ("n1", "neneqd", "n1a"),
        ("oa1", "eqnetrd", "oa t"),
        ("pq0", "odeq1", "o z b", "|- ( ( G e. Grp /\\ A e. X ) -> "
         "( ( O ` A ) = 1 <-> A = .0. ) )"),
        ("pq", "syl2anc", "g a pq0"),
        ("pqn", "necon3bid", "pq"),
        ("az", "mpbid", "oa1 pqn"),
        ("rb0", "grpidlcan", "b p z", "|- ( ( G e. Grp /\\ B e. X /\\ "
         f"A e. X ) -> ( {S4} = B <-> A = .0. ) )"),
        ("rb", "syl3anc", "g bb a rb0"),
        ("rbn", "necon3bid", "rb"),
        ("n2a", "mpbird", "az rbn"),
        ("n2", "neneqd", "n2a"),
        ("iv0", "grpinvid1", "b p z n", "|- ( ( G e. Grp /\\ A e. X /\\ "
         f"B e. X ) -> ( ( N ` A ) = B <-> {S4} = .0. ) )"),
        ("iv", "syl3anc", "g a bb iv0"),
        ("ia0", "odeq2inv", "b o n", "|- ( ( G e. Grp /\\ A e. X /\\ "
         "( O ` A ) = 2 ) -> ( N ` A ) = A )"),
        ("ia", "syl3anc", "g a oa ia0"),
        ("ib", "eqeq1d", "ia",
         f"|- ( {C4} -> ( ( N ` A ) = B <-> A = B ) )"),
        ("ic", "bitr3d", "iv ib"),
        ("icn", "necon3bid", "ic"),
        ("n3a", "mpbird", "ne icn"),
        ("n3", "neneqd", "n3a"),
        ("all", "3jca", "n1 n2 n3"),
        ("or", "3ioran", "", f"|- ( -. ( {S4} = A \\/ {S4} = B \\/ "
         f"{S4} = .0. ) <-> ( -. {S4} = A /\\ -. {S4} = B /\\ "
         f"-. {S4} = .0. ) )"),
        ("nor", "sylibr", "all or"),
        ("sv", "ovex", "", f"|- {S4} e. _V"),
        ("el", "eltp", "sv", f"|- ( {S4} e. {{ A , B , .0. }} <-> "
         f"( {S4} = A \\/ {S4} = B \\/ {S4} = .0. ) )"),
        ("qed", "sylnibr", "nor el"),
    ],
)

ALL = [gexprmodb, gex2od2b, gexeqprm, od2addnel]
