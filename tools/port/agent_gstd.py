"""The standard model of arithmetic ` ( CCfld |`s NN0 ) ` : its base set,
identities, operations and order, values of numerals in any semiring and in
the standard model, truth of closed atomic formulas between numerals, and
the defining equations of addition and multiplication on numerals."""
AUTHOR = "opus"
INFRA = (
    "This is set.mm infrastructure for the semantics of arithmetic, with no "
    "Lean counterpart."
)

W0 = "( CCfld |`s NN0 )"
NM = "( NN0 ^m NN0 )"
M0 = f"( ( Base ` {W0} ) ^m NN0 )"
MW = "( ( Base ` W ) ^m NN0 )"


def nu(n):
    """Returns the numeral of ` n ` ."""
    return f"( Numn ` {n} )"


def tv(W, t, b="B", f="F"):
    """Returns the value of term code ` t ` in ` W ` ."""
    return f"( {b} ( ( TValn ` {W} ) ` {t} ) {f} )"


class Steps:
    """Collects worksheet steps with fresh names."""

    def __init__(self):
        self.steps = []
        self.n = 0

    def add(self, ref, hyps="", formula=None):
        """Adds a step and returns its name."""
        self.n += 1
        name = f"s{self.n}"
        if formula:
            if not formula.startswith("|- "):
                formula = "|- " + formula
            self.steps.append((name, ref, hyps, formula))
        else:
            self.steps.append((name, ref, hyps))
        return name

    def via(self, syl, hyps, ref, stmt, rhyps=""):
        """Applies ` syl ` to steps ` hyps ` and an instance of ` ref ` ."""
        r = self.add(ref, rhyps, stmt)
        return self.add(syl, f"{hyps} {r}".strip())

    def a1(self, ctx, ref, stmt, rhyps=""):
        """Adds a closed fact ` stmt ` under the context ` ctx ` ."""
        s = self.add(ref, rhyps, stmt)
        return self.add("a1i", s, f"( {ctx} -> {stmt} )")


def thm(label, text, concl, S, hyps=(), dv=None):
    """Packs one theorem with no Lean counterpart."""
    if not concl.startswith("|- "):
        concl = "|- " + concl
    out = dict(label=label, lean=None, text=f"{text}  {INFRA}",
               hyps=list(hyps), concl=concl, steps=S.steps)
    if dv:
        out["dvlines"] = dv
    return out


def eqid(S, x):
    return S.add("eqid", "", f"{x} = {x}")


# Slots of the standard model.

def basthm():
    S = Steps()
    e = eqid(S, W0)
    s = S.add("submbas", e, f"( NN0 e. ( SubMnd ` CCfld ) -> "
              f"NN0 = ( Base ` {W0} ) )")
    S.add("ax-mp", f"{S.add('nn0subm')} {s}")
    return thm("stdnbas", "The base set of the standard model of arithmetic "
               "is the set of nonnegative integers.", f"NN0 = ( Base ` {W0} )",
               S)


def zerothm():
    S = Steps()
    e = eqid(S, W0)
    c = S.add("cnfld0")
    s = S.add("subm0", f"{e} {c}", f"( NN0 e. ( SubMnd ` CCfld ) -> "
              f"0 = ( 0g ` {W0} ) )")
    S.add("ax-mp", f"{S.add('nn0subm')} {s}")
    return thm("stdn0", "The zero of the standard model of arithmetic is "
               "the number zero.", f"0 = ( 0g ` {W0} )", S)


def onethm():
    S = Steps()
    G = "( mulGrp ` CCfld )"
    R = f"( {G} |`s NN0 )"
    eg = eqid(S, G)
    ew = eqid(S, W0)
    er = eqid(S, R)
    b = S.add("mgpbas", f"{eg} {S.add('cnfldbas')}", f"CC = ( Base ` {G} )")
    o = S.add("ringidval", f"{eg} {S.add('cnfld1')}", f"1 = ( 0g ` {G} )")
    m = S.add("ringmgp", eg, f"( CCfld e. Ring -> {G} e. Mnd )")
    m = S.add("ax-mp", f"{S.add('cnring')} {m}")
    r = S.add("ress0g", f"{er} {b} {o}", f"( ( {G} e. Mnd /\\ 1 e. NN0 /\\ "
              f"NN0 C_ CC ) -> 1 = ( 0g ` {R} ) )")
    r = S.add("mp3an", f"{m} {S.add('1nn0')} {S.add('nn0sscn')} {r}")
    g = S.add("mgpress", f"{ew} {eg}", f"( ( CCfld e. _V /\\ NN0 e. _V ) -> "
              f"{R} = ( mulGrp ` {W0} ) )")
    g = S.add("mp2an", f"{S.add('cnfldex')} {S.add('nn0ex')} {g}")
    g = S.add("fveq2i", g, f"( 0g ` {R} ) = ( 0g ` ( mulGrp ` {W0} ) )")
    u = S.add("ringidval", f"{eqid(S, f'( mulGrp ` {W0} )')} "
              f"{eqid(S, f'( 1r ` {W0} )')}",
              f"( 1r ` {W0} ) = ( 0g ` ( mulGrp ` {W0} ) )")
    t = S.add("eqtri", f"{r} {g}")
    S.add("eqtr4i", f"{t} {u}")
    return thm("stdn1", "The unity of the standard model of arithmetic is "
               "the number one.  Its multiplicative monoid is a restriction "
               "of the one of ~ df-cnfld , see ~ mgpress .",
               f"1 = ( 1r ` {W0} )", S)


def opthm(label, ref, cref, tok, slot, text):
    S = Steps()
    e = eqid(S, W0)
    s = S.add(ref, f"{e} {S.add(cref)}",
              f"( NN0 e. _V -> {tok} = ( {slot} ` {W0} ) )")
    S.add("ax-mp", f"{S.add('nn0ex')} {s}")
    return thm(label, text, f"{tok} = ( {slot} ` {W0} )", S)


def ltthm():
    S = Steps()
    C = "( A e. NN0 /\\ B e. NN0 )"
    le = f"( le ` {W0} )"
    lt = f"( lt ` {W0} )"
    w = S.add("ovex", "", f"{W0} e. _V")
    p = S.add("pltval", f"{eqid(S, le)} {eqid(S, lt)}",
              f"( ( {W0} e. _V /\\ A e. NN0 /\\ B e. NN0 ) -> ( A {lt} B "
              f"<-> ( A {le} B /\\ A =/= B ) ) )")
    p = S.add("mp3an1", f"{w} {p}")
    lb = S.add("breqi", S.add("stdnle"), f"( A <_ B <-> A {le} B )")
    ne = S.add("necom", "", "( B =/= A <-> A =/= B )")
    an = S.add("anbi12i", f"{lb} {ne}")
    l = S.add("ltlen", "", "( ( A e. RR /\\ B e. RR ) -> ( A < B <-> "
              "( A <_ B /\\ B =/= A ) ) )")
    r1 = S.add("nn0re", "", "( A e. NN0 -> A e. RR )")
    r2 = S.add("nn0re", "", "( B e. NN0 -> B e. RR )")
    l = S.add("syl2an", f"{r1} {r2} {l}")
    l = S.add("bitrdi", f"{l} {an}")
    S.add("bitr4d", f"{p} {l}")
    return thm("stdnlt", "The strict order of the standard model of "
               "arithmetic is the strict order of the integers, by "
               "~ pltval and ~ stdnle .",
               f"( {C} -> ( A {lt} B <-> A < B ) )", S)


# Numerals in a semiring.

BF = f"( B e. {MW} /\\ F e. {MW} )"
GW = "( .g ` W )"
ONE = "( 1r ` W )"
PW = "( +g ` W )"


def tvw(t):
    return tv("W", t)


def sucthm():
    S = Steps()
    C3 = f"( W e. SRing /\\ {BF} /\\ N e. NN0 )"
    w = S.add("simp1", "", f"( {C3} -> W e. SRing )")
    bf = S.add("simp2", "", f"( {C3} -> {BF} )")
    n = S.add("simp3", "", f"( {C3} -> N e. NN0 )")
    goal = f"{tvw(nu('( N + 1 )'))} = ( {tvw(nu('N'))} {PW} {ONE} )"

    def tvcong(ctx, eq, a, b):
        f = S.add("fveq2d", eq, f"( {ctx} -> ( ( TValn ` W ) ` {a} ) = "
                  f"( ( TValn ` W ) ` {b} ) )")
        return S.add("oveqd", f, f"( {ctx} -> {tvw(a)} = {tvw(b)} )")

    # Case N e. NN.
    CA = f"( {C3} /\\ N e. NN )"
    wa = S.add("adantr", w, f"( {CA} -> W e. SRing )")
    ba = S.add("adantr", bf, f"( {CA} -> {BF} )")
    nn = S.add("simpr", "", f"( {CA} -> N e. NN )")
    p1 = S.via("syl", nn, "numnp1", f"( N e. NN -> ( Numn ` ( N + 1 ) ) = "
               f"( ( Numn ` N ) +n 1n ) )")
    p3 = tvcong(CA, p1, nu("( N + 1 )"), "( ( Numn ` N ) +n 1n )")
    n0 = S.via("syl", nn, "nnnn0", "( N e. NN -> N e. NN0 )")
    nn0 = S.via("syl", n0, "numnnn0", "( N e. NN0 -> ( Numn ` N ) e. NN0 )")
    one = S.a1(CA, "tconenn0", "1n e. NN0")
    j = S.add("jca", f"{nn0} {one}")
    p4 = S.via("syl3anc", f"{wa} {ba} {j}", "tvalnpln",
               f"( ( W e. SRing /\\ {BF} /\\ ( ( Numn ` N ) e. NN0 /\\ "
               f"1n e. NN0 ) ) -> {tvw('( ( Numn ` N ) +n 1n )')} = "
               f"( {tvw(nu('N'))} {PW} {tvw('1n')} ) )")
    p5 = S.via("syl2anc", f"{wa} {ba}", "tvalnone",
               f"( ( W e. SRing /\\ {BF} ) -> {tvw('1n')} = {ONE} )")
    p6 = S.add("oveq2d", p5, f"( {CA} -> ( {tvw(nu('N'))} {PW} "
               f"{tvw('1n')} ) = ( {tvw(nu('N'))} {PW} {ONE} ) )")
    ca = S.add("3eqtrd", f"{p3} {p4} {p6}")
    # Case N = 0.
    CB = f"( {C3} /\\ N = 0 )"
    wb = S.add("adantr", w, f"( {CB} -> W e. SRing )")
    bb = S.add("adantr", bf, f"( {CB} -> {BF} )")
    z = S.add("simpr", "", f"( {CB} -> N = 0 )")
    q1 = S.add("oveq1d", z, f"( {CB} -> ( N + 1 ) = ( 0 + 1 ) )")
    q1 = S.add("eqtrdi", f"{q1} {S.add('0p1e1')}")
    q2 = S.add("fveq2d", q1, f"( {CB} -> ( Numn ` ( N + 1 ) ) = "
               f"( Numn ` 1 ) )")
    q2 = S.add("eqtrdi", f"{q2} {S.add('numn1')}")
    q3 = tvcong(CB, q2, nu("( N + 1 )"), "1n")
    q4 = S.via("syl2anc", f"{wb} {bb}", "tvalnone",
               f"( ( W e. SRing /\\ {BF} ) -> {tvw('1n')} = {ONE} )")
    q = S.add("eqtrd", f"{q3} {q4}")
    r1 = S.add("fveq2d", z, f"( {CB} -> ( Numn ` N ) = ( Numn ` 0 ) )")
    r1 = S.add("eqtrdi", f"{r1} {S.add('numn0')}")
    r1 = tvcong(CB, r1, nu("N"), "0n")
    r2 = S.via("syl2anc", f"{wb} {bb}", "tvalnzero",
               f"( ( W e. SRing /\\ {BF} ) -> {tvw('0n')} = ( 0g ` W ) )")
    r = S.add("eqtrd", f"{r1} {r2}")
    r = S.add("oveq1d", r, f"( {CB} -> ( {tvw(nu('N'))} {PW} {ONE} ) = "
              f"( ( 0g ` W ) {PW} {ONE} ) )")
    mb = S.via("syl", wb, "srgmnd", "( W e. SRing -> W e. Mnd )")
    ob = S.via("syl", wb, "srgidcl", f"( W e. SRing -> {ONE} e. "
               f"( Base ` W ) )", f"{eqid(S, '( Base ` W )')} "
               f"{eqid(S, ONE)}")
    li = S.via("syl2anc", f"{mb} {ob}", "mndlid",
               f"( ( W e. Mnd /\\ {ONE} e. ( Base ` W ) ) -> "
               f"( ( 0g ` W ) {PW} {ONE} ) = {ONE} )",
               f"{eqid(S, '( Base ` W )')} {eqid(S, PW)} "
               f"{eqid(S, '( 0g ` W )')}")
    r = S.add("eqtrd", f"{r} {li}")
    cb = S.add("eqtr4d", f"{q} {r}")
    o = S.via("sylib", n, "elnn0", "( N e. NN0 <-> ( N e. NN \\/ N = 0 ) )")
    S.add("mpjaodan", f"{ca} {cb} {o}")
    return thm("stdnnumsuc", "The value of the numeral of a successor in a "
               "semiring is the value of the numeral plus one.  The two "
               "cases of ~ numnsuc are handled with ~ numnp1 and ~ numn1 .",
               f"( {C3} -> {goal} )", S)


def numthm():
    S = Steps()
    PH = f"( W e. SRing /\\ {BF} )"

    def sub(v):
        i = S.add("id", "", f"( x = {v} -> x = {v} )")
        a = S.add("fveq2d", i, f"( x = {v} -> ( Numn ` x ) = "
                  f"( Numn ` {v} ) )")
        a = S.add("fveq2d", a, f"( x = {v} -> ( ( TValn ` W ) ` "
                  f"( Numn ` x ) ) = ( ( TValn ` W ) ` ( Numn ` {v} ) ) )")
        a = S.add("oveqd", a, f"( x = {v} -> {tvw(nu('x'))} = "
                  f"{tvw(nu(v))} )")
        b = S.add("oveq1d", i, f"( x = {v} -> ( x {GW} {ONE} ) = "
                  f"( {v} {GW} {ONE} ) )")
        return S.add("eqeq12d", f"{a} {b}")

    h0 = sub("0")
    hy = sub("y")
    h1 = sub("( y + 1 )")
    hn = sub("N")
    # Base.
    w = S.add("simpl", "", f"( {PH} -> W e. SRing )")
    bf = S.add("simpr", "", f"( {PH} -> {BF} )")
    b2 = S.add("fveq2i", S.add("numn0"), f"( ( TValn ` W ) ` ( Numn ` 0 ) )"
               f" = ( ( TValn ` W ) ` 0n )")
    b2 = S.add("oveqi", b2, f"{tvw(nu('0'))} = {tvw('0n')}")
    b1 = S.add("tvalnzero", "", f"( {PH} -> {tvw('0n')} = ( 0g ` W ) )")
    b3 = S.add("eqtrid", f"{b2} {b1}")
    EB = eqid(S, "( Base ` W )")
    one = S.via("syl", w, "srgidcl", f"( W e. SRing -> {ONE} e. "
                f"( Base ` W ) )", f"{EB} {eqid(S, ONE)}")
    b5 = S.via("syl", one, "mulg0", f"( {ONE} e. ( Base ` W ) -> "
               f"( 0 {GW} {ONE} ) = ( 0g ` W ) )",
               f"{EB} {eqid(S, '( 0g ` W )')} {eqid(S, GW)}")
    base = S.add("eqtr4d", f"{b3} {b5}")
    # Step.
    TH = f"{tvw(nu('y'))} = ( y {GW} {ONE} )"
    CS = f"( ( {PH} /\\ y e. NN0 ) /\\ {TH} )"
    sw = S.add("simplll", "", f"( {CS} -> W e. SRing )")
    sb = S.add("simpllr", "", f"( {CS} -> {BF} )")
    sy = S.add("simplr", "", f"( {CS} -> y e. NN0 )")
    sh = S.add("simpr", "", f"( {CS} -> {TH} )")
    e1 = S.via("syl3anc", f"{sw} {sb} {sy}", "stdnnumsuc",
               f"( ( W e. SRing /\\ {BF} /\\ y e. NN0 ) -> "
               f"{tvw(nu('( y + 1 )'))} = ( {tvw(nu('y'))} {PW} {ONE} ) )")
    e2 = S.add("oveq1d", sh, f"( {CS} -> ( {tvw(nu('y'))} {PW} {ONE} ) = "
               f"( ( y {GW} {ONE} ) {PW} {ONE} ) )")
    sm = S.via("syl", sw, "srgmnd", "( W e. SRing -> W e. Mnd )")
    so = S.via("syl", sw, "srgidcl", f"( W e. SRing -> {ONE} e. "
               f"( Base ` W ) )", f"{EB} {eqid(S, ONE)}")
    e3 = S.via("syl3anc", f"{sm} {sy} {so}", "mulgnn0p1",
               f"( ( W e. Mnd /\\ y e. NN0 /\\ {ONE} e. ( Base ` W ) ) -> "
               f"( ( y + 1 ) {GW} {ONE} ) = ( ( y {GW} {ONE} ) {PW} "
               f"{ONE} ) )", f"{EB} {eqid(S, GW)} {eqid(S, PW)}")
    e = S.add("eqtrd", f"{e1} {e2}")
    step = S.add("eqtr4d", f"{e} {e3}")
    ind = S.add("nn0indd", f"{h0} {hy} {h1} {hn} {base} {step}")
    S.add("3impa", ind)
    return thm("stdnnum", "The value of the numeral of ` N ` in a semiring "
               "is the ` N ` -th multiple of the unity.  The proof is by "
               "induction with ~ nn0indd and ~ stdnnumsuc .",
               f"( ( W e. SRing /\\ {BF} /\\ N e. NN0 ) -> "
               f"{tvw(nu('N'))} = ( N {GW} {ONE} ) )", S,
               dv=[f"$d x y {v} $." for v in "B F N W".split()])


# Numerals in the standard model.

def mulg1thm2():
    S = Steps()
    G = f"( .g ` {W0} )"
    u = S.add("oveq2i", S.add("stdn1"),
              f"( N {G} 1 ) = ( N {G} ( 1r ` {W0} ) )")
    sm = S.add("submmulg", f"{eqid(S, '( .g ` CCfld )')} {eqid(S, W0)} "
               f"{eqid(S, G)}", f"( ( NN0 e. ( SubMnd ` CCfld ) /\\ "
               f"N e. NN0 /\\ 1 e. NN0 ) -> ( N ( .g ` CCfld ) 1 ) = "
               f"( N {G} 1 ) )")
    sm = S.add("mp3an13", f"{S.add('nn0subm')} {S.add('1nn0')} {sm}")
    cm = S.add("cnfldmulg", "", "( ( N e. ZZ /\\ 1 e. CC ) -> "
               "( N ( .g ` CCfld ) 1 ) = ( N x. 1 ) )")
    cm = S.add("mpan2", f"{S.add('ax-1cn')} {cm}")
    z = S.add("nn0z", "", "( N e. NN0 -> N e. ZZ )")
    cm = S.add("syl", f"{z} {cm}")
    mr = S.add("mulrid", "", "( N e. CC -> ( N x. 1 ) = N )")
    c = S.add("nn0cn", "", "( N e. NN0 -> N e. CC )")
    mr = S.add("syl", f"{c} {mr}")
    e1 = S.add("eqtrd", f"{cm} {mr}")
    e2 = S.add("eqtr3d", f"{sm} {e1}")
    S.add("eqtr3id", f"{u} {e2}")
    return thm("stdnmulg1", "In the standard model of arithmetic the ` N ` "
               "-th multiple of the unity is ` N ` .",
               f"( N e. NN0 -> ( N {G} ( 1r ` {W0} ) ) = N )", S)


def mapthm():
    S = Steps()
    S.add("oveq1i", S.add("stdnbas"), f"{NM} = {M0}")
    return thm("stdnmap", "The assignments of the standard model of "
               "arithmetic are the sequences of nonnegative integers.",
               f"{NM} = {M0}", S)


def bfconv(S, b="B", f="F"):
    """Proves ` ( ( b e. NM /\\ f e. NM ) <-> ( b e. M0 /\\ f e. M0 ) ) ` ."""
    m = S.add("stdnmap")
    x = S.add("eleq2i", m, f"( {b} e. {NM} <-> {b} e. {M0} )")
    y = S.add("eleq2i", m, f"( {f} e. {NM} <-> {f} e. {M0} )")
    return S.add("anbi12i", f"{x} {y}")


def tv0(t, b="B", f="F"):
    return tv(W0, t, b, f)


def numstdthm():
    S = Steps()
    BN = f"( B e. {NM} /\\ F e. {NM} )"
    BM = f"( B e. {M0} /\\ F e. {M0} )"
    C = f"( {BN} /\\ N e. NN0 )"
    bn = S.add("simpl", "", f"( {C} -> {BN} )")
    bm = S.add("sylib", f"{bn} {bfconv(S)}")
    n = S.add("simpr", "", f"( {C} -> N e. NN0 )")
    s = S.a1(C, "nn0srg", f"{W0} e. SRing")
    t = S.via("syl3anc", f"{s} {bm} {n}", "stdnnum",
              f"( ( {W0} e. SRing /\\ {BM} /\\ N e. NN0 ) -> "
              f"{tv0(nu('N'))} = ( N ( .g ` {W0} ) ( 1r ` {W0} ) ) )")
    g = S.via("syl", n, "stdnmulg1", f"( N e. NN0 -> ( N ( .g ` {W0} ) "
              f"( 1r ` {W0} ) ) = N )")
    S.add("eqtrd", f"{t} {g}")
    return thm("stdnnumstd", "In the standard model of arithmetic the value "
               "of the numeral of ` N ` is ` N ` , under any assignments.",
               f"( {C} -> {tv0(nu('N'))} = N )", S)


# Truth of closed atomic formulas.

SATB = f"b ( ( Satn ` {W0} ) ` A ) f"


def modthm():
    S = Steps()
    h1 = "|- ( ph -> A e. ( SForm ` K ) )"
    h2 = (f"|- ( ( ph /\\ ( b e. {NM} /\\ f e. {NM} ) ) -> ( {SATB} <-> "
          "ps ) )")
    w = S.a1("ph", "ovex", f"{W0} e. _V")
    m = S.via("syl2anc", f"{w} h1", "modnsform",
              f"( ( {W0} e. _V /\\ A e. ( SForm ` K ) ) -> ( {W0} |=n A <-> "
              f"A. b e. {M0} A. f e. {M0} {SATB} ) )")
    mp = S.add("stdnmap")
    i = S.add("raleqi", mp, f"( A. f e. {NM} {SATB} <-> A. f e. {M0} "
              f"{SATB} )")
    o = S.add("raleqbii", f"{mp} {i}", f"( A. b e. {NM} A. f e. {NM} "
              f"{SATB} <-> A. b e. {M0} A. f e. {M0} {SATB} )")
    m = S.add("bitr4di", f"{m} {o}")
    r = S.add("2ralbidva", "h2", f"( ph -> ( A. b e. {NM} A. f e. {NM} "
              f"{SATB} <-> A. b e. {NM} A. f e. {NM} ps ) )")
    m = S.add("bitrd", f"{m} {r}")
    n0 = S.add("ne0i", "", "( 0 e. NN0 -> NN0 =/= (/) )")
    n0 = S.add("ax-mp", f"{S.add('0nn0')} {n0}")
    mg = S.add("map0g", "", f"( ( NN0 e. _V /\\ NN0 e. _V ) -> ( {NM} = (/) "
               f"<-> ( NN0 = (/) /\\ NN0 =/= (/) ) ) )")
    ex = S.add("nn0ex")
    mg = S.add("mp2an", f"{ex} {ex} {mg}")
    mg = S.add("simplbi", mg)
    mg = S.add("necon3i", mg)
    ne = S.add("ax-mp", f"{n0} {mg}")
    r1 = S.add("r19.3rzv", "", f"( {NM} =/= (/) -> ( ps <-> A. f e. {NM} "
               "ps ) )")
    r1 = S.add("ax-mp", f"{ne} {r1}")
    r2 = S.add("r19.3rzv", "", f"( {NM} =/= (/) -> ( A. f e. {NM} ps <-> "
               f"A. b e. {NM} A. f e. {NM} ps ) )")
    r2 = S.add("ax-mp", f"{ne} {r2}")
    rr = S.add("bitri", f"{r1} {r2}")
    S.add("bitr4di", f"{m} {rr}")
    return thm("stdnmodn", "A semiformula is true in the standard model of "
               "arithmetic if its satisfaction under any pair of assignments "
               "is equivalent to a statement independent of the "
               "assignments.  Used for closed atomic formulas, see "
               "~ stdnmeq .", f"( ph -> ( {W0} |=n A <-> ps ) )", S,
               hyps=[("h1", h1), ("h2", h2)],
               dv=[f"$d b f {v} $." for v in "A K ph ps".split()])


PH = "( M e. NN0 /\\ N e. NN0 )"
CTX = f"( {PH} /\\ ( b e. {NM} /\\ f e. {NM} ) )"
BFM = f"( b e. {M0} /\\ f e. {M0} )"


def code(t):
    if t[0] == "num":
        return nu(t[1])
    op = {"pln": "+n", "mun": ".n"}[t[0]]
    return f"( {code(t[1])} {op} {code(t[2])} )"


def val(t):
    if t[0] == "num":
        return t[1]
    op = {"pln": "+", "mun": "x."}[t[0]]
    return f"( {val(t[1])} {op} {val(t[2])} )"


class Ctx:
    """Facts under a context, made once."""

    def __init__(self, S, ctx, m, n):
        self.S, self.ctx = S, ctx
        self.memo = {"M": m, "N": n}

    def vnn(self, v):
        """Proves ` ( ctx -> v e. NN0 ) ` for a value expression."""
        if v in self.memo:
            return self.memo[v]
        S = self.S
        a, op, b = v[2:-2].split(" ")
        ref = {"+": "nn0addcl", "x.": "nn0mulcl"}[op]
        s = S.via("syl2anc", f"{self.vnn(a)} {self.vnn(b)}", ref,
                  f"( ( {a} e. NN0 /\\ {b} e. NN0 ) -> {v} e. NN0 )")
        self.memo[v] = s
        return s

    def cnn(self, t):
        """Proves ` ( ctx -> code(t) e. NN0 ) ` ."""
        key = ("cnn", code(t))
        if key in self.memo:
            return self.memo[key]
        S = self.S
        if t[0] == "num":
            s = S.via("syl", self.vnn(t[1]), "numnnn0",
                      f"( {t[1]} e. NN0 -> {code(t)} e. NN0 )")
        else:
            ref = {"pln": "tcplnnn", "mun": "tcmunnn"}[t[0]]
            a, b = code(t[1]), code(t[2])
            s = S.via("syl2anc", f"{self.cnn(t[1])} {self.cnn(t[2])}", ref,
                      f"( ( {a} e. NN0 /\\ {b} e. NN0 ) -> {code(t)} e. NN )")
            s = S.add("nnnn0d", s)
        self.memo[key] = s
        return s

    def cst(self, t, z):
        """Proves ` ( ctx -> code(t) e. ( STerm ` 0 ) ) ` ."""
        S = self.S
        if t[0] == "num":
            return S.via("syl2anc", f"{self.vnn(t[1])} {z}", "numnsterm",
                         f"( ( {t[1]} e. NN0 /\\ 0 e. NN0 ) -> {code(t)} e. "
                         "( STerm ` 0 ) )")
        ref = {"pln": "stermplncl", "mun": "stermmuncl"}[t[0]]
        a, b = code(t[1]), code(t[2])
        return S.via("syl2anc", f"{self.cst(t[1], z)} {self.cst(t[2], z)}",
                     ref, f"( ( {a} e. ( STerm ` 0 ) /\\ {b} e. ( STerm ` 0 )"
                     f" ) -> {code(t)} e. ( STerm ` 0 ) )")

    def tvs(self, t, bn, bm, w):
        """Proves ` ( ctx -> TV(code(t)) = val(t) ) ` under ` CTX ` ."""
        S = self.S
        if t[0] == "num":
            v = t[1]
            return S.via("syl2anc", f"{bn} {self.vnn(v)}", "stdnnumstd",
                         f"( ( ( b e. {NM} /\\ f e. {NM} ) /\\ {v} e. NN0 ) "
                         f"-> {tv0(code(t), 'b', 'f')} = {v} )")
        ref, slot, tok, sref = {
            "pln": ("tvalnpln", "+g", "+", "stdnadd"),
            "mun": ("tvalnmun", ".r", "x.", "stdnmul")}[t[0]]
        a, b = code(t[1]), code(t[2])
        j = S.add("jca", f"{self.cnn(t[1])} {self.cnn(t[2])}")
        ta, tb = tv0(a, "b", "f"), tv0(b, "b", "f")
        e = S.via("syl3anc", f"{w} {bm} {j}", ref,
                  f"( ( {W0} e. _V /\\ {BFM} /\\ ( {a} e. NN0 /\\ {b} e. NN0 )"
                  f" ) -> {tv0(code(t), 'b', 'f')} = ( {ta} ( {slot} ` {W0} )"
                  f" {tb} ) )")
        o = S.add("eqcomi", S.add(sref), f"( {slot} ` {W0} ) = {tok}")
        o = S.add("a1i", o, f"( {self.ctx} -> ( {slot} ` {W0} ) = {tok} )")
        c = S.add("oveq123d", f"{o} {self.tvs(t[1], bn, bm, w)} "
                  f"{self.tvs(t[2], bn, bm, w)}")
        return S.add("eqtrd", f"{e} {c}")


ATOM = {
    "eq": ("=n", "sformeq", "satneqb"),
    "ne": ("=/=n", "sformne", "satnneb"),
    "lt": ("<n", "sformlt", "satnltb"),
    "nlt": ("-.<n", "sformnlt", "satnnltb"),
}


def atomthm(label, kind, L, R, text, holds=False):
    S = Steps()
    op, sref, satref = ATOM[kind]
    A = f"( {code(L)} {op} {code(R)} )"
    vl, vr = val(L), val(R)
    # The formula is a closed semiformula.
    P = Ctx(S, PH, S.add("simpl", "", f"( {PH} -> M e. NN0 )"),
            S.add("simpr", "", f"( {PH} -> N e. NN0 )"))
    z = S.a1(PH, "0nn0", "0 e. NN0")
    sf = S.via("syl3anc", f"{z} {P.cnn(L)} {P.cnn(R)}", sref,
               f"( ( 0 e. NN0 /\\ {code(L)} e. NN0 /\\ {code(R)} e. NN0 ) -> "
               f"( {A} e. ( SForm ` 0 ) <-> ( {code(L)} e. ( STerm ` 0 ) /\\ "
               f"{code(R)} e. ( STerm ` 0 ) ) ) )")
    j = S.add("jca", f"{P.cst(L, z)} {P.cst(R, z)}")
    h1 = S.add("mpbird", f"{j} {sf}")
    # Satisfaction under any assignments.
    C = Ctx(S, CTX, S.add("simpll", "", f"( {CTX} -> M e. NN0 )"),
            S.add("simplr", "", f"( {CTX} -> N e. NN0 )"))
    bn = S.add("simpr", "", f"( {CTX} -> ( b e. {NM} /\\ f e. {NM} ) )")
    bm = S.add("sylib", f"{bn} {bfconv(S, 'b', 'f')}")
    w = S.a1(CTX, "ovex", f"{W0} e. _V")
    tl, tr = tv0(code(L), "b", "f"), tv0(code(R), "b", "f")
    rel = {"eq": f"{tl} = {tr}", "ne": f"{tl} =/= {tr}",
           "lt": f"{tl} ( lt ` {W0} ) {tr}",
           "nlt": f"-. {tl} ( lt ` {W0} ) {tr}"}[kind]
    sat = S.via("syl3anc", f"{w} {C.cnn(L)} {C.cnn(R)}", satref,
                f"( ( {W0} e. _V /\\ {code(L)} e. NN0 /\\ {code(R)} e. NN0 ) "
                f"-> ( b ( ( Satn ` {W0} ) ` {A} ) f <-> ( {BFM} /\\ {rel} ) "
                f") )")
    el = C.tvs(L, bn, bm, w)
    er = C.tvs(R, bn, bm, w)
    if kind == "eq":
        fin = f"{vl} = {vr}"
        rs = S.add("eqeq12d", f"{el} {er}", f"( {CTX} -> ( {rel} <-> {fin} "
                   ") )")
    elif kind == "ne":
        fin = f"{vl} =/= {vr}"
        rs = S.add("neeq12d", f"{el} {er}", f"( {CTX} -> ( {rel} <-> {fin} "
                   ") )")
    else:
        lt = f"{tl} ( lt ` {W0} ) {tr}"
        b1 = S.add("breq12d", f"{el} {er}", f"( {CTX} -> ( {lt} <-> "
                   f"{vl} ( lt ` {W0} ) {vr} ) )")
        b2 = S.via("syl2anc", f"{C.vnn(vl)} {C.vnn(vr)}", "stdnlt",
                   f"( ( {vl} e. NN0 /\\ {vr} e. NN0 ) -> ( {vl} ( lt ` {W0} )"
                   f" {vr} <-> {vl} < {vr} ) )")
        rs = S.add("bitrd", f"{b1} {b2}")
        fin = f"{vl} < {vr}"
        if kind == "nlt":
            rs = S.add("notbid", rs)
            fin = f"-. {fin}"
    bia = S.add("biantrurd", bm, f"( {CTX} -> ( {rel} <-> ( {BFM} /\\ "
                f"{rel} ) ) )")
    c = S.add("bitr4d", f"{sat} {bia}")
    c = S.add("bitrd", f"{c} {rs}")
    m = S.add("stdnmodn", f"{h1} {c}", f"( {PH} -> ( {W0} |=n {A} <-> {fin} "
              ") )")
    concl = f"( {PH} -> ( {W0} |=n {A} <-> {fin} ) )"
    if holds:
        e = S.add("eqidd", "", f"( {PH} -> {vl} = {vl} )")
        S.add("mpbird", f"{e} {m}")
        concl = f"( {PH} -> {W0} |=n {A} )"
    return thm(label, text, concl, S,
               dv=[f"$d b f {v} $." for v in "M N".split()])


NUMM, NUMN = ("num", "M"), ("num", "N")

ALL = [
    basthm(),
    zerothm(),
    onethm(),
    opthm("stdnadd", "ressplusg", "cnfldadd", "+", "+g",
          "The addition of the standard model of arithmetic is the addition "
          "of complex numbers."),
    opthm("stdnmul", "ressmulr", "cnfldmul", "x.", ".r",
          "The multiplication of the standard model of arithmetic is the "
          "multiplication of complex numbers."),
    opthm("stdnle", "ressle", "cnfldle", "<_", "le",
          "The order of the standard model of arithmetic is the order of "
          "the real numbers."),
    ltthm(),
    sucthm(),
    numthm(),
    mulg1thm2(),
    mapthm(),
    numstdthm(),
    modthm(),
    atomthm("stdnmeq", "eq", NUMM, NUMN,
            "An equation between numerals is true in the standard model of "
            "arithmetic exactly when the numbers are equal."),
    atomthm("stdnmne", "ne", NUMM, NUMN,
            "An inequation between numerals is true in the standard model "
            "of arithmetic exactly when the numbers differ."),
    atomthm("stdnmlt", "lt", NUMM, NUMN,
            "A strict inequality between numerals is true in the standard "
            "model of arithmetic exactly when it holds between the "
            "numbers."),
    atomthm("stdnmnlt", "nlt", NUMM, NUMN,
            "A negated strict inequality between numerals is true in the "
            "standard model of arithmetic exactly when the numbers are not "
            "in strict order."),
    atomthm("stdnmpln", "eq", ("pln", NUMM, NUMN), ("num", "( M + N )"),
            "The sum of two numerals equals the numeral of the sum, in the "
            "standard model of arithmetic.", holds=True),
    atomthm("stdnmmun", "eq", ("mun", NUMM, NUMN), ("num", "( M x. N )"),
            "The product of two numerals equals the numeral of the product, "
            "in the standard model of arithmetic.", holds=True),
]
