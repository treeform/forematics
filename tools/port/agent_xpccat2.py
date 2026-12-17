"""Monomorphisms and epimorphisms in product categories, following
Mathlib."""
from agent_xpccat import BASE, MN, PQ, FG, eqid, objs, homsteps

AUTHOR = "opus"
PB = "Mathlib.CategoryTheory.Products.Basic"

BT, HT, OT = "( Base ` T )", "( Hom ` T )", "( comp ` T )"
HC_, HD_ = "( Hom ` C )", "( Hom ` D )"
OC, OD = "( comp ` C )", "( comp ` D )"
IC, ID = "( Id ` C )", "( Id ` D )"
FU, GV = "F e. ( M U P )", "G e. ( N V Q )"
CA = f"( ph /\\ ( {FU} /\\ {GV} ) )"
CL = f"( ph /\\ {FG} e. ( {MN} I {PQ} ) )"
PH = {"c": "C e. Cat", "d": "D e. Cat", "m": "M e. X", "n": "N e. Y",
      "p": "P e. X", "q": "Q e. Y", "tc": "T e. Cat",
      "mnb": f"{MN} e. {BT}", "pqb": f"{PQ} e. {BT}"}


def cco(mono, f, t, w, s, d, o):
    """Returns the composite of ` f : s --> d ` with a test morphism ` t ` ."""
    if mono:
        return f"( {f} ( <. {w} , {s} >. {o} {d} ) {t} )"
    return f"( {t} ( <. {s} , {d} >. {o} {w} ) {f} )"


def hm(mono, w, s, d, h):
    """Returns the hom-set of the test morphisms."""
    return f"( {w} {h} {s} )" if mono else f"( {d} {h} {w} )"


def lift(pre, ctx, two, names, stmts):
    """Returns steps moving facts into a context by one or two conjuncts."""
    return [(pre + n, "ad2antrr" if two else "adantr", src,
             f"|- ( {ctx} -> {stmts[n]} )") for n, src in names]


def xco(mono, w1, w2, t1, t2, f1="fH", f2="gH"):
    """Returns the hypothesis names for ~ xpcco2 ."""
    if mono:
        return (f"t x y eH eJ {w1} {w2} m n eOC eOD eO p q {t1} {t2} "
                f"{f1} {f2}")
    return f"t x y eH eJ m n p q eOC eOD eO {w1} {w2} {f1} {f2} {t1} {t2}"


def ren(hyps, pre, keep):
    """Prefixes the step names in a hypothesis string, keeping some."""
    return " ".join(h if h in keep else pre + h for h in hyps.split())


KEEP = {"t", "x", "y", "eH", "eJ", "eOC", "eOD", "eO", "eK", "eB", "eIC",
        "eID", "u", "v", "i", "xb"}


def quant(mono, f, s, d, o, b, h):
    """Returns the quantified part of ~ ismon2 or ~ isepi2 ."""
    ho = hm(mono, "z", s, d, h)
    return (f"A. z e. {b} A. g e. {ho} A. h e. {ho} "
            f"( {cco(mono, f, 'g', 'z', s, d, o)} = "
            f"{cco(mono, f, 'h', 'z', s, d, o)} -> g = h )")


def comp(mono, k):
    """Returns steps proving that component ` k ` is a mono or epi."""
    pre = "fF" if k == 0 else "fG"
    fk, s, d = ("F", "M", "P") if k == 0 else ("G", "N", "Q")
    hk, ok, bk = (HC_, OC, "X") if k == 0 else (HD_, OD, "Y")
    rel = "U" if k == 0 else "V"
    ctx = f"( {CL} /\\ ( z e. {bk} /\\ g e. {hm(mono, 'z', s, d, hk)} /\\ " \
        f"h e. {hm(mono, 'z', s, d, hk)} ) )"
    # The other component carries an identity morphism.
    oth = ("N" if mono else "Q") if k == 0 else ("M" if mono else "P")
    io = f"( ( Id ` {'D' if k == 0 else 'C'} ) ` {oth} )"
    w = f"<. z , {oth} >." if k == 0 else f"<. {oth} , z >."
    wn = ("z", oth.lower()) if k == 0 else (oth.lower(), "z")
    tg = f"<. g , {io} >." if k == 0 else f"<. {io} , g >."
    th = f"<. h , {io} >." if k == 0 else f"<. {io} , h >."
    tn = ("g", "i") if k == 0 else ("i", "g")
    tnh = ("h", "i") if k == 0 else ("i", "h")
    st = dict(PH)
    st.update({"I": f"{FG} e. ( {MN} I {PQ} )",
               "fH": f"F e. ( M {HC_} P )", "gH": f"G e. ( N {HD_} Q )"})
    hw = hm(mono, w, MN, PQ, HT)
    w1, w2 = (w.split()[1], w.split()[3])
    hp = (f"( ( {w1} {HC_} M ) X. ( {w2} {HD_} N ) )" if mono else
          f"( ( P {HC_} {w1} ) X. ( Q {HD_} {w2} ) )")
    a_g = cco(mono, FG, tg, w, MN, PQ, OT)
    a_h = cco(mono, FG, th, w, MN, PQ, OT)

    def pcs(t1, t2):
        """Returns the components of the pair computed by ~ xpcco2 ."""
        return (cco(mono, "F", t1, w1, "M", "P", OC),
                cco(mono, "G", t2, w2, "N", "Q", OD))

    pg1, pg2 = pcs(*[("g" if x == "g" else io) for x in tn])
    ph1, ph2 = pcs(*[("h" if x == "h" else io) for x in tnh])
    pg, ph_ = f"<. {pg1} , {pg2} >.", f"<. {ph1} , {ph2} >."
    hyp_w = (f"{pre}{wn[0]} {pre}{wn[1]} {pre}m {pre}n" if mono else
             f"{pre}p {pre}q {pre}{wn[0]} {pre}{wn[1]}")
    eqx = "xpchom2"
    out = [
        (pre + "z", "simpr1", "", f"|- ( {ctx} -> z e. {bk} )"),
        (pre + "g", "simpr2", "",
         f"|- ( {ctx} -> g e. {hm(mono, 'z', s, d, hk)} )"),
        (pre + "h", "simpr3", "",
         f"|- ( {ctx} -> h e. {hm(mono, 'z', s, d, hk)} )"),
    ] + lift(pre, ctx, True, [(n, n) for n in
                              ["c", "d", "m", "n", "p", "q", "tc", "mnb",
                               "pqb"]], st) \
      + lift(pre, ctx, False, [("I", "lI"), ("fH", "lfH"), ("gH", "lgH")],
             st) + [
        (pre + "id", "catidcl",
         f"{'y eJ eID' if k == 0 else 'x eH eIC'} {pre}{'d' if k == 0 else 'c'}"
         f" {pre}{oth.lower()}"),
        (pre + "w0", "opelxpd", f"{pre}{wn[0]} {pre}{wn[1]}"),
        (pre + "w", "eleqtrdi", f"{pre}w0 xb"),
        (pre + "he", eqx, f"t x y eH eJ {hyp_w} eK",
         f"|- ( {ctx} -> {hw} = {hp} )"),
    ]
    for v, nm in (("g", tn), ("h", tnh)):
        tv = tg if v == "g" else th
        parts = [pre + (v if x != "i" else "id") for x in nm]
        out += [
            (pre + "p" + v, "opelxpd", " ".join(parts),
             f"|- ( {ctx} -> {tv} e. {hp} )"),
            (pre + "t" + v, "eleqtrrd", f"{pre}p{v} {pre}he"),
            (pre + "c" + v, "xpcco2",
             ren(xco(mono, wn[0], wn[1], parts[0][len(pre):],
                     parts[1][len(pre):]), pre, KEEP)),
        ]
    oc = "opeq1" if k == 0 else "opeq2"
    a1, b1 = (pg1, ph1) if k == 0 else (pg2, ph2)
    out += [
        (pre + "mT", "moni" if mono else "epii",
         f"eB eK eO i {pre}tc {pre}mnb {pre}pqb {pre}w {pre}I {pre}tg "
         f"{pre}th"),
        (pre + "e", "eqeq12d", f"{pre}cg {pre}ch",
         f"|- ( {ctx} -> ( {a_g} = {a_h} <-> {pg} = {ph_} ) )"),
        (pre + "b", "bitr3d", f"{pre}e {pre}mT"),
        (pre + "b1", "biimpd", pre + "b"),
        (pre + "o", oc, "",
         f"|- ( {a1} = {b1} -> {pg} = {ph_} )"),
        (pre + "o2", "syl5", f"{pre}o {pre}b1"),
        (pre + "v1", "vex" if k == 0 else "fvex", "",
         f"|- {'g' if k == 0 else io} e. _V"),
        (pre + "v2", "fvex" if k == 0 else "vex", "",
         f"|- {io if k == 0 else 'g'} e. _V"),
    ]
    if k == 0:
        out += [(pre + "o3", "opth1", f"{pre}v1 {pre}v2",
                 f"|- ( {tg} = {th} -> g = h )")]
    else:
        out += [
            (pre + "o30", "opth", f"{pre}v1 {pre}v2",
             f"|- ( {tg} = {th} <-> ( {io} = {io} /\\ g = h ) )"),
            (pre + "o3", "simprbi", pre + "o30"),
        ]
    hc = "x eH eOC" if k == 0 else "y eJ eOD"
    out += [
        (pre + "f", "syl6", f"{pre}o2 {pre}o3"),
        (pre + "r", "ralrimivvva", pre + "f"),
        (pre + "is", "ismon2" if mono else "isepi2",
         f"{hc} {'u' if k == 0 else 'v'} l{'c' if k == 0 else 'd'} "
         f"l{s.lower()} l{d.lower()}",
         f"|- ( {CL} -> ( {fk} e. ( {s} {rel} {d} ) <-> ( {fk} e. "
         f"( {s} {hk} {d} ) /\\ {quant(mono, fk, s, d, ok, bk, hk)} ) ) )"),
        (pre + "j", "jca", f"l{'f' if k == 0 else 'g'}H {pre}r"),
        (pre, "mpbird", f"{pre}j {pre}is"),
    ]
    return out


def right(mono):
    """Returns steps proving that componentwise monos or epis give one."""
    ho = hm(mono, "z", MN, PQ, HT)
    ctx = f"( {CA} /\\ ( z e. {BT} /\\ g e. {ho} /\\ h e. {ho} ) )"
    st = dict(PH)
    st.update({"U": FU, "V": GV, "fH": f"F e. ( M {HC_} P )",
               "gH": f"G e. ( N {HD_} Q )"})
    z1, z2 = "( 1st ` z )", "( 2nd ` z )"
    zp = f"<. {z1} , {z2} >."
    g1, g2, h1, h2 = ("( 1st ` g )", "( 2nd ` g )", "( 1st ` h )",
                      "( 2nd ` h )")
    gp, hp_ = f"<. {g1} , {g2} >.", f"<. {h1} , {h2} >."
    hq = (f"( ( {z1} {HC_} M ) X. ( {z2} {HD_} N ) )" if mono else
          f"( ( P {HC_} {z1} ) X. ( Q {HD_} {z2} ) )")
    cg = cco(mono, FG, "g", "z", MN, PQ, OT)
    ch = cco(mono, FG, "h", "z", MN, PQ, OT)
    opz = (f"( <. {zp} , {MN} >. {OT} {PQ} )" if mono else
           f"( <. {MN} , {PQ} >. {OT} {zp} )")
    opo = (f"( <. z , {MN} >. {OT} {PQ} )" if mono else
           f"( <. {MN} , {PQ} >. {OT} z )")

    def pc(a, b):
        """Returns the pair computed by ~ xpcco2 ."""
        return (f"<. {cco(mono, 'F', a, z1, 'M', 'P', OC)} , "
                f"{cco(mono, 'G', b, z2, 'N', 'Q', OD)} >.")

    pg, phh = pc(g1, g2), pc(h1, h2)
    a1, a2 = cco(mono, 'F', g1, z1, 'M', 'P', OC), \
        cco(mono, 'G', g2, z2, 'N', 'Q', OD)
    b1, b2 = cco(mono, 'F', h1, z1, 'M', 'P', OC), \
        cco(mono, 'G', h2, z2, 'N', 'Q', OD)
    hyp_z = "sz1 sz2 sm sn" if mono else "sp sq sz1 sz2"
    out = [
        ("rU", "simprl", "", f"|- ( {CA} -> {FU} )"),
        ("rV", "simprr", "", f"|- ( {CA} -> {GV} )"),
    ] + lift("a", CA, False, [(n, n) for n in
                              ["c", "d", "m", "n", "p", "q", "tc", "mnb",
                               "pqb"]], st) + [
        ("rUh", "monhom" if mono else "epihom", "x eH eOC u ac am ap"),
        ("rfH", "sseldd", "rUh rU"),
        ("rVh", "monhom" if mono else "epihom", "y eJ eOD v ad an aq"),
        ("rgH", "sseldd", "rVh rV"),
        ("rjc", "jca", "rfH rgH"),
        ("rhom", "adantr", "ha",
         f"|- ( {CA} -> ( {FG} e. ( {MN} {HT} {PQ} ) <-> "
         f"( F e. ( M {HC_} P ) /\\ G e. ( N {HD_} Q ) ) ) )"),
        ("rfg", "mpbird", "rjc rhom"),
        ("sz", "simpr1", "", f"|- ( {ctx} -> z e. {BT} )"),
        ("sg", "simpr2", "", f"|- ( {ctx} -> g e. {ho} )"),
        ("sh", "simpr3", "", f"|- ( {ctx} -> h e. {ho} )"),
    ] + lift("s", ctx, True, [(n, n) for n in
                              ["c", "d", "m", "n", "p", "q"]], st) \
      + lift("s", ctx, False, [("U", "rU"), ("V", "rV"), ("fH", "rfH"),
                               ("gH", "rgH")], st) + [
        ("szx", "eleqtrrdi", "sz xb"),
        ("sz10", "xp1st", "", f"|- ( z e. ( X X. Y ) -> {z1} e. X )"),
        ("sz1", "syl", "szx sz10"),
        ("sz20", "xp2nd", "", f"|- ( z e. ( X X. Y ) -> {z2} e. Y )"),
        ("sz2", "syl", "szx sz20"),
        ("sze0", "1st2nd2", "", f"|- ( z e. ( X X. Y ) -> z = {zp} )"),
        ("sze", "syl", "szx sze0"),
        ("shz", "oveq1d" if mono else "oveq2d", "sze",
         f"|- ( {ctx} -> {ho} = {hm(mono, zp, MN, PQ, HT)} )"),
        ("shx", "xpchom2", f"t x y eH eJ {hyp_z} eK",
         f"|- ( {ctx} -> {hm(mono, zp, MN, PQ, HT)} = {hq} )"),
        ("shq", "eqtrd", "shz shx"),
        ("sgx", "eleqtrd", "sg shq"),
        ("shy", "eleqtrd", "sh shq"),
    ]
    a, b = hq[4:-4].split(" ) X. ( ")
    a, b = "( " + a + " )", "( " + b + " )"
    for v, src in (("g", "sgx"), ("h", "shy")):
        out += [
            ("s" + v + "10", "xp1st", "",
             f"|- ( {v} e. {hq} -> ( 1st ` {v} ) e. {a} )"),
            ("s" + v + "1", "syl", f"{src} s{v}10"),
            ("s" + v + "20", "xp2nd", "",
             f"|- ( {v} e. {hq} -> ( 2nd ` {v} ) e. {b} )"),
            ("s" + v + "2", "syl", f"{src} s{v}20"),
            ("s" + v + "e0", "1st2nd2", "",
             f"|- ( {v} e. {hq} -> {v} = <. ( 1st ` {v} ) , "
             f"( 2nd ` {v} ) >. )"),
            ("s" + v + "e", "syl", f"{src} s{v}e0"),
        ]
    if mono:
        out += [
            ("sop0", "opeq1d", "sze",
             f"|- ( {ctx} -> <. z , {MN} >. = <. {zp} , {MN} >. )"),
            ("sop", "oveq1d", "sop0", f"|- ( {ctx} -> {opo} = {opz} )"),
        ]
    else:
        out += [("sop", "oveq2d", "sze", f"|- ( {ctx} -> {opo} = {opz} )")]
    out += [("sfe", "eqidd", "", f"|- ( {ctx} -> {FG} = {FG} )")]
    for v in ("g", "h"):
        vp = gp if v == "g" else hp_
        t1, t2 = f"s{v}1", f"s{v}2"
        out += [
            ("sr" + v, "oveq123d", f"sop sfe s{v}e" if mono else
             f"sop s{v}e sfe",
             f"|- ( {ctx} -> {cg if v == 'g' else ch} = "
             f"{cco(mono, FG, vp, zp, MN, PQ, OT)} )"),
            ("sx" + v, "xpcco2",
             ren(xco(mono, "z1", "z2", v + "1", v + "2"), "s", KEEP)),
            ("sc" + v, "eqtrd", f"sr{v} sx{v}"),
        ]
    out += [
        ("se", "eqeq12d", "scg sch",
         f"|- ( {ctx} -> ( {cg} = {ch} <-> {pg} = {phh} ) )"),
        ("sv1", "ovex", "", f"|- {a1} e. _V"),
        ("sv2", "ovex", "", f"|- {a2} e. _V"),
        ("so", "opth", "sv1 sv2",
         f"|- ( {pg} = {phh} <-> ( {a1} = {b1} /\\ {a2} = {b2} ) )"),
        ("sb1", "bitrdi", "se so"),
        ("smC", "moni" if mono else "epii",
         "x eH eOC u sc sm sp sz1 sU sg1 sh1"),
        ("smD", "moni" if mono else "epii",
         "y eJ eOD v sd sn sq sz2 sV sg2 sh2"),
        ("sab", "anbi12d", "smC smD"),
        ("sxp0", "xpopth", "",
         f"|- ( ( g e. {hq} /\\ h e. {hq} ) -> ( ( {g1} = {h1} /\\ "
         f"{g2} = {h2} ) <-> g = h ) )"),
        ("sxp", "syl2anc", "sgx shy sxp0"),
        ("sb2", "bitrd", "sb1 sab"),
        ("sb3", "bitrd", "sb2 sxp"),
        ("sf", "biimpd", "sb3"),
        ("rall", "ralrimivvva", "sf"),
        ("ris", "ismon2" if mono else "isepi2", "eB eK eO i atc amnb apqb",
         f"|- ( {CA} -> ( {FG} e. ( {MN} I {PQ} ) <-> ( {FG} e. "
         f"( {MN} {HT} {PQ} ) /\\ {quant(mono, FG, MN, PQ, OT, BT, HT)} ) ) )"),
        ("rjc2", "jca", "rfg rall"),
        ("rdir", "mpbird", "rjc2 ris"),
        ("R", "ex", "rdir"),
    ]
    return out


def monoepi(mono):
    """Returns ~ xpcmon or ~ xpcepi ."""
    kind = "Mono" if mono else "Epi"
    word = "a monomorphism" if mono else "an epimorphism"
    plural = "monomorphisms" if mono else "epimorphisms"
    st = dict(PH)
    return dict(
        label="xpcmon" if mono else "xpcepi", lean=None, module=PB,
        text=f"A morphism of a product category is {word} iff both "
        f"components are {plural}.  Mathlib has no lemma for this; it is "
        "the analogue for the product category CategoryTheory.prod of "
        "CategoryTheory.isIso__prod__iff, ported as ~ xpciso .",
        hyps=BASE + [("i", f"|- I = ( {kind} ` T )"),
                     ("u", f"|- U = ( {kind} ` C )"),
                     ("v", f"|- V = ( {kind} ` D )")],
        concl=f"|- ( ph -> ( {FG} e. ( {MN} I {PQ} ) <-> "
        f"( {FU} /\\ {GV} ) ) )",
        dvlines=["$d g h z C $.  $d g h z D $.  $d g h z F $.  "
                 "$d g h z G $.",
                 "$d g h z I $.  $d g h z M $.  $d g h z N $.  "
                 "$d g h z P $.",
                 "$d g h z Q $.  $d g h z T $.  $d g h z U $.  "
                 "$d g h z V $.",
                 "$d g h z X $.  $d g h z Y $.  $d g h z ph $.  "
                 "$d g h z $."],
        steps=objs() + [
            eqid("eH", HC_), eqid("eJ", HD_), eqid("eK", HT),
            eqid("eO", OT), eqid("eOC", OC), eqid("eOD", OD),
            eqid("eIC", IC), eqid("eID", ID),
        ] + homsteps("ha", "F", "G", "M", "N", "P", "Q", "m n p q")
          + right(mono) + [
            ("lI", "simpr", "", f"|- ( {CL} -> {FG} e. ( {MN} I {PQ} ) )"),
        ] + lift("l", CL, False, [(n, n) for n in
                                  ["c", "d", "m", "n", "p", "q", "tc",
                                   "mnb", "pqb"]], st) + [
            ("lIh", "monhom" if mono else "epihom",
             "eB eK eO i ltc lmnb lpqb"),
            ("lfg", "sseldd", "lIh lI"),
            ("lhom", "adantr", "ha",
             f"|- ( {CL} -> ( {FG} e. ( {MN} {HT} {PQ} ) <-> "
             f"( F e. ( M {HC_} P ) /\\ G e. ( N {HD_} Q ) ) ) )"),
            ("lfgc", "mpbid", "lfg lhom"),
            ("lfH", "simpld", "lfgc"),
            ("lgH", "simprd", "lfgc"),
        ] + comp(mono, 0) + comp(mono, 1) + [
            ("lj", "jca", "fF fG"),
            ("L", "ex", "lj"),
            ("qed", "impbid", "L R"),
        ],
    )


xpcmon = monoepi(True)
xpcepi = monoepi(False)

ALL = [xpcmon, xpcepi]
