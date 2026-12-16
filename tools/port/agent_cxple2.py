"""Real powers ` ( A ^c B ) ` compared with 1 for negative exponents, with
the base itself, and with a third real through the logarithm."""
AUTHOR = "opus"
MPOW = "Mathlib.Analysis.SpecialFunctions.Pow.Real"


def thm(label, lean, text, concl, steps):
    """Packs one closed form theorem."""
    return dict(
        label=label, lean=lean, module=MPOW, text=text, hyps=[],
        concl=concl, steps=steps,
    )


BASES = {
    "gt1": ("( A e. RR /\\ 1 < A )", "recnd"),
    "ge1": ("( A e. RR /\\ 1 <_ A )", "recnd"),
    "lt1": ("( A e. RR+ /\\ A < 1 )", "rpcnd"),
}


def cmp(label, lean, text, kind, hyp, ref, lo, hi, concl):
    """Compares ` ( A ^c B ) ` with ` ( A ^c K ) ` through ` ref ` , for
    ` K ` equal to 0 or 1, then rewrites ` ( A ^c K ) ` ."""
    pair, cnd = BASES[kind]
    ctx = f"( {pair} /\\ ( B e. RR /\\ {hyp} ) )"
    k = lo if hi == "B" else hi
    pb = "( A ^c B )"
    pk = f"( A ^c {k} )"
    steps = [
        ("s1", "simpl", "", f"|- ( {ctx} -> {pair} )"),
        ("b", "simprl", "", f"|- ( {ctx} -> B e. RR )"),
        ("h", "simprr", "", f"|- ( {ctx} -> {hyp} )"),
        ("k", "0red" if k == "0" else "1red", "",
         f"|- ( {ctx} -> {k} e. RR )"),
        ("j", "jca", "b k" if lo == "B" else "k b"),
    ]
    pl, ph = f"( A ^c {lo} )", f"( A ^c {hi} )"
    if ref == "cxplea":
        steps += [
            ("s", ref, "", f"|- ( ( {pair} /\\ ( {lo} e. RR /\\ {hi} e. RR ) "
             f"/\\ {lo} <_ {hi} ) -> {pl} <_ {ph} )"),
            ("u", "syl3anc", "s1 j h s"),
        ]
        left = pl
    else:
        if ref == "cxplt":
            rel = f"{pl} < {ph}"
            left = pl
        else:
            rel = f"{ph} < {pl}"
            left = ph
        steps += [
            ("s", ref, "", f"|- ( ( {pair} /\\ ( {lo} e. RR /\\ {hi} e. RR ) "
             f") -> ( {lo} < {hi} <-> {rel} ) )"),
            ("t", "syl2anc", "s1 j s"),
            ("u", "mpbid", "h t"),
        ]
    a = "A e. RR+" if kind == "lt1" else "A e. RR"
    val = "1" if k == "0" else "A"
    steps += [
        ("a", "simpll", "", f"|- ( {ctx} -> {a} )"),
        ("ac", cnd, "a"),
        ("e", "cxp0" if k == "0" else "cxp1", "",
         f"|- ( A e. CC -> {pk} = {val} )"),
        ("ee", "syl", "ac e"),
        ("r", "breqtrd" if left == pb else "eqbrtrrd",
         "u ee" if left == pb else "ee u"),
    ]
    return thm(label, lean, text, f"|- ( {ctx} -> {concl} )", steps)


cxplt1neg = cmp(
    "cxplt1neg", "Real.rpow__lt__one__of__one__lt__of__neg",
    "A real greater than 1 raised to a negative real power is less than 1.  "
    "Compare ~ cxpgt1 .",
    "gt1", "B < 0", "cxplt", "B", "0", "( A ^c B ) < 1",
)

cxple1neg = cmp(
    "cxple1neg", "Real.rpow__le__one__of__one__le__of__nonpos",
    "A real at least 1 raised to a nonpositive real power is at most 1.  "
    "Compare ~ cxpge1 .",
    "ge1", "B <_ 0", "cxplea", "B", "0", "( A ^c B ) <_ 1",
)

cxpgt1neg = cmp(
    "cxpgt1neg", "Real.one__lt__rpow__of__pos__of__lt__one__of__neg",
    "A positive real less than 1 raised to a negative real power is greater "
    "than 1.  Compare ~ cxplt1 .",
    "lt1", "B < 0", "cxplt3", "B", "0", "1 < ( A ^c B )",
)

ltcxpid = cmp(
    "ltcxpid", "Real.self__lt__rpow__of__one__lt",
    "A real greater than 1 is less than its power to an exponent greater "
    "than 1.",
    "gt1", "1 < B", "cxplt", "1", "B", "A < ( A ^c B )",
)

cxpltid = cmp(
    "cxpltid", "Real.rpow__lt__self__of__one__lt",
    "A real greater than 1 is greater than its power to an exponent less "
    "than 1.",
    "gt1", "B < 1", "cxplt", "B", "1", "( A ^c B ) < A",
)

lecxpid = cmp(
    "lecxpid", "Real.self__le__rpow__of__one__le",
    "A real at least 1 is at most its power to an exponent at least 1.",
    "ge1", "1 <_ B", "cxplea", "1", "B", "A <_ ( A ^c B )",
)

cxpleid = cmp(
    "cxpleid", "Real.rpow__le__self__of__one__le",
    "A real at least 1 is at least its power to an exponent at most 1.",
    "ge1", "B <_ 1", "cxplea", "B", "1", "( A ^c B ) <_ A",
)

ltcxpid2 = cmp(
    "ltcxpid2", "Real.self__lt__rpow__of__lt__one",
    "A positive real less than 1 is less than its power to an exponent less "
    "than 1.",
    "lt1", "B < 1", "cxplt3", "B", "1", "A < ( A ^c B )",
)

cxpltid2 = cmp(
    "cxpltid2", "Real.rpow__lt__self__of__lt__one",
    "A positive real less than 1 is greater than its power to an exponent "
    "greater than 1.",
    "lt1", "1 < B", "cxplt3", "1", "B", "( A ^c B ) < A",
)

L = "( A e. RR+ /\\ B e. RR+ /\\ C e. RR )"


def logcmp(label, lean, text, rel, ref, left):
    """Compares a power with a positive real through their logarithms."""
    if left:
        x, y = "( A ^c C )", "B"
        lx, ly = "( C x. ( log ` A ) )", "( log ` B )"
        cx = "( log ` ( A ^c C ) )"
        pw = [("p", "rpcxpcl", "", "|- ( ( A e. RR+ /\\ C e. RR ) -> "
               "( A ^c C ) e. RR+ )"), ("p1", "syl2anc", "a c p"),
              ("g", "logcxp", "", "|- ( ( A e. RR+ /\\ C e. RR ) -> "
               f"{cx} = {lx} )"), ("g1", "syl2anc", "a c g")]
        args = "p1 b"
        rw = ("w", "breq1d", "g1", f"|- ( {L} -> ( {cx} {rel} {ly} <-> "
              f"{lx} {rel} {ly} ) )")
    else:
        x, y = "A", "( B ^c C )"
        lx, ly = "( log ` A )", "( C x. ( log ` B ) )"
        cx = "( log ` ( B ^c C ) )"
        pw = [("p", "rpcxpcl", "", "|- ( ( B e. RR+ /\\ C e. RR ) -> "
               "( B ^c C ) e. RR+ )"), ("p1", "syl2anc", "b c p"),
              ("g", "logcxp", "", "|- ( ( B e. RR+ /\\ C e. RR ) -> "
               f"{cx} = {ly} )"), ("g1", "syl2anc", "b c g")]
        args = "a p1"
        rw = ("w", "breq2d", "g1", f"|- ( {L} -> ( {lx} {rel} {cx} <-> "
              f"{lx} {rel} {ly} ) )")
    lhs = cx if left else lx
    rhs = ly if left else cx
    return thm(
        label, lean, text,
        f"|- ( {L} -> ( {x} {rel} {y} <-> {lx} {rel} {ly} ) )",
        [
            ("a", "simp1", "", f"|- ( {L} -> A e. RR+ )"),
            ("b", "simp2", "", f"|- ( {L} -> B e. RR+ )"),
            ("c", "simp3", "", f"|- ( {L} -> C e. RR )"),
        ] + pw + [
            ("l", ref, "", f"|- ( ( {x} e. RR+ /\\ {y} e. RR+ ) -> "
             f"( {x} {rel} {y} <-> {lhs} {rel} {rhs} ) )"),
            ("l1", "syl2anc", f"{args} l"),
            rw,
            ("r", "bitrd", "l1 w"),
        ],
    )


lecxplog = logcmp(
    "lecxplog", "Real.le__rpow__iff__log__le",
    "A positive real is at most a real power of another iff its logarithm "
    "is at most the exponent times the logarithm of the base.",
    "<_", "logleb", False,
)

ltcxplog = logcmp(
    "ltcxplog", "Real.lt__rpow__iff__log__lt",
    "A positive real is less than a real power of another iff its logarithm "
    "is less than the exponent times the logarithm of the base.",
    "<", "logltb", False,
)

cxplelog = logcmp(
    "cxplelog", "Real.rpow__le__iff__le__log",
    "A real power of a positive real is at most another positive real iff "
    "the exponent times the logarithm of the base is at most the logarithm "
    "of the other.",
    "<_", "logleb", True,
)

cxpltlog = logcmp(
    "cxpltlog", "Real.rpow__lt__iff__lt__log",
    "A real power of a positive real is less than another positive real iff "
    "the exponent times the logarithm of the base is less than the "
    "logarithm of the other.",
    "<", "logltb", True,
)

ALL = [cxplt1neg, cxple1neg, cxpgt1neg, ltcxpid, cxpltid, lecxpid, cxpleid,
       ltcxpid2, cxpltid2, lecxplog, ltcxplog, cxplelog, cxpltlog]
