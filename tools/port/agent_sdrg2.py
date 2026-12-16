"""Sub-division-ring (subfield) membership facts from Mathlib."""
AUTHOR = "opus"
SDEFS = "Mathlib.Algebra.Field.Subfield.Defs"
SBASIC = "Mathlib.Algebra.Field.Subfield.Basic"
GDEFS = "Mathlib.Algebra.Group.Subgroup.Defs"
SD = "A e. ( SubDRing ` R )"
SR = "A e. ( SubRing ` R )"

SUBRG = ("g", "sdrgsubrg", "", f"|- ( {SD} -> {SR} )")


def lean(name):
    """Writes a Lean name in set.mm comment markup."""
    return name.replace("_", "__")


def thm(label, name, module, text, hyps, concl, steps, dv=None):
    """Packs one theorem."""
    d = dict(
        label=label, lean=lean(name) if name else None, module=module, text=text,
        hyps=hyps, concl=concl, steps=steps,
    )
    if dv:
        d["dvlines"] = dv
    return d


def const(label, name, hyp, sym, ref, what):
    """A sub-division-ring contains a constant of the ring."""
    return thm(
        label, name, SDEFS,
        f"A sub-division-ring contains the {what} of the ring.  Compare "
        f"~ {ref} .",
        [hyp], f"|- ( {SD} -> {sym} e. A )",
        [
            SUBRG,
            ("c", ref, hyp[0], f"|- ( {SR} -> {sym} e. A )"),
            ("qed", "syl", "g c"),
        ],
    )


def unary(label, name, hyp, expr, ref, what):
    """A sub-division-ring is closed under a unary operation."""
    return thm(
        label, name, SDEFS,
        f"A sub-division-ring is closed under {what}.  Compare ~ {ref} .",
        [hyp], f"|- ( ( {SD} /\\ X e. A ) -> {expr} e. A )",
        [
            SUBRG,
            ("c", ref, hyp[0],
             f"|- ( ( {SR} /\\ X e. A ) -> {expr} e. A )"),
            ("qed", "sylan", "g c"),
        ],
    )


def binary(label, name, hyp, mid, expr, ref, what):
    """A sub-division-ring is closed under a binary operation; ` mid ` is
    the middle conjunct of the antecedent."""
    return thm(
        label, name, SDEFS,
        f"A sub-division-ring is closed under {what}.  Compare ~ {ref} .",
        [hyp], f"|- ( ( {SD} /\\ {mid} /\\ X e. A ) -> {expr} e. A )",
        [
            SUBRG,
            ("c", ref, hyp[0],
             f"|- ( ( {SR} /\\ {mid} /\\ X e. A ) -> {expr} e. A )"),
            ("qed", "syl3an1", "g c"),
        ],
    )


def binxy(label, name, hyp, expr, ref, what):
    """A sub-division-ring is closed under a binary ring operation."""
    return thm(
        label, name, SDEFS,
        f"A sub-division-ring is closed under {what}.  Compare ~ {ref} .",
        [hyp], f"|- ( ( {SD} /\\ X e. A /\\ Y e. A ) -> {expr} e. A )",
        [
            SUBRG,
            ("c", ref, hyp[0],
             f"|- ( ( {SR} /\\ X e. A /\\ Y e. A ) -> {expr} e. A )"),
            ("qed", "syl3an1", "g c"),
        ],
    )


sdrg0cl = const("sdrg0cl", "Subfield.zero_mem",
                ("z", "|- .0. = ( 0g ` R )"), ".0.", "subrg0cl", "zero")
sdrg1cl = const("sdrg1cl", "Subfield.one_mem",
                ("a", "|- .1. = ( 1r ` R )"), ".1.", "subrg1cl", "unity")
sdrgacl = binxy("sdrgacl", "Subfield.add_mem",
                ("p", "|- .+ = ( +g ` R )"), "( X .+ Y )", "subrgacl",
                "addition")
sdrgmcl = binxy("sdrgmcl", "Subfield.mul_mem",
                ("t", "|- .x. = ( .r ` R )"), "( X .x. Y )", "subrgmcl",
                "multiplication")
sdrgnegcl = unary("sdrgnegcl", "Subfield.neg_mem",
                  ("i", "|- I = ( invg ` R )"), "( I ` X )", "subrgnegcl",
                  "negation")
sdrgsubcl = binxy("sdrgsubcl", "Subfield.sub_mem",
                  ("m", "|- .- = ( -g ` R )"), "( X .- Y )", "subrgsubcl",
                  "subtraction")
sdrgmulgcl = binary("sdrgmulgcl", "Subfield.zsmul_mem",
                    ("t", "|- .x. = ( .g ` R )"), "N e. ZZ", "( N .x. X )",
                    "subrgmulgcl", "integer multiples")
sdrgexpcl = binary("sdrgexpcl", "Subfield.pow_mem",
                   ("e", "|- .^ = ( .g ` ( mulGrp ` R ) )"), "N e. NN0",
                   "( N .^ X )", "subrgexpcl",
                   "nonnegative integer powers")

UU = "( Unit ` S )"
JJ = "( invr ` S )"
EE = "( /r ` S )"

sdrginv = thm(
    "sdrginv", "Subfield.coe_inv", SDEFS,
    "The inverse of a nonzero element of a sub-division-ring is the same in "
    "the ring and in the sub-division-ring.  Compare ~ subrginv .",
    [
        ("s", "|- S = ( R |`s A )"),
        ("0", "|- .0. = ( 0g ` R )"),
        ("i", "|- I = ( invr ` R )"),
        ("j", "|- J = ( invr ` S )"),
    ],
    f"|- ( ( {SD} /\\ X e. A /\\ X =/= .0. ) -> ( I ` X ) = ( J ` X ) )",
    [
        ("u", "eqid", "", f"|- {UU} = {UU}"),
        ("h1", "sdrgunit", "s 0 u",
         f"|- ( {SD} -> ( X e. {UU} <-> ( X e. A /\\ X =/= .0. ) ) )"),
        ("h2", "biimpar", "h1"),
        ("h3", "3impb", "h2"),
        SUBRG,
        ("h5", "3ad2ant1", "g",
         f"|- ( ( {SD} /\\ X e. A /\\ X =/= .0. ) -> {SR} )"),
        ("h6", "subrginv", "s i u j",
         f"|- ( ( {SR} /\\ X e. {UU} ) -> ( I ` X ) = ( J ` X ) )"),
        ("qed", "syl2anc", "h5 h3 h6"),
    ],
)

sdrgdv = thm(
    "sdrgdv", "Subfield.coe_div", SDEFS,
    "Division by a nonzero element of a sub-division-ring is the same in "
    "the ring and in the sub-division-ring.  Compare ~ subrgdv .",
    [
        ("s", "|- S = ( R |`s A )"),
        ("0", "|- .0. = ( 0g ` R )"),
        ("d", "|- ./ = ( /r ` R )"),
        ("e", "|- E = ( /r ` S )"),
        ("a", f"|- ( ph -> {SD} )"),
        ("x", "|- ( ph -> X e. A )"),
        ("y", "|- ( ph -> Y e. A )"),
        ("y0", "|- ( ph -> Y =/= .0. )"),
    ],
    "|- ( ph -> ( X ./ Y ) = ( X E Y ) )",
    [
        ("u", "eqid", "", f"|- {UU} = {UU}"),
        ("h1", "sdrgunit", "s 0 u",
         f"|- ( {SD} -> ( Y e. {UU} <-> ( Y e. A /\\ Y =/= .0. ) ) )"),
        ("h2", "syl", "a h1"),
        ("h3", "jca", "y y0"),
        ("yu", "mpbird", "h3 h2"),
        SUBRG,
        ("ar", "syl", "a g"),
        ("h6", "subrgdv", "s d u e",
         f"|- ( ( {SR} /\\ X e. A /\\ Y e. {UU} ) -> "
         "( X ./ Y ) = ( X E Y ) )"),
        ("qed", "syl3anc", "ar x yu h6"),
    ],
)


def invcl(n, c, he, hn, e):
    """Proves ` ( c -> ( I ` e ) e. A ) ` as step ` n ` from
    ` ( c -> e e. A ) ` and ` ( c -> e =/= .0. ) ` and the step ` all `."""
    return [
        (n + "f", "fveq2", "", f"|- ( x = {e} -> ( I ` x ) = ( I ` {e} ) )"),
        (n + "g", "eleq1d", n + "f",
         f"|- ( x = {e} -> ( ( I ` x ) e. A <-> ( I ` {e} ) e. A ) )"),
        (n + "d", "eldifsnd", f"{he} {hn}",
         f"|- ( {c} -> {e} e. ( A \\ {{ .0. }} ) )"),
        (n + "a", "adantr", "all",
         f"|- ( {c} -> A. x e. ( A \\ {{ .0. }} ) ( I ` x ) e. A )"),
        (n, "rspcdva", f"{n}g {n}a {n}d"),
    ]


C1 = "( ph /\\ X e. A )"
C2 = "( ph /\\ ( I ` X ) e. A )"

sdrginvb = thm(
    "sdrginvb", "inv_mem_iff", GDEFS,
    "The inverse of a nonzero element of a division ring is in a "
    "sub-division-ring iff the element is.  Mathlib states it for any "
    "subset closed under an involutive inverse.",
    [
        ("b", "|- B = ( Base ` R )"),
        ("0", "|- .0. = ( 0g ` R )"),
        ("i", "|- I = ( invr ` R )"),
        ("a", f"|- ( ph -> {SD} )"),
        ("x", "|- ( ph -> X e. B )"),
        ("x0", "|- ( ph -> X =/= .0. )"),
    ],
    "|- ( ph -> ( ( I ` X ) e. A <-> X e. A ) )",
    [
        ("r0", "sdrgrcl", "", f"|- ( {SD} -> R e. DivRing )"),
        ("r", "syl", "a r0"),
        ("s0", "issdrg2", "i 0",
         f"|- ( {SD} <-> ( R e. DivRing /\\ {SR} /\\ "
         "A. x e. ( A \\ { .0. } ) ( I ` x ) e. A ) )"),
        ("s1", "simp3bi", "s0"),
        ("all", "syl", "a s1"),
        # Forward: from ( I ` X ) e. A get X e. A.
        ("p1", "simpr", "", f"|- ( {C2} -> ( I ` X ) e. A )"),
        ("p20", "drnginvrn0", "b 0 i",
         "|- ( ( R e. DivRing /\\ X e. B /\\ X =/= .0. ) -> "
         "( I ` X ) =/= .0. )"),
        ("p21", "syl3anc", "r x x0 p20"),
        ("p2", "adantr", "p21", f"|- ( {C2} -> ( I ` X ) =/= .0. )"),
    ] + invcl("p3", C2, "p1", "p2", "( I ` X )") + [
        ("p40", "drnginvinv", "b 0 i r x x0"),
        ("p4", "adantr", "p40",
         f"|- ( {C2} -> ( I ` ( I ` X ) ) = X )"),
        ("p5", "eqeltrrd", "p4 p3"),
        ("p", "ex", "p5"),
        # Backward: from X e. A get ( I ` X ) e. A.
        ("q1", "simpr", "", f"|- ( {C1} -> X e. A )"),
        ("q2", "adantr", "x0", f"|- ( {C1} -> X =/= .0. )"),
    ] + invcl("q3", C1, "q1", "q2", "X") + [
        ("q", "ex", "q3"),
        ("qed", "impbid", "p q"),
    ],
    dv=["$d x A $.", "$d x I $.", "$d x R $.", "$d x X $.", "$d x .0. $.",
        "$d x ph $.", "$d x B $."],
)

sdrgin = thm(
    "sdrgin", None, SBASIC,
    "The intersection of two sub-division-rings is a sub-division-ring, "
    "which is the meet of subfields in Lean's Mathlib.  "
    "Compare ~ sdrgint and ~ subrgin .",
    [],
    "|- ( ( A e. ( SubDRing ` R ) /\\ B e. ( SubDRing ` R ) ) -> "
    "( A i^i B ) e. ( SubDRing ` R ) )",
    [
        ("r0", "sdrgrcl", "", f"|- ( {SD} -> R e. DivRing )"),
        ("r", "adantr", "r0",
         f"|- ( ( {SD} /\\ B e. ( SubDRing ` R ) ) -> R e. DivRing )"),
        ("s", "prssi", "",
         f"|- ( ( {SD} /\\ B e. ( SubDRing ` R ) ) -> "
         "{ A , B } C_ ( SubDRing ` R ) )"),
        ("n0", "prnzg", "",
         f"|- ( {SD} -> {{ A , B }} =/= (/) )"),
        ("n", "adantr", "n0",
         f"|- ( ( {SD} /\\ B e. ( SubDRing ` R ) ) -> "
         "{ A , B } =/= (/) )"),
        ("t0", "sdrgint", "",
         "|- ( ( R e. DivRing /\\ { A , B } C_ ( SubDRing ` R ) /\\ "
         "{ A , B } =/= (/) ) -> |^| { A , B } e. ( SubDRing ` R ) )"),
        ("t", "syl3anc", "r s n t0"),
        ("e", "intprg", "",
         f"|- ( ( {SD} /\\ B e. ( SubDRing ` R ) ) -> "
         "|^| { A , B } = ( A i^i B ) )"),
        ("qed", "eqeltrrd", "e t"),
    ],
)

ALL = [
    sdrg0cl, sdrg1cl, sdrgacl, sdrgmcl, sdrgnegcl, sdrgsubcl, sdrgmulgcl,
    sdrgexpcl, sdrginv, sdrgdv, sdrginvb, sdrgin,
]
