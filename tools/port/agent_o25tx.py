"""Product topology (Mathlib ContinuousAt.fst and snd), round 25.

A function into a product topology that is continuous at a point stays
continuous at that point after either projection, next to ~ tx1cn and
~ cnpco ."""
AUTHOR = "opus"
SP = "Mathlib.Topology.Constructions.SumProd"
H = ("( K e. ( TopOn ` X ) /\\ L e. ( TopOn ` Y ) /\\ "
     "F e. ( ( J CnP ( K tX L ) ) ` P ) )")
TX = "( K tX L )"


def proj(label, lean, which, cn, tgt):
    """Continuity at ` P ` of a projection composed with ` F ` ."""
    p = f"( {which} |` ( X X. Y ) )"
    return dict(
        label=label, lean=lean, module=SP, hyps=[],
        text=(
            f"A function into a product topology that is continuous at a "
            f"point stays continuous there after the projection onto the "
            f"{'first' if which == '1st' else 'second'} factor.  Compare "
            f"~ {cn} and ~ cnpco ."
        ),
        concl=f"|- ( {H} -> ( {p} o. F ) e. ( ( J CnP {tgt} ) ` P ) )",
        steps=[
            ("k", "simp1", "", f"|- ( {H} -> K e. ( TopOn ` X ) )"),
            ("l", "simp2", "", f"|- ( {H} -> L e. ( TopOn ` Y ) )"),
            ("f", "simp3", "",
             f"|- ( {H} -> F e. ( ( J CnP {TX} ) ` P ) )"),
            ("c0", cn, "",
             f"|- ( ( K e. ( TopOn ` X ) /\\ L e. ( TopOn ` Y ) ) -> "
             f"{p} e. ( {TX} Cn {tgt} ) )"),
            ("c", "syl2anc", "k l c0"),
            ("j0", "cnptop1", "",
             f"|- ( F e. ( ( J CnP {TX} ) ` P ) -> J e. Top )"),
            ("j", "syl", "f j0"),
            ("jt0", "toptopon2", "",
             "|- ( J e. Top <-> J e. ( TopOn ` U. J ) )"),
            ("jt", "sylib", "j jt0"),
            ("t0", "txtopon", "",
             f"|- ( ( K e. ( TopOn ` X ) /\\ L e. ( TopOn ` Y ) ) -> "
             f"{TX} e. ( TopOn ` ( X X. Y ) ) )"),
            ("t", "syl2anc", "k l t0"),
            ("ff0", "cnpf2", "",
             f"|- ( ( J e. ( TopOn ` U. J ) /\\ "
             f"{TX} e. ( TopOn ` ( X X. Y ) ) /\\ "
             f"F e. ( ( J CnP {TX} ) ` P ) ) -> F : U. J --> ( X X. Y ) )"),
            ("ff", "syl3anc", "jt t f ff0"),
            ("ue0", "eqid", "", "|- U. J = U. J"),
            ("p0", "cnprcl", "ue0",
             f"|- ( F e. ( ( J CnP {TX} ) ` P ) -> P e. U. J )"),
            ("p", "syl", "f p0"),
            ("v", "ffvelcdmd", "ff p"),
            ("u0", "toponuni", "",
             f"|- ( {TX} e. ( TopOn ` ( X X. Y ) ) -> "
             f"( X X. Y ) = U. {TX} )"),
            ("u", "syl", "t u0"),
            ("v2", "eleqtrd", "v u"),
            ("ue", "eqid", "", f"|- U. {TX} = U. {TX}"),
            ("g0", "cncnpi", "ue",
             f"|- ( ( {p} e. ( {TX} Cn {tgt} ) /\\ ( F ` P ) e. U. {TX} ) "
             f"-> {p} e. ( ( {TX} CnP {tgt} ) ` ( F ` P ) ) )"),
            ("g", "syl2anc", "c v2 g0"),
            ("h0", "cnpco", "",
             f"|- ( ( F e. ( ( J CnP {TX} ) ` P ) /\\ "
             f"{p} e. ( ( {TX} CnP {tgt} ) ` ( F ` P ) ) ) -> "
             f"( {p} o. F ) e. ( ( J CnP {tgt} ) ` P ) )"),
            ("qed", "syl2anc", "f g h0"),
        ],
    )


cnp1st = proj("cnp1st", "ContinuousAt.fst", "1st", "tx1cn", "K")
cnp2nd = proj("cnp2nd", "ContinuousAt.snd", "2nd", "tx2cn", "L")

ALL = [cnp1st, cnp2nd]
