"""Measurable functions composed with the complex exponential, sine and
cosine, from Mathlib.  These need the continuity of exp , sin and cos ,
so they come after ~ coscn ."""
from agent_itg4 import comp, MBFH, MDV

AUTHOR = "opus"
SPEC = "Mathlib.MeasureTheory.Function.SpecialFunctions.Basic"


def mbfg(label, lean, g, name, gf, gcn):
    """Returns the theorem that g composed with a measurable function is
    measurable, from g : CC --> CC (gf) and its continuity (gcn)."""
    return dict(
        label=label, lean=lean, module=SPEC,
        text=f"The {name} of a measurable function is measurable.  "
        "Compare ~ cncombf .",
        hyps=MBFH,
        concl=f"|- ( ph -> ( x e. A |-> ( {g} ` B ) ) e. MblFn )",
        dvlines=MDV,
        steps=comp(g, "ge", "gc", "sb", [
            ("gc0", gcn, ""),
            ("gc", "a1i", "gc0", f"|- ( ph -> {g} e. ( CC -cn-> CC ) )"),
            ("gf0", gf, ""),
            ("gf", "a1i", "gf0", f"|- ( ph -> {g} : CC --> CC )"),
            ("ge", "feqmptd", "gf",
             f"|- ( ph -> {g} = ( y e. CC |-> ( {g} ` y ) ) )"),
            ("sb", "fveq2", "",
             f"|- ( y = B -> ( {g} ` y ) = ( {g} ` B ) )"),
        ]),
    )


mbfexp = mbfg("mbfexp", "Measurable.cexp", "exp", "exponential", "eff",
              "efcn")
mbfsin = mbfg("mbfsin", "Measurable.csin", "sin", "sine", "sinf", "sincn")
mbfcos = mbfg("mbfcos", "Measurable.ccos", "cos", "cosine", "cosf", "coscn")

ALL = [mbfexp, mbfsin, mbfcos]
