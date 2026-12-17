"""Countable sets, fibers (Mathlib.Data.Set.Countable)."""
AUTHOR = "opus"
SC = "Mathlib.Data.Set.Countable"

FIB = "( `' F \" { y } )"
UFIB = f"U_ y e. B {FIB}"
ALLF = f"A. y e. B {FIB} ~<_ _om"
H = f"( F : A --> B /\\ B ~<_ _om /\\ {ALLF} )"
fibctb = dict(
    label="fibctb", lean="Countable.of__preimage__singleton", module=SC,
    text="The domain of a function into a countable set is countable if "
    "the preimage of each point is countable.  Compare ~ cnvimafi .",
    hyps=[],
    concl=f"|- ( {H} -> A ~<_ _om )",
    steps=[
        ("a", "iunid", "", "|- U_ y e. B { y } = B"),
        ("b", "imaeq2i", "a",
         "|- ( `' F \" U_ y e. B { y } ) = ( `' F \" B )"),
        ("c", "imaiun", "",
         f"|- ( `' F \" U_ y e. B {{ y }} ) = {UFIB}"),
        ("d", "eqtr3i", "b c"),
        ("e", "iunctb", "",
         f"|- ( ( B ~<_ _om /\\ {ALLF} ) -> {UFIB} ~<_ _om )"),
        ("f", "eqbrtrid", "d e",
         f"|- ( ( B ~<_ _om /\\ {ALLF} ) -> ( `' F \" B ) ~<_ _om )"),
        ("g", "3adant1", "f",
         f"|- ( {H} -> ( `' F \" B ) ~<_ _om )"),
        ("h", "fimacnv", "", "|- ( F : A --> B -> ( `' F \" B ) = A )"),
        ("i", "3ad2ant1", "h", f"|- ( {H} -> ( `' F \" B ) = A )"),
        ("j", "eqbrtrrd", "i g"),
    ],
    dvlines=["$d y A $.", "$d y B $.", "$d y F $."],
)

ALL = [fibctb]
