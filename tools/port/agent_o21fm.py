"""Image filters of principal filters and of point filters.  Mathlib's
principal filter of a set is ` ( Y filGen { A } ) ` and ` pure a ` is
` ( Y filGen { { A } } ) ` ; set.mm filters are proper, so the generating
set must be nonempty."""
AUTHOR = "opus"
MAP = "Mathlib.Order.Filter.Map"

CF = "( X e. V /\\ Y e. W /\\ F : Y --> X )"
C = f"( {CF} /\\ ( A C_ Y /\\ A =/= (/) ) )"
FM = "( X FilMap F )"
MPT = "( y e. { A } |-> ( F \" y ) )"
FA = "( F \" A )"

fmfgsn = dict(
    label="fmfgsn", lean="Filter.map__principal", module=MAP,
    text="The image filter of the principal filter of a nonempty set is the "
    "principal filter of its image.  Compare ~ fmval and ~ fmfg .",
    hyps=[],
    concl=f"|- ( {C} -> ( {FM} ` ( Y filGen {{ A }} ) ) = "
    f"( X filGen {{ {FA} }} ) )",
    dvlines=["$d y A $.", "$d y F $.", "$d y V $.", "$d y W $.",
              "$d y X $.", "$d y Y $."],
    steps=[
        ("x", "simpl1", "", f"|- ( {C} -> X e. V )"),
        ("yw", "simpl2", "", f"|- ( {C} -> Y e. W )"),
        ("f", "simpl3", "", f"|- ( {C} -> F : Y --> X )"),
        ("as", "simprl", "", f"|- ( {C} -> A C_ Y )"),
        ("an", "simprr", "", f"|- ( {C} -> A =/= (/) )"),
        ("sb0", "snfbas", "", "|- ( ( A C_ Y /\\ A =/= (/) /\\ Y e. W ) "
         "-> { A } e. ( fBas ` Y ) )"),
        ("sb", "syl3anc", "as an yw sb0"),
        ("lg", "eqid", "",
         "|- ( Y filGen { A } ) = ( Y filGen { A } )"),
        ("fm0", "fmfg", "lg",
         f"|- ( ( X e. V /\\ {{ A }} e. ( fBas ` Y ) /\\ F : Y --> X ) -> "
         f"( {FM} ` {{ A }} ) = ( {FM} ` ( Y filGen {{ A }} ) ) )"),
        ("fm", "syl3anc", "x sb f fm0"),
        ("fv0", "fmval", "",
         f"|- ( ( X e. V /\\ {{ A }} e. ( fBas ` Y ) /\\ F : Y --> X ) -> "
         f"( {FM} ` {{ A }} ) = ( X filGen ran {MPT} ) )"),
        ("fv", "syl3anc", "x sb f fv0"),
        ("ae", "ssexd", "yw as"),
        ("fe0", "fex", "", "|- ( ( F : Y --> X /\\ Y e. W ) -> F e. _V )"),
        ("fe", "syl2anc", "f yw fe0"),
        ("ie0", "imaexg", "", f"|- ( F e. _V -> {FA} e. _V )"),
        ("ie", "syl", "fe ie0"),
        ("ya", "simpr", "", f"|- ( ( {C} /\\ y = A ) -> y = A )"),
        ("yi", "imaeq2d", "ya",
         f"|- ( ( {C} /\\ y = A ) -> ( F \" y ) = {FA} )"),
        ("ms", "fmptsnd", "yi ae ie",
         f"|- ( {C} -> {{ <. A , {FA} >. }} = {MPT} )"),
        ("rn", "rneqd", "ms"),
        ("rs0", "rnsnopg", "",
         f"|- ( A e. _V -> ran {{ <. A , {FA} >. }} = {{ {FA} }} )"),
        ("rs", "syl", "ae rs0"),
        ("r", "eqtr3d", "rn rs"),
        ("g", "oveq2d", "r",
         f"|- ( {C} -> ( X filGen ran {MPT} ) = ( X filGen {{ {FA} }} ) )"),
        ("e1", "eqtrd", "fv g"),
        ("qed", "eqtr3d", "fm e1"),
    ],
)

D = f"( {CF} /\\ A e. Y )"
fmfgsnsn = dict(
    label="fmfgsnsn", lean="Filter.map__pure", module=MAP,
    text="The image filter of the filter of supersets of a point is the "
    "filter of supersets of the image of the point.  Compare ~ fmfgsn .",
    hyps=[],
    concl=f"|- ( {D} -> ( {FM} ` ( Y filGen {{ {{ A }} }} ) ) = "
    "( X filGen { { ( F ` A ) } } ) )",
    steps=[
        ("cf", "simpl", "", f"|- ( {D} -> {CF} )"),
        ("a", "simpr", "", f"|- ( {D} -> A e. Y )"),
        ("ss", "snssd", "a", f"|- ( {D} -> {{ A }} C_ Y )"),
        ("nz0", "snnzg", "", "|- ( A e. Y -> { A } =/= (/) )"),
        ("nz", "syl", "a nz0"),
        ("j", "jca", "ss nz",
         f"|- ( {D} -> ( {{ A }} C_ Y /\\ {{ A }} =/= (/) ) )"),
        ("m0", "fmfgsn", "",
         f"|- ( ( {CF} /\\ ( {{ A }} C_ Y /\\ {{ A }} =/= (/) ) ) -> "
         f"( {FM} ` ( Y filGen {{ {{ A }} }} ) ) = "
         "( X filGen { ( F \" { A } ) } ) )"),
        ("m", "syl2anc", "cf j m0"),
        ("f", "simpl3", "", f"|- ( {D} -> F : Y --> X )"),
        ("fn", "ffnd", "f"),
        ("s0", "fnsnfv", "",
         "|- ( ( F Fn Y /\\ A e. Y ) -> { ( F ` A ) } = ( F \" { A } ) )"),
        ("s", "syl2anc", "fn a s0"),
        ("s2", "sneqd", "s",
         f"|- ( {D} -> {{ {{ ( F ` A ) }} }} = {{ ( F \" {{ A }} ) }} )"),
        ("g", "oveq2d", "s2",
         f"|- ( {D} -> ( X filGen {{ {{ ( F ` A ) }} }} ) = "
         "( X filGen { ( F \" { A } ) } ) )"),
        ("qed", "eqtr4d", "m g"),
    ],
)

ALL = [fmfgsn, fmfgsnsn]
