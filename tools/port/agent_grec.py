"""Course-of-values recursion over the nonnegative integers with frecs."""
AUTHOR = "opus"
LIBRARY = "the Foundation library for Lean"
MOD = "Foundation.FirstOrder.Arithmetic"
FPS = "( < Fr NN0 /\\ < Po NN0 /\\ < Se NN0 )"
INFRA = ("This is set.mm infrastructure for codes of terms and formulas, "
         "with no Lean counterpart.")


def thm(label, text, hyps, concl, steps, dv=None):
    """Packs one theorem with no Lean counterpart."""
    out = dict(
        label=label, lean=None, module=MOD, text=f"{text}  {INFRA}",
        hyps=hyps, concl=concl, steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


def pred(v):
    """Steps proving that the predecessors of ` v ` are ` ( 0 ..^ v ) ` ."""
    return [("p", "nn0frecspred", "", f"|- ( {v} e. NN0 -> "
             f"Pred ( < , NN0 , {v} ) = ( 0 ..^ {v} ) )")]


nn0frecswf = thm(
    "nn0frecswf",
    "The usual order on the nonnegative integers is well-founded, a partial "
    "order and set-like, which are the conditions of ~ fpr1 , ~ fpr2 and "
    "~ fpr3 .  Compare ~ ltweuz .",
    [], f"|- {FPS}",
    [
        ("u", "nn0uz", ""),
        ("w0", "ltweuz", "", "|- < We ( ZZ>= ` 0 )"),
        ("eq", "weeq2", "", "|- ( NN0 = ( ZZ>= ` 0 ) -> "
         "( < We NN0 <-> < We ( ZZ>= ` 0 ) ) )"),
        ("b", "ax-mp", "u eq"),
        ("we", "mpbir", "w0 b"),
        ("fri", "wefr", "", "|- ( < We NN0 -> < Fr NN0 )"),
        ("fr", "ax-mp", "we fri"),
        ("ori", "weso", "", "|- ( < We NN0 -> < Or NN0 )"),
        ("or", "ax-mp", "we ori"),
        ("poi", "sopo", "", "|- ( < Or NN0 -> < Po NN0 )"),
        ("po", "ax-mp", "or poi"),
        ("ex", "nn0ex", ""),
        ("sei", "exse", "", "|- ( NN0 e. _V -> < Se NN0 )"),
        ("se", "ax-mp", "ex sei"),
        ("qed", "3pm3.2i", "fr po se"),
    ],
)

nn0frecspred = thm(
    "nn0frecspred",
    "The predecessors of a nonnegative integer under ` < ` are the "
    "nonnegative integers below it.  Compare ~ prednn0 .",
    [], "|- ( N e. NN0 -> Pred ( < , NN0 , N ) = ( 0 ..^ N ) )",
    [
        ("pr", "prednn0", "", "|- ( N e. NN0 -> Pred ( < , NN0 , N ) = "
         "( 0 ... ( N - 1 ) ) )"),
        ("z", "nn0z", "", "|- ( N e. NN0 -> N e. ZZ )"),
        ("fo", "fzoval", "", "|- ( N e. ZZ -> ( 0 ..^ N ) = "
         "( 0 ... ( N - 1 ) ) )"),
        ("f", "syl", "z fo"),
        ("qed", "eqtr4d", "pr f"),
    ],
)

HG = ("1", "|- F = frecs ( < , NN0 , G )")

nn0frecs1 = thm(
    "nn0frecs1",
    "A function defined by recursion over all smaller nonnegative integers "
    "is a function on ` NN0 ` .  Special case of ~ fpr1 .",
    [HG], "|- F Fn NN0",
    [
        ("wf", "nn0frecswf", ""),
        ("f1", "fpr1", "1", f"|- ( {FPS} -> F Fn NN0 )"),
        ("qed", "ax-mp", "wf f1"),
    ],
)

nn0frecs2 = thm(
    "nn0frecs2",
    "The value of a function defined by recursion over all smaller "
    "nonnegative integers at ` N ` is computed from its restriction to the "
    "integers below ` N ` .  Special case of ~ fpr2 .",
    [HG], "|- ( N e. NN0 -> ( F ` N ) = "
    "( N G ( F |` ( 0 ..^ N ) ) ) )",
    [
        ("wf", "nn0frecswf", ""),
        ("f2", "fpr2", "1", f"|- ( ( {FPS} /\\ N e. NN0 ) -> ( F ` N ) = "
         "( N G ( F |` Pred ( < , NN0 , N ) ) ) )"),
        ("m", "mpan", "wf f2"),
    ] + pred("N") + [
        ("r", "reseq2d", "p", "|- ( N e. NN0 -> ( F |` Pred ( < , NN0 , N ) "
         ") = ( F |` ( 0 ..^ N ) ) )"),
        ("o", "oveq2d", "r", "|- ( N e. NN0 -> ( N G ( F |` Pred ( < , NN0 "
         ", N ) ) ) = ( N G ( F |` ( 0 ..^ N ) ) ) )"),
        ("qed", "eqtrd", "m o"),
    ],
)

MPO = "( x e. _V , g e. _V |-> C )"
RN = "( F |` ( 0 ..^ N ) )"
PH = "( N e. NN0 /\\ D e. V )"

nn0frecsval = thm(
    "nn0frecsval",
    "The value of a function defined by recursion over all smaller "
    "nonnegative integers, given by an expression ` C ` in the argument "
    "` x ` and the restriction ` g ` of the function to the integers below "
    "` x ` .  This is the form used to compute recursive functions on codes.",
    [("1", f"|- F = frecs ( < , NN0 , {MPO} )"),
     ("2", f"|- ( ( x = N /\\ g = {RN} ) -> C = D )")],
    f"|- ( {PH} -> ( F ` N ) = D )",
    [
        ("fv", "nn0frecs2", "1", f"|- ( N e. NN0 -> ( F ` N ) = "
         f"( N {MPO} {RN} ) )"),
        ("fvp", "adantr", "fv", f"|- ( {PH} -> ( F ` N ) = "
         f"( N {MPO} {RN} ) )"),
        ("id", "eqid", "", f"|- {MPO} = {MPO}"),
        ("ovm", "ovmpoga", "2 id", f"|- ( ( N e. _V /\\ {RN} e. _V /\\ "
         f"D e. V ) -> ( N {MPO} {RN} ) = D )"),
        ("n", "simpl", "", f"|- ( {PH} -> N e. NN0 )"),
        ("nv", "elexd", "n"),
        ("fn", "nn0frecs1", "1"),
        ("funi", "fnfun", "", "|- ( F Fn NN0 -> Fun F )"),
        ("fun", "ax-mp", "fn funi"),
        ("ov", "ovex", "", "|- ( 0 ..^ N ) e. _V"),
        ("rexi", "resfunexg", "", f"|- ( ( Fun F /\\ ( 0 ..^ N ) e. _V ) "
         f"-> {RN} e. _V )"),
        ("rex", "mp2an", "fun ov rexi"),
        ("rr", "a1i", "rex", f"|- ( {PH} -> {RN} e. _V )"),
        ("d", "simpr", "", f"|- ( {PH} -> D e. V )"),
        ("val", "syl3anc", "nv rr d ovm"),
        ("qed", "eqtrd", "fvp val"),
    ],
    dv=["$d g x $.", "$d D g x $.", "$d F g x $.", "$d N g x $."],
)

P3 = "( N e. NN0 /\\ M e. NN0 /\\ M < N )"

nn0frecsres = thm(
    "nn0frecsres",
    "The restriction of a function to the integers below ` N ` has the "
    "value of the function at each smaller nonnegative integer.  Used to "
    "read off earlier values in a recursion of the form of ~ nn0frecsval .",
    [], f"|- ( {P3} -> ( {RN} ` M ) = ( F ` M ) )",
    [
        ("m", "simp2", "", f"|- ( {P3} -> M e. NN0 )"),
        ("n", "simp1", "", f"|- ( {P3} -> N e. NN0 )"),
        ("nz", "nn0zd", "n"),
        ("lt", "simp3", "", f"|- ( {P3} -> M < N )"),
        ("c", "3jca", "m nz lt"),
        ("e", "elfzo0z", "", "|- ( M e. ( 0 ..^ N ) <-> "
         "( M e. NN0 /\\ N e. ZZ /\\ M < N ) )"),
        ("el", "sylibr", "c e"),
        ("fr", "fvres", "", f"|- ( M e. ( 0 ..^ N ) -> ( {RN} ` M ) = "
         "( F ` M ) )"),
        ("qed", "syl", "el fr"),
    ],
)

HPR = "( H |` Pred ( < , NN0 , n ) )"
HFZ = "( H |` ( 0 ..^ n ) )"

nn0frecs3 = thm(
    "nn0frecs3",
    "A function on ` NN0 ` that satisfies the equation of a recursion over "
    "all smaller nonnegative integers is the function defined by that "
    "recursion.  Special case of ~ fpr3 .",
    [HG],
    "|- ( ( H Fn NN0 /\\ A. n e. NN0 ( H ` n ) = "
    f"( n G {HFZ} ) ) -> F = H )",
    [
        ("wf", "nn0frecswf", ""),
        ("f3", "fpr3", "1", f"|- ( ( {FPS} /\\ ( H Fn NN0 /\\ "
         f"A. n e. NN0 ( H ` n ) = ( n G {HPR} ) ) ) -> F = H )"),
        ("m", "mpan", "wf f3"),
    ] + pred("n") + [
        ("r", "reseq2d", "p", f"|- ( n e. NN0 -> {HPR} = {HFZ} )"),
        ("o", "oveq2d", "r", f"|- ( n e. NN0 -> ( n G {HPR} ) = "
         f"( n G {HFZ} ) )"),
        ("e", "eqeq2d", "o", f"|- ( n e. NN0 -> ( ( H ` n ) = "
         f"( n G {HPR} ) <-> ( H ` n ) = ( n G {HFZ} ) ) )"),
        ("b", "ralbiia", "e"),
        ("qed", "sylan2br", "b m"),
    ],
    dv=["$d F n $.", "$d G n $.", "$d H n $."],
)

SPR = "( Pred ( < , NN0 , n ) C_ S -> n e. S )"
SFZ = "( ( 0 ..^ n ) C_ S -> n e. S )"

nn0frecsind = thm(
    "nn0frecsind",
    "Strong induction on the nonnegative integers for sets:  a set of "
    "nonnegative integers that contains every ` n ` whose smaller "
    "nonnegative integers it contains is ` NN0 ` .  Special case of "
    "~ frpoind .",
    [], f"|- ( ( S C_ NN0 /\\ A. n e. NN0 {SFZ} ) -> S = NN0 )",
    [
        ("wf", "nn0frecswf", ""),
        ("fi", "frpoind", "", f"|- ( ( {FPS} /\\ ( S C_ NN0 /\\ "
         f"A. n e. NN0 {SPR} ) ) -> NN0 = S )"),
        ("m", "mpan", "wf fi"),
    ] + pred("n") + [
        ("s", "sseq1d", "p", "|- ( n e. NN0 -> ( Pred ( < , NN0 , n ) C_ S "
         "<-> ( 0 ..^ n ) C_ S ) )"),
        ("i", "imbi1d", "s", f"|- ( n e. NN0 -> ( {SPR} <-> {SFZ} ) )"),
        ("b", "ralbiia", "i"),
        ("t", "sylan2br", "b m"),
        ("qed", "eqcomd", "t"),
    ],
    dv=["$d n S $."],
)

AFZ = "A. m e. ( 0 ..^ n ) [. m / n ]. ph"
APR = "A. m e. Pred ( < , NN0 , n ) [. m / n ]. ph"

nn0frecsinds = thm(
    "nn0frecsinds",
    "Strong induction on the nonnegative integers for a wff:  if ` ph ` "
    "holds at ` n ` whenever it holds at all smaller nonnegative integers "
    "` m ` , then it holds everywhere.  Special case of ~ frpoinsg .  "
    "Compare ~ nn0sinds .",
    [("1", f"|- ( n e. NN0 -> ( {AFZ} -> ph ) )")],
    "|- A. n e. NN0 ph",
    pred("n") + [
        ("q", "raleqdv", "p", f"|- ( n e. NN0 -> ( {APR} <-> {AFZ} ) )"),
        ("i", "imbi1d", "q", f"|- ( n e. NN0 -> ( ( {APR} -> ph ) <-> "
         f"( {AFZ} -> ph ) ) )"),
        ("j", "mpbird", "1 i"),
        ("k", "adantl", "j", f"|- ( ( {FPS} /\\ n e. NN0 ) -> "
         f"( {APR} -> ph ) )"),
        ("s", "frpoinsg", "k"),
        ("wf", "nn0frecswf", ""),
        ("qed", "ax-mp", "wf s"),
    ],
    dv=["$d m n $.", "$d m ph $."],
)

ALL = [
    nn0frecswf, nn0frecspred, nn0frecs1, nn0frecs2, nn0frecsval,
    nn0frecsres, nn0frecs3, nn0frecsind, nn0frecsinds,
]
