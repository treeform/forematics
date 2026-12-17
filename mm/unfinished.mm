$(
  Unfinished work in Forematics

  This file contains only comments. The labels below point to checked
  special cases or intermediate results. The full goals remain open in
  this edition. The numbering follows Freek Wiedijk's list at
  https://www.cs.ru.nl/~freek/100/ .

  Five goals with partial results
  -------------------------------

   6. Goedel's incompleteness theorem
      prvncefirst proves the first theorem under soundness and primitive
      recursion hypotheses, including a derivation checker. Claude Opus 5.5
      wrote the proof with review by Claude Fable 5.2.

  16. Insolvability of the general quintic and higher degrees by radicals
      abelruffini5 covers the generic monic quintic over the complex numbers.
      Higher degrees remain. Beckett Kaplinski contributed the proof with
      assistance from OpenAI Codex.

  28. Pascal's hexagon theorem
      Jiamin Zhao's pascalbr proves the bracket identity for six points on
      a real conic. The collinearity conclusion remains.

  33. Fermat's last theorem
      flt3 covers exponent three and flt4 covers exponent four.
      Beckett Kaplinski contributed flt3 with assistance from OpenAI Codex.
      Alexander van der Vekens contributed flt4.

  36. Brouwer's fixed point theorem
      Brendan Leahy's broucube covers the unit cube.

  Seventeen goals without a linked proof
  --------------------------------------

  12. Independence of the parallel postulate
  13. Euler's polyhedron formula
  21. Green's theorem
  24. Independence of the continuum hypothesis
  29. Feuerbach's theorem
  32. Four color theorem
  41. Puiseux's theorem
  43. Isoperimetric theorem
  47. Central limit theorem
  50. There are five Platonic solids
  53. Transcendence of pi
  56. Hermite-Lindemann theorem
  59. Laws of large numbers
  62. Fair games theorem
  82. Littlewood's dissection of cubes
  92. Pick's theorem
  99. Buffon's needle problem
$)

$(
  Proof sketches from set.mm
  --------------------------

  These excerpts preserve the original authors' text, hypotheses and
  partial derivations. A question mark in a proof marks a missing step.
  Some drafts use older definitions or share a label with a later proof.
  For example, the draft flt3 below predates Kaplinski's completed proof.

  Line numbers refer to mm/set.mm in the Forematics revision
  https://github.com/treeform/forematics/blob/3add726a254dc9f1f3883745568c24032de877fe/mm/set.mm .
  The Metamath contributors dedicated their work to the public domain
  under CC0 at https://creativecommons.org/publicdomain/zero/1.0/ .
  Credits use the initials from set.mm, including AV for Alexander van der
  Vekens, BJ for Benoit Jubin, NM for Norman Megill and SN for Steven Nguyen.
$)

$( Lines 97662-97683. $)
$(
  @{
    xpixp.1 @e |- P = X_ x e. { (/) , 1o } if ( x = (/) , A , B ) @.
    xpixp.1 @e |- P = X_ x e. 2o if ( x = (/) , A , B ) @.
    xpixp.1 @e |- P =
               X_ x e. { (/) , 1o } ( { <. (/) , A >. , <. 1o , B >. } ` x ) @.
    @( A Cartesian product in terms of an infinite Cartesian product. @)
    xpixp @p |- ( A X. B ) =
                ( ran ( U. P |` { (/) } ) X. ran ( U. P |` { 1o } ) ) @=
?@.
      @( [ ?] @) @( [29-Sep-2006] @)
  @}

  @{
    ixpxp.1 @e |- P = ( A X. B ) @.
    @( An infinite Cartesian product in terms of a Cartesian product. @)
    ixpxp @p |- X_ x e. { (/) , 1o } if ( x = (/) , A , B ) =
                { ( { (/) } X. dom P ) , ( { 1o } X. ran P ) } @=
?@.
      @( [ ?] @) @( [29-Sep-2006] @)
  @}
$)

$( Lines 125384-125406. $)
$(
  @{
    @d x z @.  @d y z @.
    axpowndNEWlem1 @p |- ( A. x x = y ->
        ( ( A. x x = y -> E. z A. x ( E. z z e. y -> x e. z ) )
         -> E. x A. y ( A. x ( E. z x e. y -> A. y x e. z ) -> y e. x ) ) ) @=
      ( weq wal wel wex wi cv csn c0 wceq wn wcel wa en2lp vex snid biantru
      mtbir snnzOLD a1bi mtbi neq0 imbi1i albii bicomi snex eqeq1 notbid eleq1
    imbi12d spcv sylbi mto hbae wb elequ2 sps exbidv imbi1d albidh mtbii nexdv
     pm2.21d a2i com12 ) ABDZAEZCBFZCGZACFZHZAEZCGZHVIABFCGVLBEHAEBAFHBEAGZVIVO
      VPVIVOVPVIVNCVICAFZCGZVLHZAEZVNVTCIZJZKLZMZWBWANZHZWEWFWEWEWAWBNZOWBWAPWG
      WEWACQZRSTWDWEWAWHUAUBUCVTAIZKLZMZVLHZAEZWFWMVTWLVSAWKVRVLCWIUDUEUFUGWLWF
      AWBWAUHWIWBLZWKWDVLWEWNWJWCWIWBKUIUJWIWBWAUKULUMUNUOVIVSVMAABAUPVIVRVKVLV
      IVQVJCVHVQVJUQAABCURUSUTVAVBVCVDVEVFVG @.
  @}

  @{
    @d x w @.  @d y w @.
   axpowndNEW @p |- ( ( A. x x = y -> E. z A. x ( E. z z e. y -> x e. z ) ) ->
               E. x A. y ( A. x ( E. z x e. y -> A. y x e. z ) -> y e. x ) ) @=
?@.
  @}
$)

$( Lines 158832-158854. $)
$(
  @{
    @d j K @.  @d j M @.  @d j N @.
    @( Union of two adjacent finite sets of sequential integers. @)
    fzunt @p |- ( ( ( K e. ZZ /\ M e. ZZ /\ N e. ZZ ) /\ ( K <_ M /\ M <_ N ) )
                 -> ( ( K ... M ) u. ( M ... N ) ) = ( K ... N ) ) @=
      ( vj cz wcel w3a cle wbr wa cfz co cun cv wo cr wb wi letr expd com23
      3exp com3l imp42 adantlll adantrl anim2d 3expa imp adantlrl adantrr
      anim1d jaod impbid exp42 com34 ex 3imp zre syl3anOLD syl5OLD pm5.32d andi
      bicomi syl5bbOLD elfz1 3anass bitrdi 3adant3 adantr 3adant1 orbi12d
      3adant2 3bitr4d elun eqrdv ) AEFZBEFZCEFZGZABHIZBCHIZJZJZDABKLZBCKLZMZACK
      LZWDDNZWEFZWIWFFZOZWIWHFZWIWGFWDWIEFZAWIHIZWIBHIZJZJZWNBWIHIZWICHIZJZJZOZ
      WNWOWTJZJZWLWMWDWNWQXAOZJZXEXCWDWNXFXDWDWIPFZXFXDQZWNVTWCXHXIRZAPFZBPFZCP
      FZWCXJRZVQVRVSXKXLXMXNXKXLXMXNRXKXLJZXMXHWCXIXOXMXHWCXIXOXMXHJZJZWCJZXFXD
      XRWQXDXAXRWPWTWOXQWBWPWTRZWAXLXPWBXSXKXLXMXHWBXSXHXLXMWBXSRZXHXLXMXTXHXLX
      MGZWPWBWTYAWPWBWTWIBCSTUAUBUCUDUEUFUGXRWSWOWTXQWAWSWORZWBXOXHWAYBXMXOXHJZ
      WAYBYCWAWSWOXKXLXHWAWSJWORABWISUHTUIUJUKULUM?UNUOUPUQURAUSBUSCUSUTUIWIUSV
      AVBXGXCWNWQXAVCVDVEWDWJWRWKXBVTWJWRQZWCVQVRYDVSVQVRJWJWNWOWPGWRWIABVFWNWO
      WPVGVHVIVJVTWKXBQZWCVRVSYEVQVRVSJWKWNWSWTGXBWIBCVFWNWSWTVGVHVKVJVLVTWMXEQ
      ZWCVQVSYFVRVQVSJWMWNWOWTGXEWIACVFWNWOWTVGVHVMVJVNWIWEWFVOVEVP @.
      @( [ ?] @) @( [21-Jul-2005] @)
  @}
$)

$( Lines 169034-169066. $)
$(
  @( Two ways to express the ` K ` th digit in the decimal expansion of a
     number ` A ` (when base ` B = 10 ` ). ` K = 1 ` corresponds to the first
     digit after the decimal point. @)
  digit3 @p |- ( ( A e. RR /\ B e. NN /\ K e. NN ) -> ( ( B ^ K ) x. ( ( A mod
 ( 1 / ( B ^ K ) ) ) - ( A mod ( 1 / ( B ^ ( K - 1 ) ) ) ) ) ) = ( ( |_ ` ( ( B
   ^ K ) x. A ) ) - ( B x. ( |_ ` ( ( B ^ ( K - 1 ) ) x. A ) ) ) ) ) @=
    ( cr wcel cn w3a cexp co cmul cfl cfv c1 cmin cdiv cmo oveq12d cc wceq
    subdi wa crp cn0 rpexpcl nnrp nnnn0 syl2anOLD rpre syl recnd 3adant1 mulcl
    nnm1nn0 rpreccl rpcn remulcl reexpcl nnre sylan2OLD 3impb reflcl
    sylancOLD cc0
    wne ax-1ne0 redivcl mp3an3 1re sylanclOLD syl3anc eqcomd eqtrd eqid a1i
    nnncan1 recn 3ad2ant1 modval ax-1cn pm3.2i divdiv2 mp3an2 expcl sylanOLD
    expne0i 3expa rpcnne0 jca fveq2d oveq2d adantlr div1 ) ADEZBFEZCFEZGZBCHIZ
    AJIKLBBCMNIZHIZAJIKLJINIZWQAMWQOIZPIZAMWSOIZPIZNIZJIZWPWTWQXCAWSJIZKLZJIZXA
    AWQJIZMOIZKLZJIZNIZJIZXFWPWTWQXIJIWQXMJINIZXO????????QWPXOXPWQREZXIREZXMREZ
    XOXPSWPWQXIXMT??????WNWOUAZWQUBEZWQDEZBUBEZCUCEZYAWNWOBCUDBUEZCUFZUGZWQUHUI
    ZUJUKXCREZXHREXRWPXCXHULWNWOYIWMXTXCUBEZYIXTWSUBEZYJYCWRUCEZYKWNWOBWRUDYECU
    MZUGWSUNUIZXCUOUIUKWPXHWPXGDEZXHDEWMWNWOYOWMWSDEZYOXTAWSUPBDEYLYPWNWOBWRUQB
    URYMUGZUSUTXGVAUIUJVBZWPXMXADEZXLDEZXMDEWPXAXLUPWNWOYSWMXTXAUBEZYSXTYAUUAYG
    WQUNUIZXAUHUIUKWPXKDEZYTXJDEZMDEZUUCWPUUDUUEMVCVDZUUCVEXJMVFVGWMWNWOUUDWMYB
    UUDXTAWQUPYHUSUTVHVIXKVAUIVBUJZVJVKVLWPWQWQXNXEJWQWQSWPWQVMVNWPXNAXMNIZAXIN
    IZNIZXEWPUUJXNAREZXSXRUUJXNSWPAXMXIVOWMWNUUKWOAVPZVQUUGYRVJVKWPXEUUJWMWNWOX
    EUUJSWMXTUAZXBUUHXDUUINUUMXBAXAAXAOIZKLZJIZNIZUUHWMUUAXBUUQSXTAXAVRUUBUSUUM
    UUPXMANUUMUUOXLXAJUUMUUNXKKUUKXQWQVCVDZUAZUUNXKSZWMXTUUKMREZUUFUAZUUSUUTUVA
    UUFVSVEVTZAMWQWAWBUULYCYDUUSWNWOYCYDUAXQUURBREZYDXQYCBCWCBUOWDUVDBVCVDZUAZY
    DUURYCUVDUVEYDUURBCWEWFBWGZWDWHYEYFUGUGWIWJWJVLUUMXDAXCAXCOIZKLZJIZNIZUUIWM
    YJXDUVKSXTAXCVRYNUSUUMUVJXIANUUMUVIXHXCJUUMUVHXGKUUMUVHXGMOIZXGUUKWSREZWSVC
    VDZUAZUVHUVLSZWMXTUUKUVBUVOUVPUVCAMWSWAWBUULUVFYLUVOWNWOUVFYLUAUVMUVNUVDYLU
    VMUVEBWRWCWKUVDUVEYLUVNBWRWEWFWHWNYCUVFYEUVGUIYMUGUGUUMXGREZUVLXGSUUKUVMUVQ
    WMXTAWSULUULXTWSYQUJUGXGWLUIVLWIWJWJVLQUTVKVLQVLVK @.
    @( [ ?] @) @( [27-Dec-2008] @)
$)

$( Lines 226143-226148. $)
    $(
    pockthg @p |- ( ph -> ( N e. Prime <-> A. p e. Prime ( p || A -> E. x e. ZZ
                   ( ( ( x ^ ( N - 1 ) ) mod N ) = 1 /\
                     ( ( ( x ^ ( ( N - 1 ) / p ) ) - 1 ) gcd N ) = 1 ) ) ) ) @=
      ? @.
    $)

$( Lines 262778-262795. $)
    $( A Moore space is a complete lattice under inclusion.  (Contributed by
       Stefan O'Rear, 31-Jan-2015.)  TODO ( ~ df-riota update): Finish this
       proof using the new ~ isclat then use it to replace ~ mreclatBAD
       below. $)
$(
    mreclat $p |- ( C e. ( Moore ` X ) -> I e. CLat ) $=
      ( vy vx vs vz cfv wcel cpo cdm wceq wa cv wbr wral eqid jca sylibr ipopos
      cmre club cbs cpw cglb ccla a1i cple wi wreu crab biid lubdm wss vex elpw
      wrex wrmo adantr simpr poslubmo syl sylan2b ralrimiva rabid2 eqtr4d glbdm
      reu5 posglbmo isclat ) ACUBIJZBKJZBUCIZLZBUDIZUEZMZBUFIZLZVQMZNZNBUGJVLVM
      WBVMVLABDUAUHZVLVRWAVLVOEOZFOZBUIIZPEGOZQWDHOZWFPEWGQWEWHWFPUJHVPQNZFVPUK
      ZGVQULZVQVLWIFEHVPVNBWFKGVPRZWFRZVNRZWIUMWCUNVLWJGVQQVQWKMVLWJGVQWGVQJZVL
      WGVPUOZWJWGVPGUPUQZVLWPNZWIFVPURZWIFVPUSZNWJWRWSWT?WRVMWPNZWTWRVMWPVLVMWP
      WCUTVLWPVASZFEHVPWGBWFWMWLVBVCSWIFVPVITVDVEWJGVQVFTVGVLVTWEWDWFPEWGQWHWDW
      FPEWGQWHWEWFPUJHVPQNZFVPUKZGVQULZVQVLXCFEHVPVSBWFKGWLWMVSRZXCUMWCVHVLXDGV
      QQVQXEMVLXDGVQWOVLWPXDWQWRXCFVPURZXCFVPUSZNXDWRXGXH?WRXAXHXBFEHVPWGBWFWMW
      LVJVCSXCFVPVITVDVEXDGVQVFTVGSSVPVNVSBWLWNXFVKT $.
$)

$( Lines 269040-269050. $)
$(
      @( The monoid of endofunctions on a pair consists of the identity, the
         transposition and two mappings to the same element.  (Contributed by
         AV, 18-Feb-2024.) @)
      efmnd2bas @p |- ( ( I e. V /\ J e. W )
                       -> B = ( { { <. I , I >. , <. J , J >. } ,
                                { <. I , J >. , <. J , I >. } } u.
                                { { <. I , I >. , <. J , I >. } ,
                                { <. I , J >. , <. J , J >. } } ) ) @=
        ? @.
$)

$( Lines 409074-409087. $)
$(
    @{
      flfcntr2.y @e |- ( ph -> X e. C ) @.
      flfcntr2.k @e |- ( ph -> K e. N-Locally Comp ) @.
      flfcntr2.1 @e |- ( ph -> F : A --> B ) @.
      flfcntr2.2 @e |- ( ph -> C = ( ( cls ` J ) ` A ) ) @.
      @( The trace of the filter of a function has values on the
         closure of the domain's function.  (Contributed by Thierry Arnoux,
         30-Aug-2020.) @)
      flfcntr2 @p |- ( ph ->
        ( ( K fLimf ( ( ( nei ` J ) ` { X } ) |`t A ) ) ` F ) =/= (/) ) @=
        ? @.
    @}
$)

$( Lines 414342-414370. $)
$(
    @{
      utop2cls.1 @e |- S = { w e. U | `' w = w } @.
      @( Topological closure of a relation in a uniform space.  Proposition 2
         of [BourbakiTop1] p.  II.4. @)
      utop2cls @p |- ( ( U e. ( UnifOn ` X ) /\ ( V e. U /\ `' V = V )
          /\ M C_ ( X X. X ) )
        -> ( ( cls ` J ) ` M ) = |^|_ v e. S ( v o. ( M o. v ) ) ) @=
        ? @.
    @}

    @( For any symmetrical entourage ` V ` and any subset ` A ` , build a
       neighborhood of ` A ` .  Corollary 1 of [BourbakiTop1] p.  II.5. @)
    utopnei @p |- ( ( U e. ( UnifOn ` X ) /\ ( V e. U /\ `' V = V )
        /\ A C_ X ) -> ( V " A ) e. ( ( nei ` J ) ` A ) ) @=
      ? @.

    @( Topological closure in a uniform space.  Corollary 1 of [BourbakiTop1]
       p.  II.5. @)
    utopcls @p |- ( ( U e. ( UnifOn ` X ) /\ A C_ X )
        -> ( ( cls ` J ) ` A ) = |^|_ v e. U ( v " A ) ) @=
      ? @.

    @( Condition for the topology induced by a uniform structure to be
       Hausdorff. @)
    utophaus @p |- ( U e. ( UnifOn ` X ) -> ( J e. Haus <->
      |^| U = ( _I |` X ) ) ) @=
      ? @.
$)

$( Lines 415150-415159. $)
  $(
    cvgfcfilu.j @e |- J = ( TopOpen ` W ) @.
    cvgfcfilu.u @e |- U = ( UnifSt ` W ) @.
    @( In a uniform space, all convergent filters are Cauchy filters bases.
       Proposition 2 of [BourbakiTop1] p.  II.13.  (Contributed by Thierry
       Arnoux, 18-Nov-2017.) @)
    cvgfcfilu @p |- ( ( W e. UnifSp /\ W e. TopSp /\ A e. ( J fLim F ) )
      -> F e. ( CauFilU ` U ) ) @=
      ? @.
  $)

$( Lines 415318-415324. $)
$(
    @( Extension by continuity. Theorem 2 of [BourbakiTop1] p.  II.20. The
       extension obtained by ~ ucnextcn is uniformly continuous.  (Contributed
       by Thierry Arnoux, 25-Jan-20178) @)
    ucnextucn @p |- ( ph -> ( ( J CnExt K ) ` F ) e. ( S uCn U ) ) @=
      ? @.
$)

$( Lines 436512-436726. $)
$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Neighborhoods and closure
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

$(
  @c neiOLD @.
  @c accOLD @.
  @c acc @.
  @c cls @.
  @c int @.

  @( Extend class notation with neighborhood of a metric space point. @)
  cne @a class neiOLD @.

  @( Extend class notation with accumulation points (limit points) of
     a metric space point. @)
  cacOLD @a class accOLD @.

  @( Extend class notation with accumulation points (limit points) of
     a metric space point. @)
  cac @a class acc @.

  @( Extend class notation with closure of a metric space subset. @)
  ccl @a class cls @.

  @( Extend class notation with interior of a metric space subset. @)
  cnt @a class int @.

  @{
    @d u v w x y z @.
    @( Define a function on metric spaces whose value is the relation "subset
       ` x ` is a neighborhood of point ` y ` ". @)
    df-neiOLD @a |- neiOLD =
             { <. z , w >. | ( z e. MetSp /\ w = { <. x , y >. |
      ( x C_ ( 1st ` z ) /\ y e. ( 1st ` z ) /\ E. v e. RR
      ( 0 < v /\ ( y ( ball ` z ) v ) C_ x ) ) } ) } @.

    @( Define a function on metric spaces whose value is the relation " ` x `
       is an accumulation point (limit point) of subset ` y ` ". @)
    df-accOLD @a |- accOLD =
                   { <. z , w >. | ( z e. MetSp /\ w = { <. x , y >. |
      ( x e. ( 1st ` z ) /\ y C_ ( 1st ` z ) /\ A. v ( ( v C_ ( 1st ` z ) /\
       v ( neiOLD ` z ) x ) -> E. u e. v ( u e. y /\ -. u = x ) ) ) } ) } @.

    @( Define a function on metric spaces whose value is the relation " ` x `
       is an accumulation point (limit point) of subset ` y ` ". @)
    df-acc @a |- acc = { <. z , w >. | ( z e. MetSp /\ w = { <. x , y >. |
      ( x e. ( 1st ` z ) /\ y C_ ( 1st ` z ) /\ A. v e. RR ( 0 < v -> E. u e.
      ( x ( ball ` z ) v ) ( u e. y /\ -. u = x ) ) ) } ) } @.

    @( Define a function on metric spaces whose value is the closure function
       on the subsets of the metric space. @)
    df-clsOLD @a |- cls = { <. z , w >. | ( z e. MetSp /\ w = { <. x , y >. |
      ( x C_ ( 1st ` z ) /\
      y = ( x u. { v e. ( 1st ` z ) | v ( acc ` z ) x } ) ) } ) } @.

    @( Define a function on metric spaces whose value is the interior function
       on the subsets of the metric space. @)
    df-ntr @a |- int = { <. z , w >. | ( z e. MetSp /\ w = { <. x , y >. |
      ( x C_ ( 1st ` z ) /\ y = U. { v e. ran ( ball ` z ) | v C_ x } ) } @.
  @}

  @{
    @d u v w x y z M @.  @d v w x y z X @.  @d u v w x y z @.
    accfval.1 @e |- X = ( 1st ` M ) @.
    @( The relation "subset ` x ` is a neighborhood of point ` y ` ". @)
    neifvalOLD @p |- ( M e. MetSp ->
                ( neiOLD ` M ) = { <. x , y >. | ( x C_ X /\
           y e. X /\ E. v e. RR ( 0 < v /\ ( y ( ball ` M ) v ) C_ x ) ) } ) @=
      ( vz vw cv c1st cfv wss wcel cc0 clt wbr cblOLD co wa cr wrex w3a
      copab cms
      cne wceq fveq2 eqtr4di sseq2d eleq2d oveqd sseq1d anbi2d rexbidv
      3anbi123d opabbidv df-neiOLD cpw cxp cvv fvex eqeltri pwex xpex df-3an
      vex elpw 3anbi1i bitr3i opabbii opabssxp eqsstrri ssexi
      fvopab4 ) GHDAIZ
      GIZJKZLZBIZVQMZNCIZOPZVSWAVPQKZRZVOLZSZCTUAZUBZABUCVOELZVSEMZWBVSWADQKZRZ
      VOLZSZCTUAZUBZABUCZUDUEVPDUFZWHWPABWRVRWIVTWJWGWOWRVQEVOWRVQDJKZEVPDJUGFU
      HZUIWRVQEVSWTUJWRWFWNCTWRWEWMWBWRWDWLVOWRWCWKVSWAVPDQUGUKULUMUNUOUPABGHCU
      QWQEURZEUSZXAEEEWSUTFDJVAVBZVCXCVDWQVOXAMZWJSWOSZABUCXBXEWPABXEXDWJWOUBWP
      XDWJWOVEXDWIWJWOVOEAVFVGVHVIVJWOABXAEVKVLVMVN @.
      @( [ ?] @) @( [8-Sep-2006] @)

    @( The relation " ` x ` is an accumulation point (limit point) of subset
       ` y ` ". @)
    accfvalOLD @p |- ( M e. MetSp -> ( accOLD ` M ) = { <. x , y >. |
      ( x e. X /\ y C_ X /\ A. v ( ( v C_ X /\
       v ( neiOLD ` M ) x ) -> E. u e. v ( u e. y /\ -. u = x ) ) ) } ) @=
      ( vz vw cv c1st cfv wcel wss cne wbr wa wceq wn wrex wi wal w3a copab
      cms cacOLD fveq2 eqtr4di eleq2d sseq2d wb breq syl anbi12d imbi1d albidv
      3anbi123d opabbidv df-accOLD cpw cxp cvv fvex eqeltri pwex xpex df-3an
      vex elpw 3anbi2i bitr3i opabbii opabssxp eqsstrri ssexi
      fvopab4 ) HIEAJZ
      HJZKLZMZBJZVSNZCJZVSNZWCVQVROLZPZQZDJZWAMWHVQRSQDWCTZUAZCUBZUCZABUDVQFMZW
      AFNZWCFNZWCVQEOLZPZQZWIUAZCUBZUCZABUDZUEUFVRERZWLXAABXCVTWMWBWNWKWTXCVSFV
      QXCVSEKLZFVREKUGGUHZUIXCVSFWAXEUJXCWJWSCXCWGWRWIXCWDWOWFWQXCVSFWCXEUJXCWE
      WPRWFWQUKVREOUGWCVQWEWPULUMUNUOUPUQURABHICDUSXBFFUTZVAZFXFFXDVBGEKVCVDZFX
      HVEVFXBWMWAXFMZQWTQZABUDXGXJXAABXJWMXIWTUCXAWMXIWTVGXIWNWMWTWAFBVHVIVJVKV
      LWTABFXFVMVNVOVP @.
      @( [ ?] @) @( [8-Sep-2006] @)

    @( The relation " ` x ` is an accumulation point (limit point) of subset
       ` y ` ". @)
    accfval @p |- ( M e. MetSp -> ( acc ` M ) = { <. x , y >. |
      ( x e. X /\ y C_ X /\ A. v e. RR ( 0 < v -> E. u e.
      ( x ( ball ` M ) v ) ( u e. y /\ -. u = x ) ) ) } ) @=
      ( vz vw cv c1st cfv wcel wss cc0 clt wbr wceq wn wa cblOLD co wrex wi cr
      wral w3a copab cms cac fveq2 eqtr4di eleq2d sseq2d wb oveqd rexeq syl
      imbi2d ralbidv 3anbi123d opabbidv df-acc cpw cxp cvv fvex eqeltri pwex
      xpex df-3an vex elpw 3anbi2i bitr3i opabbii opabssxp eqsstrri ssexi
      fvopab4 ) HIEAJZHJZKLZMZBJZWCNZOCJZPQZDJZWEMWIWARSTZDWAWGWBUALZUBZUCZUDZC
      UEUFZUGZABUHWAFMZWEFNZWHWJDWAWGEUALZUBZUCZUDZCUEUFZUGZABUHZUIUJWBERZWPXDA
      BXFWDWQWFWRWOXCXFWCFWAXFWCEKLZFWBEKUKGULZUMXFWCFWEXHUNXFWNXBCUEXFWMXAWHXF
      WLWTRWMXAUOXFWKWSWAWGWBEUAUKUPWJDWLWTUQURUSUTVAVBABHICDVCXEFFVDZVEZFXIFXG
      VFGEKVGVHZFXKVIVJXEWQWEXIMZTXCTZABUHXJXMXDABXMWQXLXCUGXDWQXLXCVKXLWRWQXCW
      EFBVLVMVNVOVPXCABFXIVQVRVSVT @.
      @( [ ?] @) @( [9-Sep-2006] @)

    @( The closure function on the subsets of the metric space. @)
    clsfvalOLD @p |- ( M e. MetSp -> ( cls ` M ) =  { <. x , y >. | ( x C_ X /\
                     y = ( x u. { v e. X | v ( acc ` M ) x } ) ) } ) @=
      ( vz vw cv c1st cfv wss cac wbr crab cun wceq wa copab cms ccl fveq2
      eqtr4di sseq2d rabeq syl wb breq rabbidv eqtrd uneq2d eqeq2d anbi12d
      opabbidv df-clsOLD cpw wcel cvv vex elpw anbi1i opabbii fvex eqeltri
      pwex
      opabex2 eqeltrri fvopab4 ) GHDAIZGIZJKZLZBIZVICIZVIVJMKZNZCVKOZPZQZRZAB
      SVIELZVMVIVNVIDMKZNZCEOZPZQZRZABSZTUAVJDQZVTWGABWIVLWAVSWFWIVKEVIWIVKDJKZ
      EVJDJUBFUCZUDWIVRWEVMWIVQWDVIWIVQVPCEOZWDWIVKEQVQWLQWKVPCVKEUEUFWIVPWCCEW
      IVOWBQVPWCUGVJDMUBVNVIVOWBUHUFUIUJUKULUMUNABGHCUOVIEUPZUQZWFRZABSWHURWOWG
      ABWNWAWFVIEAUSUTVAVBABWMWEEEWJURFDJVCVDVEVFVGVH @.
      @( [ ?] @) @( [8-Sep-2006] @)

    @( The interior function on the subsets of the metric space. @)
    ntrfval @p |- ( M e. MetSp -> ( int ` M ) =  { <. x , y >. | ( x C_ X /\
                     y = U. { v e. ran ( ball ` M ) | v C_ x } ) } ) @=
?@.
  @}

  @{
    @d w x y z M @.  @d w x y z P @.  @d w x y z S @.  @d w x y z X @.
    accbr.1 @e |- X = ( 1st ` M ) @.
    @( A neighborhood of a point ` P ` is any subset ` S ` that contains a ball
       around ` P ` .  Definition of neighborhood in [Kreyszig] p. 19. @)
    neibrOLD @p |- ( ( M e. MetSp /\ S C_ X /\ P e. X ) ->
                    ( S ( neiOLD ` M ) P <->
                E. x e. RR ( 0 < x /\ ( P ( ball ` M ) x ) C_ S ) ) ) @=
     ( vy vz cms wcel wss w3a cne cfv wbr cv cc0 clt cblOLD co wa cr wrex copab
      wb wceq neifvalOLD breq syl 3ad2ant1 cpw sseq1 sseq2 anbi2d rexbidv
      3anbi13d eleq1 oveq1 sseq1d 3anbi23d eqid brabg cvv c1st fvex eqeltri
   elpw2g ax-mp sylanbrOLD df-3an baibr bitr4d 3adant1 bitrd ) DIJZCEKZBEJZLCBD
      MNZOZCBGPZEKZHPZEJZQAPZROZWBWDDSNZTZVTKZUAZAUBUCZLZGHUDZOZWEBWDWFTZCKZUAZ
      AUBUCZVOVPVSWMUEZVQVOVRWLUFWRGHADEFUGCBVRWLUHUIUJVPVQWMWQUEVOVPVQUAZWMVPV
      QWQLZWQCEUKZJZVQWMWTUEVPWKVPWCWEWGCKZUAZAUBUCZLWTGHCBXAEWLVTCUFZWAVPWJXEW
      CVTCEULXFWIXDAUBXFWHXCWEVTCWGUMUNUOUPWBBUFZWCVQXEWQVPWBBEUQXGXDWPAUBXGXCW
      OWEXGWGWNCWBBWDWFURUSUNUOUTWLVAVBEVCJXBVPUEEDVDNVCFDVDVEVFCEVCVGVHVIWTWSW
      QVPVQWQVJVKVLVMVN @.
      @( [ ?] @) @( [8-Sep-2006] @)

    @( ` P ` is an accumulation point (also called limit point) of a subset
       ` S ` iff every ball around ` P ` contains a point in ` S ` distinct
       from ` P ` .  Definition 2.20(b) [Rudin] p. 28. @)
    accbr @p |- ( ( M e. MetSp /\ P e. X /\ S C_ X ) -> ( P ( acc ` M ) S <->
            A. x e. RR ( 0 < x -> E. y e. ( P ( ball ` M ) x )
                ( y e. S /\ -. y = P ) ) ) ) @=
      ( vz vw cms wcel wss w3a cac cfv wbr cv cc0 clt wceq wn wa cblOLD co wrex
      wi cr wral copab wb accfval breq syl 3ad2ant1 cpw eleq1 oveq1 rexeq
      eqeq2 notbid anbi2d rexbidv bitrd imbi2d ralbidv 3anbi13d sseq1 eleq2
      anbi1d 3anbi23d eqid brabg cvv c1st fvex eqeltri elpw2g ax-mp sylan2brOLD
      df-3an baibr bitr4d 3adant1 ) EJKZCFKZDFLZMCDENOZPZCDHQZFKZIQZFLZRAQZSPZB
      QZWKKZWOWITZUAZUBZBWIWMEUCOZUDZUEZUFZAUGUHZMZHIUIZPZWNWODKZWOCTZUAZUBZBCW
      MWTUDZUEZUFZAUGUHZWDWEWHXGUJZWFWDWGXFTXPHIABEFGUKCDWGXFULUMUNWEWFXGXOUJWD
      WEWFUBZXGWEWFXOMZXOWEDFUOZKZXGXRUJWFXEWEWLWNWPXJUBZBXLUEZUFZAUGUHZMXRHICD
      FXSXFWICTZWJWEXDYDWLWICFUPYEXCYCAUGYEXBYBWNYEXBWSBXLUEZYBYEXAXLTXBYFUJWIC
      WMWTUQWSBXAXLURUMYEWSYABXLYEWRXJWPYEWQXIWICWOUSUTVAVBVCVDVEVFWKDTZWLWFYDX
      OWEWKDFVGYGYCXNAUGYGYBXMWNYGYAXKBXLYGWPXHXJWKDWOVHVIVBVDVEVJXFVKVLFVMKXTW
      FUJFEVNOVMGEVNVOVPDFVMVQVRVSXRXQXOWEWFXOVTWAWBWCVC @.
      @( [ ?] @) @( [9-Sep-2006] @)

    @( ` P ` is an accumulation point (also called limit point) of a subset
       ` S ` iff every neighborhood of ` P ` contains a point in ` S ` distinct
       from ` P ` .  Definition of accumulation point in [Kreyszig] p. 21. @)
    accbrOLD @p |- ( ( M e. MetSp /\ P e. X /\ S C_ X ) -> ( P ( accOLD ` M ) S
                   <-> A. x ( ( x C_ X /\ x ( neiOLD ` M ) P ) -> E. y e. x
                   ( y e. S /\ -. y = P ) ) ) ) @=
      ( vz vw cms wcel wss w3a cacOLD cfv wbr cv cne wa wceq wn wrex wi wal
      copab wb accfvalOLD
      breq syl 3ad2ant1 cpw eleq1 breq2 anbi2d eqeq2 notbid rexbidv
      imbi12d albidv 3anbi13d sseq1 eleq2 anbi1d imbi2d 3anbi23d eqid brabg
      cvv c1st fvex eqeltri elpw2g ax-mp sylan2brOLD
      df-3an baibr bitr4d 3adant1
      bitrd ) EJKZCFKZDFLZMCDENOZPZCDHQZFKZIQZFLZAQZFLZWIWEEROZPZSZBQZWGKZWNWET
      ZUAZSZBWIUBZUCZAUDZMZHIUEZPZWJWICWKPZSZWNDKZWNCTZUAZSZBWIUBZUCZAUDZVTWAWD
      XDUFZWBVTWCXCTXNHIABEFGUGCDWCXCUHUIUJWAWBXDXMUFVTWAWBSZXDWAWBXMMZXMWADFUK
      ZKZXDXPUFWBXBWAWHXFWOXISZBWIUBZUCZAUDZMXPHICDFXQXCWECTZWFWAXAYBWHWECFULYC
      WTYAAYCWMXFWSXTYCWLXEWJWECWIWKUMUNYCWRXSBWIYCWQXIWOYCWPXHWECWNUOUPUNUQURU
      SUTWGDTZWHWBYBXMWAWGDFVAYDYAXLAYDXTXKXFYDXSXJBWIYDWOXGXIWGDWNVBVCUQVDUSVE
      XCVFVGFVHKXRWBUFFEVIOVHGEVIVJVKDFVHVLVMVNXPXOXMWAWBXMVOVPVQVRVS @.
      @( [ ?] @) @( [8-Sep-2006] @)

    @( The closure of a subset of a metric space consists of the subset and
       the accumulation points of the subset.  Definition of closure of
       [Kreyszig] p. 21. @)
    clsval2 @p |- ( ( M e. MetSp /\ S C_ X ) -> ( ( cls ` M ) ` S ) =
                 ( S u. { x e. X | x ( acc ` M ) S } ) ) @=
      ? @.

    @( The interior of a subset of a metric space is the union of all the balls
       it includes.  From Definition 2.20(e) of [Rudin] p. 28.  Rudin uses
       "neighborhood" for what we call "ball." @)
    ntrval @p |- ( ( M e. MetSp /\ S C_ X ) -> ( ( int ` M ) ` S ) =
                 U. { x e. ran ( ball ` M ) | x C_ S } ) @=
?@.
  @}
$)

$( Lines 449945-449953. $)
    $(
    @( Refinement of ~ itg2seq : the sequence of functions in ~ itg2seq can be
       chosen to be weakly increasing. @)
    itg2seq2 @p |- ( F : RR --> ( 0 [,] +oo ) -> E. g ( g : NN --> dom S.1 /\
        A. n e. NN ( ( g ` ( n + 1 ) ) oR <_ ( g ` n ) /\
        ( g ` n ) oR <_ F ) /\ ( S.2 ` F ) =
        sup ( ran ( n e. NN |-> ( S.1 ` ( g ` n ) ) ) , RR* , < ) ) ) @=
      ? @.
    $)

$( Lines 470284-470298. $)
    $(
    plydivcn.2 @e |- A = ( CC \ ( `' G " { 0 } ) ) @.
    @( Given two polynomials that are known to be multiples of each other, one
       cannot just divide one by the other as functions to recover the
       quotient, because it would leave holes at each zero of the denominator
       function.  However, a more analytic solution to this algebraic problem
       is to extend the function by continuity over the singularities; here
       we show that this does indeed recover the divisor function.  (If they
       are not properly divisible, the result will have poles instead of
       removable singularities and the continuity extension will fail.)  See
       ~ df-zeta for a more general application of this technique. @)
    plydivcn @p |- ( ( F e. ( Poly ` S ) /\ G e. ( Poly ` S ) /\ G =/= 0p ) ->
     F = ( iota_ f e. ( CC -cn-> CC ) ( f |` A ) = ( ( H oF / G ) |` A ) ) ) @=
      ? @.
    $)

$( Lines 489999-490007. $)
  $(
    areacirc.1 @e |- S = { <. x , y >. | ( ( x e. RR /\ y e. RR ) /\
       ( ( x ^ 2 ) + ( y ^ 2 ) ) <_ ( R ^ 2 ) ) } @.
    @( The area of a circle of radius ` R ` is ` _pi x. R ^ 2 ` . @)
    areacirc @p |- ( ( R e. RR /\ 0 <_ R ) ->
        ( area ` S ) = ( _pi x. ( R ^ 2 ) ) ) @=
      ? @.
      @( [1-Mar-2015] @)
  $)

$( Lines 491692-491743. $)
  $(
  @{
    @d k m n S @.  @d k F @.  @d k m ph @.
    cxpfdcvg.1 @e |- F = ( k e. NN0 |-> ( n e. NN0 |-> sum_ m e. ( 0 ... k )
      ( ( ( -u 1 ^ m ) x. ( k _C m ) ) x. ( ( n + m ) ^c S ) ) ) @.
    @( FIX COMMENT @)
    cxpfdfval @p |- ( K e. NN0 -> ( F ` K ) = ( n e. NN0 |-> sum_ m e.
    ( 0 ... K ) ( ( ( -u 1 ^ m ) x. ( K _C m ) ) x. ( ( n + m ) ^c S ) ) ) ) @=
      ? @.
      @( [18-Jul-2014] @)

    @( FIX COMMENT @)
    cxpfdval @p |- ( ( K e. NN0 /\ N e. NN0 ) -> ( ( F ` K ) ` N ) = sum_ m e.
      ( 0 ... K ) ( ( ( -u 1 ^ m ) x. ( K _C m ) ) x. ( ( N + m ) ^c S ) ) ) @=
      ? @.
      @( [18-Jul-2014] @)

    @( FIX COMMENT @)
    cxpfd0 @p |- ( N e. NN0 -> ( ( F ` 0 ) ` N ) = ( N ^c S ) ) @=
      ? @.
      @( [18-Jul-2014] @)

    cxpfdcvg.2 @e |- ( ph -> K e. NN0 ) @.
    cxpfdcvg.3 @e |- ( ph -> S e. RR ) @.
    @( FIX COMMENT @)
    cxpfddif @p |- ( ph -> ( ( F ` ( K + 1 ) ) ` N ) =
      ( ( ( F ` K ) ` N ) - ( ( F ` K ) ` ( N + 1 ) ) ) ) @=
      ? @.
      @( [18-Jul-2014] @)

    @( FIX COMMENT @)
    cxpfditg @p |- ( ph -> ( ( F ` K ) ` N ) = sum_ m e. ( 0 ... N )
      ( ( ( -u 1 ^ m ) x. ( K _C m ) ) x. ( ( N + m ) ^c S ) ) ) @=
      ? @.
      @( [18-Jul-2014] @)

    cxpfdcvg.4 @e |- ( ph -> S < N ) @.
    @{
      cxpfdle.5 @e |- ( ph -> K e. NN0 ) @.
      cxpfdle.6 @e |- ( ph -> M e. ( ZZ>= ` K ) ) @.
      @( FIX COMMENT @)
      cxpfdle @p |- ( ph -> ( F ` M ) <_ ( F ` K ) ) @=
        ? @.
        @( [18-Jul-2014] @)
    @}

    @( FIX COMMENT @)
    cxpfdcvg @p |- ( ph -> F ~~> 0 ) @=
      ? @.
      @( [18-Jul-2014] @)
  @}
  $)

$( Lines 491745-491807. $)
  $(
  @{
    @d k n s S @.
    @( The value of the zeta function. @)
    zetacl @p |- ( ( S e. CC /\ S =/= 1 ) -> ( zeta ` S ) e. CC ) @=
      ? @.
  @}

  @( Give an alternating sequence related to the zeta function. @)
  zetaalt @p |- ( ( S e. CC /\ 0 < ( Re ` S ) ) ->
    ( ( 1 - ( exp ` ( ( 1 - S ) x. ( log ` 2 ) ) ) ) x. ( zeta ` S ) ) =
    sum_ n e. NN ( ( -u 1 ^ n ) x. ( n ^c -u S ) ) ) @=
    ? @.

  @( Derive the standard expression for the zeta function. (This is usually
     quoted as the definition of the zeta function, but it is not convergent
     everywhere, unlike our definition.) @)
  zetaval2 @p |- ( ( S e. CC /\ 1 < ( Re ` S ) ) ->
    ( zeta ` S ) = sum_ n e. NN ( n ^c -u S ) ) @=
    ? @.

  @{
    @( The laurent expansion of the zeta function about the pole at ` s = 1 ` .
       The function ` J ( n ) ` is commonly known as the ` n ` -th Stieltjes
       constant. @)
    zetaval3.1 @e |- J = ( ~~> ` ( m e. NN |->
          ( sum_ k e. ( 1 ... m ) ( ( ( log ` k ) ^ n ) / k ) -
            ( ( ( log ` m ) ^ ( n + 1 ) ) / ( n + 1 ) ) ) ) ) @.
    zetaval3 @p |- ( ( S e. CC /\ S =/= 1 ) -> ( zeta ` S ) =
      ( ( 1 / ( S - 1 ) ) + sum_ n e. NN0
        ( ( ( ( 1 - S ) ^ n ) / ( ! ` n ) ) x. J ) ) ) @=
      ? @.
  @}

  @( The value of the zeta function on the positive integers. @)
  zetann @p |- ( S e. ( ZZ>= ` 2 ) ->
    ( zeta ` S ) = sum_ n e. NN ( n ^ -u S ) ) @=
    ? @.

  @( The value of ` zeta ( 0 ) ` . @)
  zeta0 @p |- ( zeta ` 0 ) = -u ( 1 / 2 ) @=
    ? @.

  @( The value of ` zeta ( 2 ) ` , whose derivation (with an imprecise proof)
     is attributed to Euler. @)
  zeta2 @p |- ( zeta ` 2 ) = ( ( _pi ^ 2 ) / 6 ) @=
    ? @.

  @( Apery's constant, ` zeta ( 3 ) ` , is irrational. @)
  zeta3irr @p |- ( zeta ` 3 ) e/ QQ @=
    ? @.

  @( The trivial zeroes of the zeta function. @)
  zetatrivz @p |- ( N e. NN -> ( zeta ` ( -u 2 x. N ) ) = 0 ) @=
    ? @.

  @( The nontrivial zeroes of the zeta function are in the critical strip.
     The Riemann Hypothesis would replace this conclusion with
     ` ( Re `` S ) = ( 1 / 2 ) ` . @)
  zetazcs @p |- ( ( S e. ( CC \ ZZ ) /\ ( zeta ` S ) = 0 ) ->
      ( Re ` S ) e. ( 0 (,) 1 ) ) @=
    ? @.
  $)

$( Lines 492752-492766. $)
$(
  @{
    gamcnlem.r @e |- ( ph -> R e. NN ) @.
    gamcnlem.u @e |- U = { x e. CC | ( ( abs ` x ) <_ R /\
      A. m e. NN0 ( 1 / R ) <_ ( abs ` ( x + m ) ) ) } @.
    gamcnlem.f @e |- F = ( m e. NN |->
      ( ( ( ( m + 1 ) / m ) ^c z ) / ( ( z / m ) + 1 ) ) ) @.
    gamcnlem.g @e |- G = ( m e. NN |->
    ( ( z x. ( log ` ( ( m + 1 ) / m ) ) ) - ( log ` ( ( z / m ) + 1 ) ) ) ) @.
    @( The log-Gamma function is bounded on the region ` U `.
       (Contributed by Mario Carneiro, 9-Jul-2017.) @)
    gamcnlem @p |- ( ph -> ( _G |` U ) e. ( U -cn-> CC ) ) @=
      ? @.
  @}
$)

$( Lines 505102-505116. $)
  $(
  @( Gauss' Lemma (see ProofWiki "Gauss's Lemma (Number Theory)", 17-Jul-2021,
     ~ https://proofwiki.org/wiki/Gauss%27s_Lemma_(Number_Theory) ): Let p be
     an odd prime and a an integer which is not divisible by p.
     Let S = {a, 2a, 3a, ..., (p-1)a/2}.  Let n denote the number of elements
     of S whose least positive residue modulo p is greater than p/2.
     Then ( a | p )  = (-1)^n.  See also theorem 9.6 in [ApostolNT] p. 182.
     (Contributed by AV, 16-Jun-2021.) @)
  gausslemma @p |- ( ( ( P e. Prime /\ -. 2 || P )
                   /\ ( A e. ZZ /\ -. P || A )
                   /\ N = ( # ` { x e. ZZ | E. i e. ( 1 ... ( ( P - 1 ) / 2 ) )
                            ( x = ( i x. A ) /\ ( P / 2 ) < ( x mod P ) ) } ) )
                     -> ( A /L P ) = ( -u 1 ^ N ) ) @=
    ? @.
  $)

$( Lines 506781-506791. $)
  $(
  @( The second supplement to the law of quadratic reciprocity for arbitrary
     odd positive integers (theorem 9.10(8) in [ApostolNT] p. 188: The
     (extended) Legendre symbol (i.e the Jacobi symbol) for ` 2 ` and an odd
     positive integer is minus one to the power of the square of the odd number
     minus one divided by eight (` ( 2 /L N ) ` = -1^(((N^2)-1)/8) ).
     (Contributed by AV, 20-Jul-2021.) @)
  2lgsoddnn @p |- ( N e. NN /\ -. 2 || N )
                     -> ( 2 /L N ) = ( -u 1 ^ ( ( ( N ^ 2 ) - 1 ) / 8 ) ) ) @=
      ? @.
  $)

$( Lines 517124-517132. $)
  $(
    fermrtt.a @e |- ( ph -> A e. NN ) @.
    fermrtt.b @e |- ( ph -> B e. NN ) @.
    fermrtt.c @e |- ( ph -> C e. NN ) @.
    @( Fermat's right triangle theorem, which implies Fermat's last theorem for
       exponent 4.  (Contributed by TODO-SN, ??-???-202?.) @)
    fermrtt @p |- ( ph -> ( ( A ^ 4 ) - ( B ^ 4 ) ) =/= ( C ^ 2 ) ) @=
      ? @.
  $)

$( Lines 517163-517173. $)
$(
  @{
    flt3.a @e |- ( ph -> A e. NN ) @.
    flt3.b @e |- ( ph -> B e. NN ) @.
    flt3.c @e |- ( ph -> C e. NN ) @.
    @( Fermat's last theorem for the exponent three.  (Contributed by ??,
       ??-???-????.) @)
    flt3 @p |- ( ph -> ( ( A ^ 3 ) + ( B ^ 3 ) ) =/= ( C ^ 3 ) ) @=
      ? @.
  @}
$)

$( Lines 517352-517359. $)
$(
  @( Fermat's Last Theorem: There are no positive integers `X` , `Y` , `Z` ,
     `N` with `N > 2` such that `X^N + Y^N = Z^N`.  (Contributed by xx,
     xx-xxx-xxxx.) @)
  flt @p |- ( ( N e. ( ZZ>= ` 3 ) /\ ( X e. NN /\ Y e. NN /\ Z e. NN ) )
    -> ( ( X ^ N ) + ( Y ^ N ) ) =/= ( Z ^ N ) ) @=
    ? @.
$)

$( Lines 540302-540312. $)
$(
    @{
      rag2col.d @e |- ( ph -> D e. P ) @.
      rag2col.1 @e |- ( ph -> <" A B C "> e. ( raG ` G ) ) @.
      rag2col.2 @e |- ( ph -> <" A B D "> e. ( raG ` G ) ) @.
      @( Two right angles imply colinearity.  (Contributed by Thierry Arnoux,
         3-Mar-2020.) @)
      rag2col @p |- ( ph -> ( B e. ( C L D ) \/ C = D ) ) @=
        ? @.
    @}
$)

$( Lines 548436-548444. $)
$(
    @{
      f1otrg2d.g @e |- ( ph -> G e. TarskiG2D ) @.
      @( A bijection between bases which conserves distances and intervals
         conserves also planar geometries.  @)
      f1otrg2d @p |- ( ph -> H e. TarskiG2D ) @=
        ? @.
    @}
$)

$( Lines 548737-548851. $)
$(
    @{
      @d .+ b j k l x y @.  @d .- b i j k l m x y @.  @d .x. b i j k l m x y @.
      @d A b i j k l m n u v x y @.  @d H j k l x y @.  @d P b j k l n x y @.
      @d I b j k l m n u v x y @.  @d L b j k l x y @.
      @d S b i j k l m n u v x y @.  @d T b j l m n u v x y @.
      @d ph j l m n u v x y @.
      ttgcont.h @e |- ( ph -> H e. CVec ) @.
      ttgcont.1 @e |- ( ph -> S C_ P ) @.
      ttgcont.2 @e |- ( ph -> T C_ P ) @.
      ttgcont.3 @e |- ( ph -> A e. P ) @.
      ttgcont.4 @e |- ( ( ph /\ u e. S /\ v e. T ) -> u e. ( A I v ) ) @.
      ttgcont.5 @e |- L = sup ( { k e. ( 0 [,] 1 ) |
        E. m e. S ( m .- A ) = ( k .x. ( n .- A ) ) } , RR , < ) @.
      @( Any subcomplex module equipped with the betweenness operation fulfills
         the Axiom of Continuity (Axiom A11).  This proof indirectly refers to
         ~ sup3 , the completeness axiom for the real, which itself refers to
         ~ axsup which can be replaced by ~ dedekind , so this proof indeed
         relates to the continuity of the real line.  (Contributed by Thierry
         Arnoux, 16-May-2019.) @)
      ttgcont @p |- ( ph -> E. b e. P A. x e. S A. y e. T b e. ( x I y ) ) @=
        ( vj vl cv co wcel wral wrex c0 wceq adantr rzal adantl ralrimivw eleq1
        wa ralbidv rspcev syl2anc wne wtru adantlr cgrp cclm clmgrp syl clmlmod
        clmod cc0 c1 cicc wss ad2antrr crab clt csup 0red 1red ssrab2 a1i nfre1
        cr nfv nfcv nfrab simpr 3expb ralrimivva oveq2 eleq2d cbvral2v r19.21bi
        nfne sylib an32s sselda ttgelitv rspe rexcom sylibr reximdva0 r19.29af2
        mpbid rabn0 trud supicc sseldd syl3anc ad4antr cle wbr unitssre sselid
        cxr rexrd jca oveq1 syl21anc r19.29a pm2.61dane eqeltrid grpsubcl grpcl
        csca cfv eqid lmodvscl simprl simprr ad6antr simpl ne0i simp-4r iccgelb
        simplr 1re eqeq1d eqeq2d rexbidv supiccub breqtrrdi w3a elicc2 syl23anc
        elrab biimpar simpllr eqidd ttgcontlem1 simpld simprd ) AUDVDZBVDZCVDZR
        VEZVFZCKVGZBJVGZUDGVHZKVIAKVIVJZVPZFGVFZFUVOVFZCKVGZBJVGZUVSAUWBUVTUSVK
        UWAUWDBJUVTUWDAUWCCKVLVMVNUVRUWEUDFGUVLFVJZUVQUWDBJUWFUVPUWCCKUVLFUVOVO
        VQVQVRZVSAKVIVTZVPZWAUVSOKUWIOVDZKVFZVPUVSWAAUWKUVSUWHAUWKVPZUVSJVIAJVI
        VJZUVSUWKAUWMVPUWBUWEUVSAUWBUWMUSVKUWMUWEAUWDBJVLVMUWGVSWBUWLJVIVTZVPZF
        SUWJFTVEZLVEZHVEZGVFZUWRUVOVFZCKVGZBJVGZUVSUWOQWCVFZUWBUWQGVFZUWSUWLUXC
        UWNUWLQWDVFZUXCAUXEUWKUNVKZQWEWFVKZUWLUWBUWNAUWBUWKUSVKZVKZUWOQWHVFZSIV
        FUWPGVFZUXDUWLUXJUWNUWLUXEUXJUXFQWGWFZVKUWOWIWJWKVEZISAUXMIWLZUWKUWNUOW
        MUWOSNVDZFTVEZMVDZUWPLVEZVJZNJVHZMUXMWNZXBWOWPZUXMVAUWOUYAWIWJUWOWQZUWO
        WRUYAUXMWLZUWOUXTMUXMWSZWTUWOWAUYAVIVTZNJUWONXCNUYAVIUXTNMUXMUXSNJXANUX
        MXDXENVIXDXMUWOUXOJVFZVPUYFWAUWLUYGUYFUWNUWLUYGVPZUXTMUXMVHZUYFUYHUXSMU
        XMVHZNJVHZUYIUYHUYGUYJUYKUWLUYGXFUYHUXOFUWJRVEZVFZUYJAUYGUWKUYMAUYGVPUY
        MOKAUYMOKVGZNJAEVDZFDVDZRVEZVFZDKVGEJVGZUYNNJVGAUYREDJKAUYOJVFUYPKVFUYR
        UTXGXHZUYRUYMUXOUYQVFEDNOJKUYOUXOUYQVOUYPUWJVJZUYQUYLUXOUYPUWJFRXIZXJXK
        XNXLXLXOUYHGLMPQRTWHFUWJUXOUEUFUGUHUIUWLUXJUYGUXLVKUWLUWBUYGUXHVKUWLUWJ
        GVFZUYGAKGUWJURXPZVKUWLJGUXOAJGWLZUWKUQVKZXPXQYCUYJNJXRVSUXSMNUXMJXSXTU
        XTMUXMYDXTWBVKUWLWANJUYHYEYAYBZYFUUAZYGUWOUXCVUCUWBUXKUXGUWLVUCUWNVUDVK
        UXIGQTUWJFUGUHUUBYHSLQUUDUUEZIGQUWPUGVUIUUFUIUMUUGYHGHQFUWQUGUPUUCYHUWL
        UXBUWNUWLUWTBCJKUWLUVMJVFZUVNKVFZVPZVPZUVMFTVEZVBVDZUVNFTVELVEVJZUWTVBU
        XMVUMVUOUXMVFZVPZVUPVPZVUNVCVDZUWPLVEZVJZUWTVCUXMVUSVUTUXMVFZVPZVVBVPZF
        UWRGHILPQRVUOSVUTTUWJWDUVMUVNUEUFUGUHUIVUMUXEVUQVUPVVCVVBUWLUXEVULUXFVK
        ZYIZVUMUVMGVFVUQVUPVVCVVBVUMJGUVMUWLVUEVULVUFVKUWLVUJVUKUUHZYGZYIVUMUVN
        GVFVUQVUPVVCVVBVUMKGUVNAKGWLUWKVULURWMUWLVUJVUKUUIZYGZYIUMVVGAUXNUWKVUL
        VUQVUPVVCVVBUOUUJUPVVEUWLUWBVUMUWLVUQVUPVVCVVBUWLVULUUKZYIZUXHWFVUMVUCV
        UQVUPVVCVVBVUMUWLVUCVVLVUDWFZYIVVEUWLUWNSUXMVFVVMVUMUWNVUQVUPVVCVVBVUMV
        UJUWNVVHJUVMUULWFYIZVUHVSZVUMVUQVUPVVCVVBUUMVVEWIXBVFZSXBVFZVUTXBVFZWIV
        UTYJYKZVUTSYJYKZVUTWISWKVEVFZVVEUWLUWNVVQVVMVVOUYCVSZVVEUXMXBSYLVVPYMVV
        EUXMXBVUTYLVUSVVCVVBUUOZYMVVEWIYNVFWJYNVFVVCVVTVVEWIVWCYOVVEWJWJXBVFVVE
        UUPWTZYOVWDWIWJVUTUUNYHVVEVUTUYBSYJVVEUYAWIWJVUTVWCVWEUYDVVEUYEWTVVEUWL
        UWNUYFVVMVVOVUGVSVVEVVCUXPVVAVJZNJVHZVPVUTUYAVFVVEVVCVWGVWDVVEVUJVVBVPV
        WGVVEVUJVVBVUMVUJVUQVUPVVCVVBVVHYIVVDVVBXFZYPVWFVVBNUVMJUXOUVMVJUXPVUNV
        VAUXOUVMFTYQUUQVRWFYPUXTVWGMVUTUXMUXQVUTVJZUXSVWFNJVWIUXRVVAUXPUXQVUTUW
        PLYQUURUUSUVEXTUUTVAUVAVVQVVRVPVWBVVSVVTVWAUVBWISVUTUVCUVFUVDVURVUPVVCV
        VBUVGVWHVVEUWRUVHUVIVUMVVBVCUXMVHZVUQVUPVUMUVMUYLVFZVWJVUMAVUJUWKVWKVUM
        AUWKVVLUVJZVVHVUMAUWKVVLUVKAVUJVPZVWKOKAVWKOKVGZBJAUYSVWNBJVGUYTUYRVWKU
        VMUYQVFZEDBOJKUYOUVMUYQVOZVUAUYQUYLUVMVUBXJXKXNXLXLYRVUMGLVCPQRTWDFUWJU
        VMUEUFUGUHUIVVFVUMUWLUWBVVLUXHWFZVVNVVIXQYCWMYSVUMUVMFUVNRVEZVFZVUPVBUX
        MVHVUMAVUJVUKVWSVWLVVHVVJVWMVWSCKAVWSCKVGZBJAUYSVWTBJVGUYTUYRVWSVWOEDBC
        JKVWPUYPUVNVJUYQVWRUVMUYPUVNFRXIXJXKXNXLXLYRVUMGLVBPQRTWDFUVNUVMUEUFUGU
        HUIVVFVWQVVKVVIXQYCYSXHVKUVRUXBUDUWRGUVLUWRVJZUVQUXABJVXAUVPUWTCKUVLUWR
        UVOVOVQVQVRVSYTWBVKAWAOKUWLYEYAYSYT @.
    @}

    ttgelitv2.r @e |- R = ( Base ` ( Scalar ` H ) ) @.
    ttgelitv2.1 @e |- ( ph -> H e. CMod ) @.
    ttgelitv2.2 @e |- ( ph -> ( 0 [,] 1 ) C_ R ) @.
    ttgelitv2.3 @e |- ( ph -> 1 = ( 1r ` ( Scalar ` H ) ) ) @.
    @{
      ttgelitv2.z @e |- ( ph -> Z e. P ) @.
      @( Betweenness for a subcomplex Hilbert space augmented with betweenness.
         (Contributed by Thierry Arnoux, 25-Mar-2019.) @)
      ttgelitv2 @p |- ( ph -> ( Z e. ( X I Y )
        <-> E. k e. ( 0 [,] 1 ) ( Y .- Z ) = ( k .x. ( Y .- X ) ) ) ) @=
        ? @.
    @}

    @{
      ttgpasch.3 @e |- ( ph -> Z e. P ) @.
      ttgpasch.4 @e |- ( ph -> U e. P ) @.
      ttgpasch.5 @e |- ( ph -> V e. P ) @.
      ttgpasch.6 @e |- ( ph -> U e. ( X I Z ) ) @.
      ttgpasch.7 @e |- ( ph -> V e. ( Y I Z ) ) @.
      ttgpasch.8 @e |- E = ( ( k - ( k x. l ) ) / ( 1 - ( k x. l ) ) ) @.
      ttgpasch.9 @e |- F = ( ( l - ( k x. l ) ) / ( 1 - ( k x. l ) ) ) @.
      @( Any subcomplex vector space equipped with the betweenness operation
         fulfills the axiom of Pasch, Axiom A7 of [Schwabhauser] p. 12.
         (Contributed by Thierry Arnoux, 26-Mar-2019.) @)
      ttgpasch @p |- ( ph
        -> E. a e. P ( a e. ( U I Y ) /\ a e. ( V I X ) ) ) @=
        ? @.
    @}

    @{
      ttgsegcon.1 @e |- ( ph -> X e. P ) @.
      ttgsegcon.2 @e |- ( ph -> Y e. P ) @.
      ttgsegcon.3 @e |- ( ph -> A e. P ) @.
      ttgsegcon.4 @e |- ( ph -> B e. P ) @.
      @( Any subcomplex module equipped with the betweenness operation fulfills
         the axiom of segment construction, Axiom A4 of [Schwabhauser] p. 11.
         (Contributed by Thierry Arnoux, 26-Mar-2019.) @)
      ttgsegcon @p |- ( ph
        -> E. z e. P ( Y e. ( X I z ) /\ ( Y .- z ) = ( A .- B ) ) ) @=
        ? @.
    @}
  $)

$( Lines 548869-548878. $)
$(
  @{
    cmodtrkgb.g @e |- G = ( toTG ` W ) @.
    cmodtrkgb.f @e |- R = ( Base ` ( Scalar ` H ) ) @.
    @( Any subcomplex vector space equipped with the betweenness operation
       fulfills Tarski's geometry axioms for betweenness. @)
    cmodtrkgb @p |- ( ( W e. CVec /\ ( 0 [,] 1 ) C_ R ) -> G e. TarskiGB ) @=
      ? @.
  @}
$)

$( Lines 548887-548907. $)
$(
  @{
    @d x y B @.  @d x y K @.  @d x y L @.  @d x y ph @.
    nlmpropd.1 @e |- ( ph -> B = ( Base ` K ) ) @.
    nlmpropd.2 @e |- ( ph -> B = ( Base ` L ) ) @.
    nlmpropd.3 @e |- ( ( ph /\ ( x e. B /\ y e. B ) ) ->
      ( x ( +g ` K ) y ) = ( x ( +g ` L ) y ) ) @.
    nlmpropd.4 @e |- ( ph -> F = ( Scalar ` K ) ) @.
    nlmpropd.5 @e |- ( ph -> F = ( Scalar ` L ) ) @.
    nlmpropd.6 @e |- P = ( Base ` F ) @.
    nlmpropd.7 @e |- ( ( ph /\ ( x e. P /\ y e. B ) ) ->
      ( x ( .s ` K ) y ) = ( x ( .s ` L ) y ) ) @.
    nlmpropd.8 @e |- ( ph ->
      ( ( dist ` K ) |` ( B X. B ) ) = ( ( dist ` L ) |` ( B X. B ) ) ) @.
    nlmpropd.9 @e |- ( ph -> ( TopOpen ` K ) = ( TopOpen ` L ) ) @.
    @( Property deduction for a normed group.  (Contributed by Mario Carneiro,
       4-Oct-2015.) @)
    nlmpropd @p |- ( ph -> ( K e. NrmMod <-> L e. NrmMod ) ) @=
      ? @.
  @}
$)

$( Lines 548927-548960. $)
$(
    @( The base of the complex plane equipped with an inner product @)
    cchhlbas @p |- CC = ( Base ` C ) @=
      ? @.

    @( The scalar field of the complex plane equipped with an inner product @)
    cchhlsca @p |- ( CCfld |`s RR ) = ( Scalar ` C ) @=
      ? @.

    @( The scalar field of the complex plane equipped with an inner product @)
    cchhlds @p |- ( CCfld |`s RR ) = ( Scalar ` C ) @=
      ? @.

    @( Define the complex plane as a Hilbert space.  This is done by taking the
       field of complex numbers seen as a subring algebra over the real numbers
       ` RR ` , and augmenting it with the canonical inner product operation.
       (Contributed by Thierry Arnoux, 24-Mar-2019.) @)
    cchhl @p |- C e. CHil @=
      ? @.

    ccg.e @p |- G = ( toTG ` C ) @.

    @( The geometry structure for ` CC ` is a Tarski geometry @)
    ccgtrkg @p |- G e. TarskiG @=
      ? @.

    @( The geometry structure for ` CC ` is Euclidean @)
    ccgtrkge @p |- G e. TarskiGE @=
      ? @.

    @( The geometry structure for ` CC ` is a geometry of dimension 2 @)
    ccg2dg @p |- G e. TarskiG2D @=
      ? @.
$)

$( Lines 551012-551342. $)
  $(
  @{
    @d A i @.  @d P i @.  @d Q i @.  @d N i @.
    @( Lemma for ~ axupdim .  A condition for two points to be equidistant from
       a third. @)
    axupdimlem1 @p |- ( ( P e. ( EE ` N ) /\ Q e. ( EE ` N ) /\
       A e. ( EE ` N ) ) ->
       ( <. P , A >. Cgr <. Q , A >. <->
         sum_ i e. ( 1 ... N ) ( ( ( P ` i ) - ( Q ` i ) ) x. ( A ` i ) ) =
         ( sum_ i e. ( 1 ... N ) ( ( ( P ` i ) ^ 2 ) - ( ( Q ` i ) ^ 2 ) )
           / 2 ) ) ) @=
       ( cee cfv wcel w3a cop ccgr wbr c1 cfz co cv cmin c2 cexp csu wceq cmul
       cdiv wb brcgr 3impdir cc0 wa cc fveecn 3ad2antl1 3ad2antl2 3ad2antl3
       caddc binom2sub 3adant2 3adant1 oveq12d sqcl 3ad2ant1 2cn mulcl
       mulcl sylancr 3ad2ant2 sub4 syl22anc subcl syl2anc 3ad2ant3 pnpcan2
       syl3anc subdir oveq2d subdi mp3an1 eqtrd 3eqtr4d sumeq2dv eqeq1d cuz
       wral cn eleenn nnuz eleqtrdi syl jca ralrimiva fsumsub fsumcl subeq0
       bitrd fsummulc1 mp3an2 eqeq2d 3bitr4d eqcom bitrdi wne 2ne0 pm3.2i
       divmul mp3an3 bitr4d 3bitr3d ) BEFGZHZCXGHZAXGHZIZBAJCAJKLZMENOZDPZBGZXN
       AGZQOZRSOZDTZXMXNCGZXPQOZRSOZDTZUAZXMXOXTQOZXPUBOZDTZXMXORSOZXTRSOZQOZDT
       ZRUCOZUAZXHXJXIXLYDUDBACADEUEUFXKXMXRYBQOZDTZUGUAZXMYJRYFUBOZQOZDTZUGUAZ
       YDYMXKYOYSUGXKXMYNYRDXKXNXMHZUHZXOUIHZXTUIHZXPUIHZYNYRUAXHXIUUAUUCXJBXNE
       UJUKZXIXHUUAUUDXJCXNEUJULZXJXHUUAUUEXIAXNEUJUMZUUCUUDUUEIZYNYHRXOXPUBOZU
       BOZQOZXPRSOZUNOZYIRXTXPUBOZUBOZQOZUUMUNOZQOZYRUUIXRUUNYBUURQUUCUUEXRUUNU
       AUUDXOXPUOUPUUDUUEYBUURUAUUCXTXPUOUQURUUIUULUUQQOZYJUUKUUPQOZQOZUUSYRUUI
       YHUIHZUUKUIHZYIUIHZUUPUIHZUUTUVBUAUUCUUDUVCUUEXOUSZUTZUUIRUIHZUUJUIHZUVD
       VAUUCUUEUVJUUDXOXPVBUPZRUUJVCVDZUUDUUCUVEUUEXTUSZVEZUUIUVIUUOUIHZUVFVAUU
       DUUEUVOUUCXTXPVBUQZRUUOVCVDZYHUUKYIUUPVFVGUUIUULUIHZUUQUIHZUUMUIHZUUSUUT
       UAUUIUVCUVDUVRUVHUVLYHUUKVHVIUUIUVEUVFUVSUVNUVQYIUUPVHVIUUEUUCUVTUUDXPUS
       VJUULUUQUUMVKVLUUIYQUVAYJQUUIYQRUUJUUOQOZUBOZUVAUUIYFUWARUBXOXTXPVMVNUUI
       UVJUVOUWBUVAUAZUVKUVPUVIUVJUVOUWCVARUUJUUOVOVPVIVQVNVRVQVLVSVTXKYPXSYCQO
       ZUGUAZYDXKYOUWDUGXKEMWAGZHZXRUIHZYBUIHZUHZDXMWBYOUWDUAXKEWCUWFXHXIEWCHXJ
       BEWDUTWEWFZXKUWJDXMUUBUWHUWIUUBXQUIHZUWHUUBUUCUUEUWLUUFUUHXOXPVHVIXQUSWG
       ZUUBYAUIHZUWIUUBUUDUUEUWNUUGUUHXTXPVHVIYAUSWGZWHWIXRYBDMEWJVIVTXKXSUIHZY
       CUIHZUWEYDUDXKUWGUWHDXMWBUWPUWKXKUWHDXMUWMWIXRDMEWKVIXKUWGUWIDXMWBUWQUWK
       XKUWIDXMUWOWIYBDMEWKVIXSYCWLVIWMXKYTYLYGUAZYMXKYTRYGUBOZYKUAZUWRXKYTYKUW
       SUAZUWTXKYKXMYQDTZQOZUGUAZYKUXBUAZYTUXAXKYKUIHZUXBUIHZUXDUXEUDXKUWGYJUIH
       ZDXMWBUXFUWKXKUXHDXMUUBUVCUVEUXHUUBUUCUVCUUFUVGWGUUBUUDUVEUUGUVMWGYHYIVH
       VIZWIYJDMEWKVIZXKUWGYQUIHZDXMWBUXGUWKXKUXKDXMUUBUVIYFUIHZUXKVAUUBYEUIHZU
       UEUXLUUBUUCUUDUXMUUFUUGXOXTVHVIUUHYEXPVCVIZRYFVCVDZWIYQDMEWKVIYKUXBWLVIX
       KYSUXCUGXKUWGUXHUXKUHZDXMWBYSUXCUAUWKXKUXPDXMUUBUXHUXKUXIUXOWHWIYJYQDMEW
       JVIVTXKUWSUXBYKXKUWGUXLDXMWBZUWSUXBUAZUWKXKUXLDXMUXNWIZUWGUVIUXQUXRVAYFR
       DMEWNWOVIWPWQYKUWSWRWSXKUXFYGUIHZUWRUWTUDZUXJXKUWGUXQUXTUWKUXSYFDMEWKVIU
       XFUXTUVIRUGWTZUHUYAUVIUYBVAXAXBYKYGRXCXDVIXEYLYGWRWSXFWM @.
       @( [19-Apr-2014] @) @( [8-Jul-2013] @)
  @}

  @{
    @d J j @.  @d K j k @.  @d N j k @.  @d P j k @.
    axupdimlem2.1 @e |- Q = ( k e. ( 1 ... ( N - 1 ) ) |->
       ( j e. ( 1 ... N ) |->
         ( ( ( P ` 1 ) ` j ) - ( ( P ` ( k + 1 ) ) ` j ) ) ) ) @.
    @( Lemma for ~ axupdim .  Calculate the value of a mapping used from here
       on out. @)
    axupdimlem2 @p |- ( ( K e. ( 1 ... ( N - 1 ) ) /\ J e. ( 1 ... N ) ) ->
       ( ( Q ` K ) ` J ) =
         ( ( ( P ` 1 ) ` J ) - ( ( P ` ( K + 1 ) ) ` J ) ) ) @=
       ( c1 cmin co cfz wcel cfv cv caddc cmpt wceq eqidd oveq1 fveq2d fveq1d
       oveq2d mpteq12dv cvv ovex mptexg ax-mp fvmpt fveq2 oveq12d eqid
       sylan9eq ) FIGIJKLKZMZEIGLKZMEFBNZNECUPCOZIANZNZURFIPKZANZNZJKZQZNEUSNZE
       VBNZJKZUOEUQVEDFCUPUTURDOZIPKZANZNZJKZQVEUNBVIFRZCUPVMUPVDVNUPSVNVLVCUTJ
       VNURVKVBVNVJVAAVIFIPTUAUBUCUDHUPUEMVEUEMIGLUFCUPVDUEUGUHUIUBCEVDVHUPVEUR
       ERUTVFVCVGJUREUSUJUREVBUJUKVEULVFVGJUFUIUM @.
       @( [19-Apr-2014] @) @( [17-Jul-2013] @)
  @}

  @{
    @d N i j @.  @d N k p q @.  @d P i j @.  @d P k j p q @.  @d Q i p q @.
    axupdimlem3.1 @e |- Q = ( k e. ( 1 ... ( N - 1 ) ) |->
       ( j e. ( 1 ... N ) |->
         ( ( ( P ` 1 ) ` j ) - ( ( P ` ( k + 1 ) ) ` j ) ) ) ) @.
    @( Lemma for ~ axupdim .  Show that the translation of the ` P ` points
       results in a one-to-one function into points. @)
    axupdimlem3 @p |- ( ( N e. NN /\ P : ( 1 ... N ) -1-1-> ( EE ` N ) ) ->
       Q : ( 1 ... ( N - 1 ) ) -1-1-> ( EE ` N ) ) @=
       ( vp vq vi cn wcel c1 cfz co cee cfv wf1 wa cmin wf cv wceq wi wral
       caddc cmpt f1f adantl cuz elnnuz eluzfz1 sylbi adantr ffvelcdm syl2anc
       simplr syl fznatpl1 adantlr eqid eleesub ex fmptd simprl axupdimlem2
       sylan simprr eqeq12d cc wb syl2an ancoms fveecn simpl simpr subcan
       syl3anc bitrd ralbidva eqidd oveq1 fveq2d fveq1d oveq2d mpteq12dv
       cvv ovex mptexg ax-mp fvmpt eleesubd eqeefv 3bitr4d f1fveq syl12anc cz
       elfzelz zcn ax-1cn addcan2 mp3an3 biimpd ralrimivva jca dff13 sylibr )
       EJKZLEMNZEOPZAQZRZLELSNZMNZXIBTZGUAZBPZHUAZBPZUBZXOXQUBZUCZHXMUDGXMUDZRX
       MXIBQXKXNYBXKDXMCXHCUAZLAPZPZYCDUAZLUENZAPZPZSNZUFZXIBXKYFXMKZYKXIKZXKYL
       RZYDXIKZYHXIKZYMXKYOYLXKXHXIATZLXHKZYOXJYQXGXHXIAUGZUHXGYRXJXGELUIPKYREU
       JLEUKULZUMXHXILAUNZUOUMYNYQYGXHKZYPYNXJYQXGXJYLUPYSUQXGYLUUBXJYFEURUSXHX
       IYGAUNUOYDYHYKCEYKUTVAUOVBFVCXKYAGHXMXMXKXOXMKZXQXMKZRZRZXSXTUUFXSXOLUEN
       ZXQLUENZUBZXTUUFXSUUGAPZUUHAPZUBZUUIUUFIUAZXPPZUUMXRPZUBZIXHUDZUUMUUJPZU
       UMUUKPZUBZIXHUDZXSUULUUFUUPUUTIXHUUFUUMXHKZRZUUPUUMYDPZUURSNZUVDUUSSNZUB
       ZUUTUVCUUNUVEUUOUVFUUFUUCUVBUUNUVEUBXKUUCUUDVDZABCDUUMXOEFVEVFUUFUUDUVBU
       UOUVFUBXKUUCUUDVGZABCDUUMXQEFVEVFVHUVCUVDVIKZUURVIKZUUSVIKZUVGUUTVJUUFYO
       UVBUVJXKYOUUEXJXGYOXJYQYRYOXGYSYTUUAVKVLUMZYDUUMEVMVFUUFUUJXIKZUVBUVKUUF
       YQUUGXHKZUVNUUFXJYQXGXJUUEUPZYSUQZXKXGUUCUVOUUEXGXJVNZUUCUUDVNXOEURVKZXH
       XIUUGAUNUOZUUJUUMEVMVFUUFUUKXIKZUVBUVLUUFYQUUHXHKZUWAUVQXKXGUUDUWBUUEUVR
       UUCUUDVOXQEURVKZXHXIUUHAUNUOZUUKUUMEVMVFUVDUURUUSVPVQVRVSUUFXPXIKZXRXIKZ
       XSUUQVJUUFUUCYOUVNUWEUVHUVMUVTUUCYDUUJXPCEDXOYKCXHYEYCUUJPZSNZUFZXMBYFXO
       UBZCXHYJXHUWHUWJXHVTUWJYIUWGYESUWJYCYHUUJUWJYGUUGAYFXOLUEWAWBWCWDWEFXHWF
       KZUWIWFKLEMWGZCXHUWHWFWHWIWJWKVQUUFUUDYOUWAUWFUVIUVMUWDUUDYDUUKXRCEDXQYK
       CXHYEYCUUKPZSNZUFZXMBYFXQUBZCXHYJXHUWNUWPXHVTUWPYIUWMYESUWPYCYHUUKUWPYGU
       UHAYFXQLUEWAWBWCWDWEFUWKUWOWFKUWLCXHUWNWFWHWIWJWKVQXPXRIEWLUOUUFUVNUWAUU
       LUVAVJUVTUWDUUJUUKIEWLUOWMUUFXJUVOUWBUULUUIVJUVPUVSUWCXHXIUUGUUHAWNWOVRU
       UFXOVIKZXQVIKZUUIXTVJZUUEUWQXKUUCUWQUUDUUCXOWPKUWQXOLXLWQXOWRUQUMUHUUEUW
       RXKUUDUWRUUCUUDXQWPKUWRXQLXLWQXQWRUQUHUHUWQUWRLVIKUWSWSXOXQLWTXAUOVRXBXC
       XDGHXMXIBXEXF @.
       @( [19-Apr-2014] @) @( [17-Jul-2013] @)
  @}

  @{
    @d I a j k @.  @d N a j k @.  @d P a j k @.
    axupdimlem4.1 @e |- Q = ( k e. ( 1 ... ( N - 1 ) ) |->
       ( j e. ( 1 ... N ) |->
         ( ( ( P ` 1 ) ` j ) - ( ( P ` ( k + 1 ) ) ` j ) ) ) ) @.
    @( Lemma for ~ axupdim .  For all values of ` Q ` , there is some nonzero
       value of it. @)
    axupdimlem4 @p |- ( ( N e. NN /\ P : ( 1 ... N ) -1-1-> ( EE ` N ) /\
       I e. ( 1 ... ( N - 1 ) ) ) ->
       E. a e. ( 1 ... N ) ( ( Q ` I ) ` a ) =/= 0 ) @=
       ( cn wcel c1 cfz co cee cfv wf1 cmin w3a cv cc0 wne wrex caddc wceq
       wral wn cr clt wbr cz elfzelz peano2zd zre syl 3ad2ant3 1re a1i
       peano2re ltp1 cle elfzle1 wb leadd1 mp3an13 mpbid ltletrd ltneOLD mp3an1
       syl2anc simp2 fznatpl1 3adant2 cuz elnnuz eluzfz1 sylbi 3ad2ant1
       f1fveq syl12anc necon3bid mpbird necomd df-ne sylib wf f1f ffvelcdm
       syl2an ancoms 3adant3 3ad2ant2 eqeefv mtbid rexbii rexnal bitri sylibr
       wa axupdimlem2 3ad2antl3 eqeq1d cc fveecn sylan subeq0 bitrd rexbidva )
       FIJZKFLMZFNOZAPZEKFKQMZLMJZRZGSZEBOOZTUAZGXIUBXOKAOZOZXOEKUCMZAOZOZUAZGX
       IUBZXNXSYBUDZGXIUEZUFZYDXNXRYAUDZYFXNXRYAUAYHUFXNYAXRXNYAXRUAXTKUAZXNXTU
       GJZKXTUHUIZYIXMXHYJXKXMXTUJJYJXMEEKXLUKZULXTUMUNUOZXNKKKUCMZXTKUGJZXNUPU
       QZXNYOYNUGJYPKURUNYMXNYOKYNUHUIYPKUSUNXNKEUTUIZYNXTUTUIZXMXHYQXKEKXLVAUO
       XNEUGJZYQYRVBZXMXHYSXKXMEUJJYSYLEUMUNUOYOYSYOYTUPUPKEKVCVDUNVEVFYOYJYKYI
       UPKXTVGVHVIXNYAXRXTKXNXKXTXIJZKXIJZYAXRUDXTKUDVBXHXKXMVJXHXMUUAXKEFVKVLZ
       XHXKUUBXMXHFKVMOJUUBFVNKFVOVPZVQXIXJXTKAVRVSVTWAWBXRYAWCWDXNXRXJJZYAXJJZ
       YHYFVBXHXKUUEXMXKXHUUEXKXIXJAWEZUUBUUEXHXIXJAWFZUUDXIXJKAWGWHWIWJZXNUUGU
       UAUUFXKXHUUGXMUUHWKUUCXIXJXTAWGVIZXRYAGFWLVIWMYDYEUFZGXIUBYGYCUUKGXIXSYB
       WCWNYEGXIWOWPWQXNXQYCGXIXNXOXIJZWRZXPTXSYBUUMXPTUDXSYBQMZTUDZYEUUMXPUUNT
       XMXHUULXPUUNUDXKABCDXOEFHWSWTXAUUMXSXBJZYBXBJZUUOYEVBXNUUEUULUUPUUIXRXOF
       XCXDXNUUFUULUUQUUJYAXOFXCXDXSYBXEVIXFVTXGWA @.
       @( [19-Apr-2014] @) @( [17-Jul-2013] @)
  @}

  @{
    @d A p x y @.  @d B p x y @.  @d N p x y @.
    axupdimlem5.1 @e |- T = ( x e. ( EE ` N ) , y e. ( EE ` N ) |->
        sum_ p e. ( 1 ... N ) ( ( x ` p ) x. ( y ` p ) ) ) @.
    @( Lemma for ~ axupdim .  Calculate the value of a dot product of two
       points. @)
    axupdimlem5 @p |- ( ( A e. ( EE ` N ) /\ B e. ( EE ` N ) ) ->
      ( A T B ) = sum_ p e. ( 1 ... N ) ( ( A ` p ) x. ( B ` p ) ) ) @=
       ( cee cfv c1 cfz co cv cmul csu wceq fveq1 oveq1d sumeq2sdv oveq2d
       sumex ovmpo ) ABCDFIJZUDKFLMZGNZANZJZUFBNZJZOMZGPUEUFCJZUFDJZOMZGPEUEUL
       UJOMZGPUGCQZUEUKUOGUPUHULUJOUFUGCRSTUIDQZUEUOUNGUQUJUMULOUFUIDRUATHUEUNG
       UBUC @.
       @( [19-Apr-2014] @) @( [8-Aug-2013] @)

    @{
      @d A i @.  @d N i @.  @d p i @.
      @( Lemma for ~ axupdim .  The dot product of a point with itself is zero
         iff all coordinates of the points are zero. @)
      axupdimlem6 @p |- ( A e. ( EE ` N ) ->
       ( ( A T A ) = 0 <-> A. i e. ( 1 ... N ) ( A ` i ) = 0 ) ) @=
       ( cee cfv wcel co cc0 wceq c1 cfz cv cmul csu wral axupdimlem5 anidms
       eqeq1d cuz cr cle wbr wa wb cn eleenn nnuz eleqtrdi fveere remulcl
       msqge0 jca syl ralrimiva fsum00 syl2anc cc fveecn c2 cexp sqval sqeq0
       bitr3d ralbidva fveq2 cbvralv bitrdi bitrd ) CFIJKZCCDLZMNOFPLZGQZCJZVRR
       LZGSZMNZEQZCJZMNZEVPTZVNVOVTMVNVOVTNABCCDFGHUAUBUCVNWAVSMNZGVPTZWEVNFOUD
       JZKVSUEKZMVSUFUGZUHZGVPTWAWGUIVNFUJWHCFUKULUMVNWKGVPVNVQVPKUHZVRUEKZWKCV
       QFUNWMWIWJWMWIVRVRUOUBVRUPUQURUSVSGOFUTVAVNWGVRMNZGVPTWEVNWFWNGVPWLVRVBK
       ZWFWNUICVQFVCWOVRVDVELZMNWFWNWOWPVSMVRVFUCVRVGVHURVIWNWDGEVPVQWBNVRWCMVQ
       WBCVJUCVKVLVMVM @.
       @( [19-Apr-2014] @) @( [8-Aug-2013] @)
    @}

    @( Lemma for ~ axupdim .  The dot product of two points is a real. @)
    axupdimlem7 @p |- ( ( A e. ( EE ` N ) /\ B e. ( EE ` N ) ) ->
       ( A T B ) e. RR ) @=
       ( cee cfv wcel wa co c1 cfz cv cmul csu cr axupdimlem5 cuz wral cn
       eleenn nnuz eleqtrdi adantr fveere remulcl syl2an anandirs ralrimiva
       fsumrecl syl2anc eqeltrd ) CFIJZKZDUPKZLZCDEMNFOMZGPZCJZVADJZQMZGRZSABC
       DEFGHTUSFNUAJZKZVDSKZGUTUBVESKUQVGURUQFUCVFCFUDUEUFUGUSVHGUTUQURVAUTKZVH
       UQVILVBSKVCSKVHURVILCVAFUHDVAFUHVBVCUIUJUKULVDGNFUMUNUO @.
       @( [19-Apr-2014] @) @( [8-Aug-2013] @)
  @}

  @{
    @d A i p @.  @d A k @.  @d B i @.  @d B k p @.  @d D p y @.  @d I i @.
    @d I j k p @.  @d I x y @.  @d N i @.  @d N j k p @.  @d N x y @.
    @d P i @.  @d P j k p @.  @d Q p x y @.  @d D x @.
    axupdimlem8.1 @e |- Q = ( k e. ( 1 ... ( N - 1 ) ) |->
       ( j e. ( 1 ... N ) |->
         ( ( ( P ` 1 ) ` j ) - ( ( P ` ( k + 1 ) ) ` j ) ) ) ) @.
    axupdimlem8.2 @e |- D = ( k e. ( 1 ... N ) |->
       ( ( B ` k ) - ( A ` k ) ) ) @.
    axupdimlem8.3 @e |- T = ( x e. ( EE ` N ) , y e. ( EE ` N ) |->
        sum_ p e. ( 1 ... N ) ( ( x ` p ) x. ( y ` p ) ) ) @.
    @( Lemma for ~ axupdim .  The dot product of a ` Q ` and ` D ` is zero. @)
    axupdimlem8 @p |- ( ( ( ( N e. NN /\ P : ( 1 ... N ) -1-1-> ( EE ` N ) )
       /\ ( A e. ( EE ` N ) /\ B e. ( EE ` N ) ) ) /\
       A. i e. ( 2 ... N ) ( <. ( P ` 1 ) , A >. Cgr <. ( P ` i ) , A >. /\
           <. ( P ` 1 ) , B >. Cgr <. ( P ` i ) , B >. ) /\
       I e. ( 1 ... ( N - 1 ) ) ) -> ( ( Q ` I ) T D ) = 0 ) @=
       ( cn wcel c1 cfz co cee cfv wf1 wa cop cv ccgr wbr c2 wral cmin w3a
       cmul csu cc0 wceq caddc simp3 wf simp1lr f1f syl simp1ll cuz elnnuz
       eluzfz1 sylbi ffvelcdm syl2anc fznatpl1 cmpt eqidd oveq1 fveq2d fveq1d
       oveq2d mpteq12dv cvv ovex mptexg ax-mp fvmpt eleesubd syl3anc
       simp1rr simp1rl eleesub axupdimlem5 cexp cdiv axupdimlem2 sylan fveq2
       oveq12d adantl cc fveecn subcl subdi eqtrd sumeq2dv sylib mulcl jca
       ralrimiva fsumsub cle df-2 elfzle1 cr wb cz elfzelz zre 1re leadd1
       mp3an13 mpbid 3ad2ant3 eqbrtrid elfzle2 peano2z nnz 2z elfz mp3an2
       mpbird simp2 opeq1d breq2d anbi12d rspcv sylc simprd axupdimlem1
       simpld sqcl fsumcl halfcl subid 3eqtrd ) MRSZTMUAUBZMUCUDZFUEZUFZCUUFSZD
       UUFSZUFZUFZTFUDZCUGZIUHZFUDZCUGZUIUJZUUMDUGZUUPDUGZUIUJZUFZIUKMUAUBZULZL
       TMTUMUBZUAUBZSZUNZLGUDZEHUBZUUENUHZUVIUDZUVKEUDZUOUBZNUPZUQUVHUVIUUFSZEU
       UFSZUVJUVOURUVHUVGUUMUUFSZLTUSUBZFUDZUUFSZUVPUULUVDUVGUTZUVHUUEUUFFVAZTU
       UESZUVRUVHUUGUWCUUDUUGUUKUVDUVGVBUUEUUFFVCVDZUVHUUDUWDUUDUUGUUKUVDUVGVEZ
       UUDMTVFUDSZUWDMVGZTMVHVIVDUUEUUFTFVJVKZUVHUWCUVSUUESZUWAUWEUVHUUDUVGUWJU
       WFUWBLMVLVKZUUEUUFUVSFVJVKZUVGUUMUVTUVIJMKLJUUEJUHZUUMUDZUWMKUHZTUSUBZFU
       DZUDZUMUBZVMJUUEUWNUWMUVTUDZUMUBZVMZUVFGUWOLURZJUUEUWSUUEUXAUXCUUEVNUXCU
       WRUWTUWNUMUXCUWMUWQUVTUXCUWPUVSFUWOLTUSVOVPVQVRVSOUUEVTSUXBVTSTMUAWAJUUE
       UXAVTWBWCWDWEWFUVHUUJUUIUVQUUIUUJUUHUVDUVGWGZUUIUUJUUHUVDUVGWHZDCEKMPWIV
       KABUVIEHMNQWJVKUVHUVOUUEUVKUUMUDZUVKUVTUDZUMUBZUVKDUDZUOUBZNUPZUUEUXHUVK
       CUDZUOUBZNUPZUMUBZUUEUXFUKWKUBZUXGUKWKUBZUMUBZNUPZUKWLUBZUXTUMUBZUQUVHUV
       OUUEUXJUXMUMUBZNUPZUXOUVHUUEUVNUYBNUVHUVKUUESZUFZUVNUXHUXIUXLUMUBZUOUBZU
       YBUYEUVLUXHUVMUYFUOUVHUVGUYDUVLUXHURUWBFGJKUVKLMOWMWNUYDUVMUYFURUVHKUVKU
       WODUDZUWOCUDZUMUBUYFUUEEUWOUVKURUYHUXIUYIUXLUMUWOUVKDWOUWOUVKCWOWPPUXIUX
       LUMWAWDWQWPUYEUXHWRSZUXIWRSZUXLWRSZUYGUYBURUYEUXFWRSZUXGWRSZUYJUVHUVRUYD
       UYMUWIUUMUVKMWSWNZUVHUWAUYDUYNUWLUVTUVKMWSWNZUXFUXGWTVKZUVHUUJUYDUYKUXDD
       UVKMWSWNZUVHUUIUYDUYLUXECUVKMWSWNZUXHUXIUXLXAWFXBXCUVHUWGUXJWRSZUXMWRSZU
       FZNUUEULUYCUXOURUVHUUDUWGUWFUWHXDZUVHVUBNUUEUYEUYTVUAUYEUYJUYKUYTUYQUYRU
       XHUXIXEVKUYEUYJUYLVUAUYQUYSUXHUXLXEVKXFXGUXJUXMNTMXHVKXBUVHUXKUXTUXNUXTU
       MUVHUUSUVTDUGZUIUJZUXKUXTURZUVHUUNUVTCUGZUIUJZVUEUVHUVSUVCSZUVDVUHVUEUFZ
       UVHVUIUKUVSXIUJZUVSMXIUJZUFZUVHVUKVULUVHUKTTUSUBZUVSXIXJUVGUULVUNUVSXIUJ
       ZUVDUVGTLXIUJZVUOLTUVEXKUVGLXLSZVUPVUOXMZUVGLXNSZVUQLTUVEXOZLXPVDTXLSZVU
       QVVAVURXQXQTLTXRXSVDXTYAYBUVHUWJVULUWKUVSTMYCVDXFUVHUVSXNSZMXNSZVUIVUMXM
       ZUVGUULVVBUVDUVGVUSVVBVUTLYDVDYAUVHUUDVVCUWFMYEVDVVBUKXNSVVCVVDYFUVSUKMY
       GYHVKYIUULUVDUVGYJUVBVUJIUVSUVCUUOUVSURZUURVUHUVAVUEVVEUUQVUGUUNUIVVEUUP
       UVTCUUOUVSFWOZYKYLVVEUUTVUDUUSUIVVEUUPUVTDVVFYKYLYMYNYOZYPUVHUVRUWAUUJVU
       EVUFXMUWIUWLUXDDUUMUVTNMYQWFXTUVHVUHUXNUXTURZUVHVUHVUEVVGYRUVHUVRUWAUUIV
       UHVVHXMUWIUWLUXECUUMUVTNMYQWFXTWPUVHUXTWRSZUYAUQURUVHUXSWRSZVVIUVHUWGUXR
       WRSZNUUEULVVJVUCUVHVVKNUUEUYEUXPWRSZUXQWRSZVVKUYEUYMVVLUYOUXFYSVDUYEUYNV
       VMUYPUXGYSVDUXPUXQWTVKXGUXRNTMYTVKUXSUUAVDUXTUUBVDUUCXB @.
       @( [19-Apr-2014] @) @( [17-Jul-2013] @)
  @}

  @{
    @d A i @.  @d A k @.  @d B i @.  @d B k @.  @d D i @.  @d D p @.  @d D x @.
    @d D y @.  @d i k @.  @d i p @.  @d N i @.  @d N k @.  @d N p @.  @d N x @.
    @d N y @.  @d p x @.  @d p y @.  @d x y @.
    axupdimlem9.1 @e |- D = ( k e. ( 1 ... N ) |->
       ( ( B ` k ) - ( A ` k ) ) ) @.
    axupdimlem9.2 @e |- T = ( x e. ( EE ` N ) , y e. ( EE ` N ) |->
        sum_ p e. ( 1 ... N ) ( ( x ` p ) x. ( y ` p ) ) ) @.
    @( Lemma for ~ axupdim .  The dot product of ` D ` with itself is nonzero
       iff ` A ` and ` B ` are distinct. @)
    axupdimlem9 @p |- ( ( A e. ( EE ` N ) /\ B e. ( EE ` N ) ) ->
       ( ( D T D ) = 0 <-> A = B ) ) @=
       ( vi cee cfv wcel wa cv cc0 wceq c1 cfz co wral cmin wb fveq2 oveq12d
       ovex fvmpt eqeq1d adantl cc fveecn subeq0 syl2an ancoms anandirs eqcom
       bitrdi bitrd ralbidva eleesub axupdimlem6 syl eqeefv 3bitr4d ) CHMNZOZDV
       GOZPZLQZENZRSZLTHUAUBZUCZVKCNZVKDNZSZLVNUCEEFUBRSZCDSVJVMVRLVNVJVKVNOZPZ
       VMVQVPUDUBZRSZVRVTVMWCUEVJVTVLWBRGVKGQZDNZWDCNZUDUBWBVNEWDVKSWEVQWFVPUDW
       DVKDUFWDVKCUFUGJVQVPUDUHUIUJUKWAWCVQVPSZVRVHVIVTWCWGUEZVIVTPZVHVTPZWHWIV
       QULOVPULOWHWJDVKHUMCVKHUMVQVPUNUOUPUQVQVPURUSUTVAVJEVGOZVSVOUEVIVHWKDCEG
       HJVBUPABEFLHIKVCVDCDLHVEVF @.
       @( [19-Apr-2014] @) @( [11-Aug-2013] @)
  @}

  @{
    @d a p @.  @d I a j k @.  @d I p @.  @d I x y @.  @d N a j k @.  @d N p @.
    @d N x y @.  @d P a j k @.  @d p x y @.  @d Q a p @.  @d Q x y @.
    axupdimlem10.1 @e |- Q = ( k e. ( 1 ... ( N - 1 ) ) |->
       ( j e. ( 1 ... N ) |->
         ( ( ( P ` 1 ) ` j ) - ( ( P ` ( k + 1 ) ) ` j ) ) ) ) @.
    axupdimlem10.2 @e |- T = ( x e. ( EE ` N ) , y e. ( EE ` N ) |->
        sum_ p e. ( 1 ... N ) ( ( x ` p ) x. ( y ` p ) ) ) @.
    @( Lemma for ~ axupdim .  The dot product of a ` Q ` with itself is
       nonzero. @)
    axupdimlem10 @p |- ( ( N e. NN /\ P : ( 1 ... N ) -1-1-> ( EE ` N ) /\
       I e. ( 1 ... ( N - 1 ) ) ) -> ( ( Q ` I ) T ( Q ` I ) ) =/= 0 ) @=
       ( va cn wcel c1 cfz co cee cfv wf1 cmin w3a cc0 wceq wn wne cv wral
       wrex axupdimlem4 df-ne rexbii rexnal bitri sylib wb wa wf axupdimlem3
       f1f syl ffvelcdm sylan 3impa axupdimlem6 mtbird sylibr )
       INOZPIQRZISTZCUA
       ZHPIPUBRQRZOZUCZHDTZVPERZUDUEZUFVQUDUGVOVRMUHVPTZUDUEZMVJUIZVOVSUDUGZMVJ
       UJZWAUFZCDFGHIMKUKWCVTUFZMVJUJWDWBWEMVJVSUDULUMVTMVJUNUOUPVOVPVKOZVRWAUQ
       VIVLVNWFVIVLURZVMVKDUSZVNWFWGVMVKDUAWHCDFGIKUTVMVKDVAVBVMVKHDVCVDVEABVPE
       MIJLVFVBVGVQUDULVH @.
       @( [19-Apr-2014] @) @( [12-Aug-2013] @)
  @}

  @{
    @d A i j @.  @d B i j @.  @d C i j @.
    @( The upper dimension axiom for one-dimensional geometry.  In a
       one-dimensional space, all points are colinear.  Derived from remarks in
       _Tarski's System of Geometry_, Alfred Tarski and Steven Givant,
       Bulletin of Symbolic Logic, Volume 5, Number 2 (1999), 175-214.  Note
       the similarity to ~ axlowdim2 .  (Contributed by Scott Fenton,
       3-Jul-2013). @)
    axupdim1 @p |- ( ( A e. ( EE ` 1 ) /\ B e. ( EE ` 1 ) /\ C e. ( EE ` 1 ) )
       -> ( A Btwn <. B , C >. \/ B Btwn <. C , A >. \/
            C Btwn <. A , B >. ) ) @=
       ( vi vj c1 cee cfv wcel w3a cop cbtwn wbr w3o cv cmin co cmul wceq cfz
       wral csn cz 1z fzsn ax-mp eleq2i velsn bitri wa fveq2 oveq12d
       oveqan12d oveqan12rd eqtr4d syl2anb rgen2a colinearalg mpbiri ) AFGHZI
       BUTICUTIJABCKLMBCAKLMCABKLMNDOZBHZVAAHZPQZEOZCHZVEAHZPQZRQZVEBHZVGPQZVAC
       HZVCPQZRQZSZEFFTQZUADVPUAVODEVPVAVPIZVAFSZVEFSZVOVEVPIZVQVAFUBZIVRVPWAVA
       FUCIVPWASUDFUEUFZUGDFUHUIVTVEWAIVSVPWAVEWBUGEFUHUIVRVSUJVIFBHZFAHZPQZFCH
       ZWDPQZRQVNVRVSVDWEVHWGRVRVBWCVCWDPVAFBUKVAFAUKZULVSVFWFVGWDPVEFCUKVEFAUK
       ZULUMVSVRVKWEVMWGRVSVJWCVGWDPVEFBUKWIULVRVLWFVCWDPVAFCUKWHULUNUOUPUQABCD
       EFURUS @.
       @( [19-Apr-2014] @) @( [3-Jul-2013] @)
  @}

  @{
    @d N a b c p i @.  @d A a b c p i @.  @d B a b c p i @.  @d C a b c p i @.
    @d P i p @.
    @( The general upper dimension axiom for Euclidean geometry.  Given ` N `
       distinct points, the locus of all points equidistant from them forms a
       line in ` N ` dimensional geometry.  Derived from remarks in _Tarski's
       System of Geometry_, Alfred Tarski and Steven Givant, Bulletin of
       Symbolic Logic, Volume 5, Number 2 (1999), 175-214.  Note the similarity
       to ~ axlowdim . @)
    axupdim @p |- ( ( N e. ( ZZ>= ` 2 ) /\
      ( P : ( 1 ... N ) -1-1-> ( EE ` N ) /\ A e. ( EE ` N ) ) /\
      ( B e. ( EE ` N ) /\ C e. ( EE ` N ) ) ) ->
      ( A. i e. ( 2 ... N ) ( <. ( P ` 1 ) , A >. Cgr <. ( P ` i ) , A >. /\
           <. ( P ` 1 ) , B >. Cgr <. ( P ` i ) , B >. /\
           <. ( P ` 1 ) , C >. Cgr <. ( P ` i ) , C >. ) ->
        ( A Btwn <. B , C >. \/ B Btwn <. C , A >. \/
          C Btwn <. A , B >. ) ) ) @= ? @.
      @( [19-Apr-2014] @) @( [12-Jul-2013] @)
  @}
  $)

$( Lines 683449-683458. $)
$(
    @( Alternate definition of the set of Hermitian (self-adjoint) operators on
       a normed complex vector space (normally a Hilbert space). @)
    dfhm2 @p |- HmOp = { <. u , o >. | ( u e. NrmCVec /\ o = { t | ( t :
  ( BaseSet ` u ) --> ( BaseSet ` u ) /\ A. x e. ( BaseSet ` u ) A. y e.
  ( BaseSet ` u ) ( x ( .iOLD ` u ) ( t ` y ) ) = ( ( t ` x ) ( .iOLD ` u ) y )
       ) } ) } @=
      (  ) ? @.
      @( [ ?] @) @( [8-Feb-2008] @)
$)

$( Lines 697553-697559. $)
    $(
    @( Reversal of subtraction remains a member of a subspace of a Hilbert
       space. @)
    shsubrclt @p |- ( H e. SH -> ( ( A e. ~H /\ B e. ~H ) ->
                    ( ( A -h B ) e. H <-> ( B -h A ) e. H ) ) ) @=
?@.
    $)

$( Lines 703809-703819. $)
$(
    @( Distributive law for Hilbert space operators. @)
    hosdi @p |- ( A e. CC ->
                 ( A .op ( S +op T ) ) = ( ( A .op S ) +op ( A .op T ) ) ) @=
?@.

    @( Distributive law for Hilbert space operators. @)
    hoddii @p |- ( A e. CC ->
                 ( A .op ( S -op T ) ) = ( ( A .op S ) -op ( A .op T ) ) ) @=
?@.
$)

$( Lines 708432-708481. $)
$(
  @{
    opsqrlem8.1 @e |- T e. HrmOp @.
    opsqrlem8.2 @e |- 0hop <_op T @.
    opsqrlem8.3 @e |- T <_op Iop @.
    @( Lemma for ~ opsqri . @)
    opsqrlem8 @p |- E. u e. HrmOp ( 0hop <_op u /\
                    ( u o. u ) = T ) @=
      (  ) ? @.
      @( [ ?] @) @( [17-Aug-2006] @)
  @}

  @{
    @d u T @.
    @( Lemma for ~ opsqri . @)
    opsqrlem9 @p |- ( ( T e. HrmOp /\ 0hop <_op T /\ T <_op Iop ) ->
                 E. u e. HrmOp ( 0hop <_op u /\ ( u o. u ) = T ) ) @=
      ( cho wcel ch0o cleo wbr chio w3a cv ccom wceq wa wrex cif eqeq2 anbi2d
      rexbidv eleq1 breq2 breq1 3anbi123d 0hmop 0leop idleop 3pm3.2i elimhyp
      simp1i simp2i simp3i opsqrlem8 dedth ) BCDZEBFGZBHFGZIZEAJZFGZUQUQKZBL
      ZMZACNURUSUPBEOZLZMZACNBEBVBLZVAVDACVEUTVCURBVBUSPQRAVBVBCDZEVBFGZVBHFGZU
      PVFVGVHIECDZEEFGZEHFGZIBEVEUMVFUNVGUOVHBVBCSBVBEFTBVBHFUAUBEVBLVIVFVJVGVK
      VHEVBCSEVBEFTEVBHFUAUBVIVJVKUCUDUEUFUGZUHVFVGVHVLUIVFVGVHVLUJUKUL @.
      @( [ ?] @) @( [8-Aug-2006] @)
  @}

  @{
    @d u v T @.
    opsqr.1 @e |- T e. HrmOp @.
    opsqr.2 @e |- ( normop ` T ) e. RR @.
    opsqr.3 @e |- 0hop <_op T @.
    @( Square root lemma. @)
    opsqri @p |- E. u e. HrmOp ( 0hop <_op u /\
                    ( u o. u ) = T ) @=
      ( vv ch0o wceq cv cleo wbr ccom wa cho wrex eqid eqeq2 anbi2d rexbidv
      wne c1 cnop cfv cdiv co chot wcel chio opsqrlem9 cr cc0 clo hmoplin
      ax-mp nmlnop0iHIL biimpi necon3i rerecclzi syl hmopm mpan2 cle leopmuli
  mpanr2 mpanl2 clt wi 0re ltle mpan nmlnopgt0i recgt0i sylbi sylcOLD sylancOLD
    nmopleid mp3an12 syl3ancOLD opsqrlem1 adantl 0hmop 0leop ho0f ho0coi pm3.2i
      breq2 coeq1 coeq2 eqtrd eqeq1d anbi12d rspcev mp2an a1i pm2.61ne ) GGHZG
      AIZJKZWQWQLZBHZMZANOZGPWPXBWRWSGHZMZANOZBGBGHZXAXDANXFWTXCWRBGWSQRSBGTZXB
      WPAFUABUBUCZUDUEZBUFUEZBCDEXJPXJNUGZGXJJKZXJUHJKZGFIZJKXNXNLXJHMFNOXGFXJU
      IXGXIUJUGZXKXGXHUKTXOXHUKBGXHUKHXFBBNUGZBULUGCBUMUNZUOUPUQXHDURUSZXOXPXKC
      XIBUTVAUSXOUKXIVBKZXLXGXOXPXSXLCXOXPMXSGBJKXLEXIBVCVDVEXRXOUKXIVFKZXSXGUK
      UJUGXOXTXSVGVHUKXIVIVJXRXGUKXHVFKXTBXQVKXHDVLVMVNVOXPXHUJUGXGXMCDBVPVQVRV
      SVTXEWPGNUGGGJKZGGLZGHZMZXEWAYAYCWBGWCWDWEXDYDAGNWQGHZWRYAXCYCWQGGJWFYEWS
      YBGYEWSGWQLYBWQGWQWGWQGGWHWIWJWKWLWMWNWOUN @.
      @( [ ?] @) @( [8-Aug-2006] @)
  @}
$)

$( Lines 717589-717604. $)
$(
  @{
    @( Restricted existential quantification for ordered pair abstract builders
       moving one condition outside of the abstract builder. @)
    reuopan @p |- ( E! p e. { <. x , y >. | ( ( x e. A /\ y e. B ) /\ ph ) } ps
      <-> E! p e. { <. x , y >. | ( x e. A /\ y e. B ) } ( ph /\ ps ) ) @=
      ? @.

    @( Restricted existential quantification for ordered pair abstract builders
       @)
    reuopab @p |- ( E! p e. { <. x , y >. | ( x e. A /\ y e. B ) } ph
      <-> ( E! x e. A E! y e. B ( p = <. x , y >. /\ ph )
         /\ A. x e. A E* y e. B ( p = <. x , y >. /\ ph ) ) ) @=
      ? @.
  @}
$)

$( Lines 719336-719344. $)
$(
  @{
    f1iniseg.g @e |- G = ( x e. B |-> ( `' F " { x } ) ) @.
    @( The initial segment, i.e. the preimage of singleton, is injective.
       (Contributed by Thierry Arnoux, 27-Jan-2020.) @)
    f1iniseg @p |- ( F : A --> B -> G : B -1-1-> ~P A ) @=
      ? @.
  @}
$)

$( Lines 719633-719643. $)
$(
  @{
    acrnmpt.0 @e |- ( ph -> A e. V ) @.
    acrnmpt.1 @e |- ( ( ph /\ j e. A ) -> B e. W ) @.
    acrnmpt.2 @e |- C = ran ( j e. A |-> B ) @.
    @( Axiom of choice for the range of a mapping to function.  (Contributed by
       Thierry Arnoux, 26-Jul-2020.) @)
    acrnmpt @p |- ( ph -> E. f ( f : C -1-1-onto-> ran f /\ ran f C_ A ) ) @=
      ? @.
  @}
$)

$( Lines 720595-720607. $)
$(
  @{
    coswap.1 @e |- ( ( x = ( 1st ` p ) /\ y = ( 2nd ` p ) )
                     -> ( ps <-> ch ) ) @.
    coswap.2 @e |- ( ( x = ( 2nd ` p ) /\ y = ( 1st ` p ) )
                     -> ( ps <-> th ) ) @.
    coswap.3 @e |- ( ( ph /\ p e. A ) -> ch ) @.
    @( A scheme that can be used for swapping ` 1st ` and ` 2nd ` arguments
       in a proof. @)
    coswap @p |- ( ( ph /\ p e. `' A ) -> th ) @=
      ? @.
  @}
$)

$( Lines 721419-721446. $)
$(
  @{
    supxrge0ub.a @e |- ( ph -> A C_ ( 0 [,] +oo ) ) @.
    supxrge0ub.b @e |- ( ph -> B e. A ) @.
    @( A member of a set of nonnegative extended reals is less than or equal to
       the set's supremum.  (Contributed by Thierry Arnoux, 29-Jul-2020.) @)
    supxrge0ub @p |- ( ph -> B <_ sup ( A , ( 0 [,] +oo ) , < ) ) @=
      ? @.
  @}

  @{
    supxrge0lub.a @e |- ( ph -> A C_ ( 0 [,] +oo ) ) @.
    supxrge0lub.b @e |- ( ph -> B e. ( 0 [,] +oo ) ) @.
    @( The supremum of a set of nonnegative extended reals is less than or
       equal to an upper bound.  (Contributed by Thierry Arnoux,
       29-Jul-2020.) @)
    supxrge0lub @p |- ( ph ->
                 ( B < sup ( A , ( 0 [,] +oo ) , < ) <-> E. x e. A B < x ) ) @=
      ? @.

    @( The supremum of a set of nonnegative extended reals is less than or
       equal to an upper bound.  (Contributed by Thierry Arnoux,
       29-Jul-2020.) @)
    supxrge0leub @p |- ( ph ->
               ( sup ( A , ( 0 [,] +oo ) , < ) <_ B <-> A. x e. A x <_ B ) ) @=
      ? @.
  @}
$)

$( Lines 722872-722882. $)
  $( TODO: Work out conversions and demos. E.G.,

     dpval.1 $e |- A e. NN0 $.
     dpval.2 $e |- B e. QQ $.
     dpval $p |- ( A . B ) = _ A B $.

     dpcl $p |- ( A . B ) e. QQ $.

     dpfracp1.1 $e |- ( ; A B . C ) = ( D / E ) $.
     dpfracp1 $p |- ( A . _ B C ) = ( D / ; E 0 ) $.
  $)

$( Lines 723428-723431. $)
  $( A positive real number divided by plus infinity is zero.
  The definition of /e needs to be extended to prove such a theorem.
  xdivrppnf @p |- ( A e. RR+ -> ( A /e +oo ) = 0 ) @=
    ? $)

$( Lines 723472-723482. $)
$(
  @{
    xltmul1d.1 @e |- ( ph -> A e. RR ) $@
    xltmul1d.2 @e |- ( ph -> B e. RR* ) $@
    xltmul1d.3 @e |- ( ph -> C e. ( 0 [,] +oo ) ) $@
    @( 'Less than' relationship between division and multiplication.
       (Contributed by Mario Carneiro, 28-May-2016.) @)
    xltdivmul2d @p |- ( ph -> ( ( A /e C ) < B <-> A < ( B *e C ) ) ) @=
      ? @.
  @}
$)

$( Lines 728887-728925. $)
$(
    @( Only zero has a sign equal to ` 0 ` . @)
    sgns0 @p |- ( R e. V -> ( X e. ( `' S " { 0 } ) <-> X = .0. ) ) @=
      ? @.

    @( The (strictly) positive cone. @)
    sgnsp @p |- ( R e. V ->
      ( X e. ( `' S " { 1 } ) <-> ( X e. B /\ .0. .< X ) ) ) @=
      ? @.

    @( The (strictly) negative cone. @)
    sgnsn @p |- ( R e. V ->
      ( X e. ( `' S " { -u 1 } ) <-> ( X e. B /\ X .< .0. ) ) ) @=
      ? @.

    @{
      @d x .0. @.  @d x .< @.  @d x B @.
      sgnsmulpp.2 @e |- R e. oRing @.
      sgnsmulpp.3 @e |- ( ph -> X e. ( `' S " { 1 } ) ) @.
      sgnsmulpp.4 @e |- ( ph -> Y e. ( `' S " { 1 } ) ) @.
      @( In an ordered ring, the product of two positive elements is positive.
         (Contributed by Thierry Arnoux, 9-Sep-2018.) @)
      sgnsmulpp @p |- ( ph -> ( X .x. Y ) e. ( `' S " { 1 } ) ) @=
        ( c1 wcel wb ccnv csn cima wa co cfv wceq wbr cofld corng cfield isofld
        simprbi mp1i cdr simplbi ccrg isfld mp2b a1i cneg cc0 ctp wf wfn signsf
        simpl ffn elpreima sylib simpld simpr elsni syl signsvp mpbid orngmullt
        simprd crg orngring ringcl syl3anc mpbird fvex elsn sylibr baib )
        HDUARU
        BZUCZSZIWISZUDZHIFUEZWISZWMDUFZWHSZWLWORUGZWPWLWQJWMEUHZWLBCEFHIJLMPOCU
        ISZCUJSZWLKWSCUKSZWTCULZUMUNZCUOSZWLWSXAXDKWSXAWTXBUPXAXDCUQSCURUPUSUTW
        LHBSZHDUFZWHSZWLWJXEXGUDZWJWKVGBRVAVBRVCZDVDZDBVEZWJXHTABCDEFGJKLMNOPQV
        FZBXIDVHZBHWHDVIUSVJZVKZWLIBSZIDUFZWHSZWLWKXPXRUDZWJWKVLXJXKWKXSTXLXMBI
        WHDVIUSVJZVKZWLXFRUGZJHEUHZWLXGYBWLXEXGXNVRXFRVMVNWLXEYBYCTXOABCDEFGHJK
        LMNOPQVOVNVPWLXQRUGZJIEUHZWLXRYDWLXPXRXTVRXQRVMVNWLXPYDYETYAABCDEFGIJKL
        MNOPQVOVNVPVQWLWMBSZWQWRTWLCVSSZXEXPYFWLWTYGXCCVTVNXOYABCFHILMWAWBZABCD
        EFGWMJKLMNOPQVOVNWCWORWMDWDWEWFWLYFWNWPTYHWNYFWPXJXKWNYFWPUDTXLXMBWMWHD
        VIUSWGVNWC @.
    @}
$)

$( Lines 734575-734588. $)
$(
  @{
    rhmdvr.u @e |- U = ( Unit ` R ) @.
    rhmdvr.x @e |- X = ( Base ` R ) @.
    rhmdvr.m @e |- ./ = ( /r ` R ) @.
    rhmdvr.d @e |- .|| = ( ||r ` R ) @.
    rhmdvr.n @e |- D = ( /r ` S ) @.
    @( A ring homomorphism preserves ring division.  (Contributed  by Thierry
       Arnoux, 22-Oct-2017.) @)
    rhmdvr @p |- ( ( F e. ( R RingHom S ) /\ A e. X /\ B .|| A ) ->
      ( F ` ( A ./ B ) ) = ( ( F ` A ) D ( F ` B ) ) ) @=
      ? @.
  @}
$)

$( Lines 734919-734928. $)
$(
  @{
    rhmuntghm.1 @e |- G = ( ( mulGrp ` R ) |`s ( Unit ` R ) ) @.
    rhmuntghm.2 @e |- H = ( ( mulGrp ` S ) |`s ( Unit ` S ) ) @.
    @( A ring homomorphism induces a group homomorphism on the group units
       @)
    rhmuntghm @p |- ( F e. ( R RingHom S ) -> ( F |` G ) e. ( G GrpHom H ) ) @=
      ? @.
  @}
$)

$( Lines 734955-734965. $)
$(
  @{
    hrmf1.a @e |- A = ( Base ` R ) @.
    hrmf1.b @e |- B = ( Base ` S ) @.
    @( If ` R ` is a field and ` S ` is a nonzero ring then a ring
       homomorphism between ` R ` and ` S ` is injective. @)
    hrmf1 @p |- ( ( F e. ( R RingHom S ) /\ R e. Field /\ S e. NzRing ) ->
      F : A -1-1-> B ) @=
      ? @.
  @}
$)

$( Lines 759468-759489. $)
$(
  ${
    m3det.n @e |- N = ( 1 ... 3 ) @.
    m3det.d @e |- D = ( N maDet R ) @.
    m3det.a @e |- A = ( N Mat R ) @.
    m3det.b @e |- B = ( Base ` A ) @.
    m3det.p @e |- .+ = ( +g ` R ) @.
    m3det.m @e |- .- = ( -g ` R ) @.
    m3det.t @e |- .x. = ( .r ` R ) @.
    @( Rule of Sarrus.  Expanded formula for the computation of the determinent
       of 3x3-matrices.  (Contributed by Thierry Arnoux, 16-Aug-2020.) @)
    m3det @p |- ( ( R e. CRing /\ M e. B ) -> ( D ` M ) = ( (
          ( ( ( ( 1 M 1 ) .x. ( 2 M 2 ) ) .x. ( 3 M 3 ) )
         .- ( ( ( 1 M 1 ) .x. ( 2 M 3 ) ) .x. ( 3 M 2 ) ) )
       .+ ( ( ( ( 1 M 2 ) .x. ( 2 M 3 ) ) .x. ( 3 M 1 ) )
         .- ( ( ( 1 M 2 ) .x. ( 2 M 1 ) ) .x. ( 3 M 3 ) ) ) )
       .+ ( ( ( ( 1 M 3 ) .x. ( 2 M 1 ) ) .x. ( 3 M 2 ) )
         .- ( ( ( 1 M 3 ) .x. ( 2 M 2 ) ) .x. ( 3 M 1 ) ) )
       ) ) @=
      ? @.
  @}
$)

$( Lines 759572-759596. $)
$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Regular spaces
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

$(
  @{
    regclnei.1 @e |- X = U. J @.
    regclnei.2 @e |- B = ( ( Clsd ` J ) i^i ( ( nei ` J ) ` { A } ) ) @.
    @( For a regular space ` J ` , the set of closed neighborhoods of any point
       ` X ` is a filter base which generates the filter of neighborhoods of
       ` X ` . Condition O_III of [BourbakiTop1] p.  I.56. @)
    regclnei @p |- ( ( J e. Reg /\ A e. X ) ->
      ( B e. ( fBas ` X ) /\ ( X filGen B ) = ( ( nei ` J ) ` { A } ) ) ) @=
      ? @.

    @( Given any point ` A ` and neighborhood ` N ` of ` A ` , there is a
       closed neighborhood ` E ` of ` A `` that is a subset of  ` N ` .
       Same as ~ regsep ??? @)
    regclnei $p |- ( ( J e. Reg /\ A e. X /\ N e. ( ( nei ` J ) ` { A } ) )
      -> E. E e. ( ( Clsd ` J ) i^i ( ( nei ` J ) ` { A } ) ) E C_ N ) @=
      ? @.
  @}
$)

$( Lines 760134-760146. $)
$(
  @{
    @( Every paracompact Hausdorff space is regular.  (Contributed by Thierry
       Arnoux, 30-Jan-2020.) @)
    pcmpreg @p |- ( ( J e. Paracomp /\ J e. Haus ) -> J e. Reg ) @=
      ? @.

    @( Every paracompact Hausdorff space is normal.  Dieudonn&eacute;'s
       theorem.  (Contributed by Thierry Arnoux, 9-Jan-2020.) @)
    pcmpnrm @p |- ( ( J e. Paracomp /\ J e. Haus ) -> J e. Nrm ) @=
      ? @.
  @}
$)

$( Lines 760148-760166. $)
$(
  @{
    metpcmp.1 @e |- J = ( MetOpen ` D ) @.
    @( Stone's Theorem : Every metric space is normal.  There is a 'short'
       proof in https://www.ams.org/journals/proc/
       1969-020-02/S0002-9939-1969-0236876-3/S0002-9939-1969-0236876-3.pdf
       (Contributed by Thierry Arnoux, 9-Jan-2020.) @)
    metpcmp @p |- ( D e. ( *Met ` X ) -> J e. Paracomp ) @=
      ? @.
  @}

  @{
    @( Every locally compact Hausdorff second-countable space is paracompact.
       (Contributed by Thierry Arnoux, 7-Jan-2020.) @)
    2ndcpcmp @p |- ( ( J e. N-Locally Comp /\ J e. Haus /\ J e. 2ndc )
      -> J e. Paracomp ) @=
      ? @.
  @}
$)

$( Lines 761567-761593. $)
$(
    @{
      ordtconnlem2.c @e |- ( ph -> K e. CUnifSp ) @.
      ordtconnlem2.1 @e |- ( ph -> A C_ B ) @.
      ordtconnlem2.2 @e |- ( ph -> U e. J ) @.
      ordtconnlem2.3 @e |- ( ph -> V e. J ) @.
      ordtconnlem2.4 @e |- ( ph -> A. x e. A A. y e. A A. r e. B
                                      ( ( x .<_ r /\ r .<_ y ) -> r e. A ) ) @.
      ordtconnlem2.5 @e |- ( ph -> E e. ( U i^i A ) ) @.
      ordtconnlem2.6 @e |- ( ph -> F e. ( V i^i A ) ) @.
      ordtconnlem2.7 @e |- ( ph -> ( U i^i V ) C_ ( B \ A ) ) @.
      ordtconnlem2.8 @e |- ( ph -> E .<_ F ) @.
      ordtconnlem2.9 @e |-
           S = sup ( ( U i^i { z e. B | ( E .<_ z /\ z .<_ F ) } ) , B , < ) @.
      @( Lemma for ~ ordtconn .  See also ~ reconnlem2 .  (Contributed by
         Thierry Arnoux, 15-Sep-2018.) @)
      ordtconnlem2 @p |- ( ph -> -. A C_ ( U u. V ) ) @=
        ? @.
    @}

    @( Connectedness in the order topology of a complete uniform totally
       ordered space.  @)
    ordtconn @p |- ( ( K e. Toset /\ K e. CUnifSp /\ A C_ B )
      -> ( ( J |`t A ) e. Conn <->
      A. x e. A A. y e. A A. r e. B ( ( x .<_ r /\ r .<_ y ) -> r e. A ) ) ) @=
      ? @.
$)

$( Lines 762861-762883. $)
$(
    @( Necessary condition for the ` RRHom ` homomorphism to have values.
       @)
    rrhlim @p |- ( ( R e. RRExt /\ X e. RR ) -> ( ( K fLimf
      ( ( ( nei ` J ) ` { X } ) |`t QQ ) ) ` ( QQHom ` R ) ) =/= (/) ) @=
      ? @.
    @d A x @.  @d J x @.  @d K x @.  @d R x @.
    rrhfvale.h @e |- H = ( RRHom ` R ) @.
    @( Value of the canonical embedding of ` RR ` into ` R ` at a given point
       ` A ` .  (Contributed by Thierry Arnoux, 8-Sep-2018.) @)
    rrhfvale @p |- ( ( R e. RRExt /\ A e. RR ) -> ( H ` A ) =
     U. ( ( K fLimf ( ( ( nei ` J ) ` { A } ) |`t QQ ) ) ` ( QQHom ` R ) ) ) @=
      ( vx crrext wcel cr cfv co cq cuni wceq eqid a1i ccl cqqh ccnext csn cnei
      wa crest cflf crrh rrhval adantr eqtrid fveq1d cioo crn ctg unieqi eqtr4i
      uniretop ctop retop eqeltri rrexthaus cbs cdr cchr rrextdrg rrextchr cdvr
      wf czrh qqhf syl2anc ctps wb rrexttps tpsuni feq3 3syl mpbid qssre fveq2i
      cc0 wss fveq1i qdensere eqtri cv rrhlim cnextfvval eqtrd ) BJKZALKZUEZACM
      ABUAMZDEUBNMZMWNEAUCDUDMMOUFNUGNMPWMACWOWMCBUHMZWOHWKWPWOQWLBDEJFGUIUJUKU
      LWKIOEPZLWNDEALUMUNUOMZPDPURDWRFUPUQWQRDUSKWKDWRUSFUTVASBEGVBWKOBVCMZWNVI
      ZOWQWNVIZWKBVDKBVEMWBQWTBVFBVGWSBVHMZBBVJMZWSRZXBRXCRVKVLWKBVMKWSWQQWTXAV
      NBVOWSEBXDGVPWSWQOWNVQVRVSOLWCWKVTSODTMZMZLQWKXFOWRTMZMLOXEXGDWRTFWAWDWEW
      FSBDEIWGFGWHWIWJ @.
$)

$( Lines 762900-762906. $)
$(
  @( The canonical homomorphism from the real numbers to any complete field is
     a monoid homomorphism. @)
  rrhmhm @p |- ( R e. RRExt
    -> ( RRHom ` R ) e. ( ( CCfld |`s RR ) MndHom R ) ) @=
    ? @.
$)

$( Lines 762916-762923. $)
$(
      rrhrhm.3 @e |- ( ph -> R e. CUnifSp ) @.
      rrhrhm.1 @e |- W = ( CCfld |`s RR ) @.
      @( The ` RRHom ` homomorphism is a ring homomorphism if the target
         structure is a complete field.  @)
      rrhrhm @p |- ( ph -> ( RRHom ` R ) e. ( W RingHom R ) ) @=
        ? @.
$)

$( Lines 763107-763122. $)
$(
  @( The real line is a manifold of dimension 1.  (Contributed by Thierry
     Arnoux, 4-Jan-2020.) @)
    remntop @p |- ( TopOpen ` RRfld ) e. ( ManTop " { 1 } ) @=
      ? @.

  @{
    circmntop.f @e |- F = ( x e. RR |-> ( exp ` ( _i x. x ) ) ) @.
    circmntop.c @e |- C = ( `' abs " { 1 } ) @.
    circmntop.w @e |- W = ( ( F "s RRfld ) |`s C ) @.
    @( The unit circle is a manifold of dimension 1.  (Contributed by Thierry
       Arnoux, 4-Jan-2020.) @)
    circmntop @p |- ( TopOpen ` W ) e. ( ManTop " { 1 } ) @=
      ? @.
  @}
$)

$( Lines 763174-763187. $)
$(
  @{
    esummonof1o.1 @e |- ( ph -> A e. V ) @.
    esummonof1o.2 @e |- ( ( ph /\ k e. A ) -> B e. C ) @.
    esummonof1o.3 @e |- ( ph -> F : C --> ( 0 [,] +oo ) ) @.
    esummonof1o.4 @e |- ( ph -> G : dom G -1-1-onto-> ran ( k e. A |-> B ) ) @.
    @( Because of the way the extended sum is written, the same term can be
      counted several times. Here we provide a lower bound where each term is
      counted exactly once. @)
    esummonof1o @p |- ( ph
      -> sum* j e. dom G ( F ` ( G ` j ) ) <_ sum* k e. A ( F ` B ) ) @=
      ? @.
  @}
$)

$( Lines 765825-765848. $)
$(
  @{
    @d x F @.
    mbfmvol.1 @e |- S = ( sigaGen ` ( MetOpen ` ( abs o. - ) ) ) @.
    @( Measurable functions with respect to the Lebesgue measure are
       complex-valued functions in ` MblFn ` .
       (Contributed by Thierry Arnoux, 27-Mar-2017.) @)
    mbfmvol @p |- ( MblFnM ` <. dom vol , S >. )
                                                = ( MblFn i^i ( CC ^m RR ) ) @=
      ? @.
      @( [27-Mar-2017] @)
  @}

  @{
    @d x F @.
    @( Measurable functions with respect to the Lebesgue measure are
       real-valued functions in ` MblFn ` .
       (Contributed by Thierry Arnoux, 27-Mar-2017.) @)
    elmbfmvol @p |- ( F e. ( MblFnM ` <. dom vol , BrSiga >. ) <->
                                          ( F e. MblFn /\ F : RR --> RR ) ) @=
      ? @.
      @( [27-Mar-2017] @)
  @}
$)

$( Lines 767443-767523. $)
$(
    @d M e s u v x y z @.  @d O s @.  @d P e s u v x y z @.  @d Q u v x y z @.
    @d R e s u v x y z @.  @d ph e s u v x y z @.
    caraext.m @e |- M = ( toOMeas ` P ) @.
    @{
      caraextros.q @e |- Q = { s e. ~P ~P O | ( (/) e. s /\ A. x e. s A. y e. s
        ( ( x u. y ) e. s /\ ( x \ y ) e. s ) ) } @.
      caraextros.4 @e |- ( ph -> R e. Q ) @.
      @( Caratheodory's extension theorem for a ring of sets.  (Contributed by
         Thierry Arnoux, 19-Jul-2020.) @)
      caraextros @p |- ( ph -> ( M |` R ) = P ) @=
        ( vv wa wss wceq wcel vu vz ve cdm cuni cpw wfn cfv wral cres cpnf cicc
        cv cc0 co wf coms omsf syl2anc wb feq1 sylibr ffn syl jca fdm eqsstrrdi
        ax-mp pwuni cle wbr com cdom crab cesum cmpt crn clt ccnv fveq1i adantr
        csup elssuni adantl omsfval syl3anc eqtrid ad2antrr unieq breq1 anbi12d
        sseq2d elrab simplbi pweqd eleqtrd elpwi sselda ffvelcdmd ralrimiva
        nfcv
        cvv vex esumcl mpan eqid rnmptss csn simpr fveq2d esumsn eleqtrrd sylib
        snss snex elpw unisn eqimss2i snct esumex elrnmpt1s eqeltrrd infxrge0lb
        a1i esumeq1 eqbrtrd caddc crp cxr iccssxr sselid ad4antr simplr adantlr
        cr ad3antrrr cin ciun syl21anc mpbird simp-4r rpred readdcld rexrd nfbr
        nfv nfesum1 nfan ralrimi inelros sylancr iunin1 simprbi simpld sseqtrdi
        ex uniiun dfss1 c0 wdisj w3a simprd pmeassubadd eqbrtrrd difelros inss1
        cdif pmeasmono esumle xrletrd xrlelttrd xrltle imp omssubaddlem r19.29a
        xralrple pnfge breqtrrd cmnf wne wo xrge0neqmnf xrnemnf biimpi mpjaodan
        xrletri3 fvreseq1 biimpar ) AGDUDZUEUFZUGZDFUGZQZFUWJRZIUMZGUHZUWODUHZS
        ZIFUIZGFUJDSZAUWKUWLAUWJUNUKULUOZGUPZUWKAUWJUXADUQUHZUPZUXBAFETZFUXADUP
        ZUXDOJFDEURUSGUXCSUXBUXDUTMUWJUXAGUXCVAVHVBZUWJUXAGVCVDAUXFUWLJFUXADVCV
        DVEAFUWIUWJAUXFUWIFSZJFUXADVFZVDZUWIVIVGZAUWRIFAUWOFTZQZUWRUWPUWQVJVKZU
        WQUWPVJVKZQZUXMUXNUXOUXMUWPUAUWOUBUMZUEZRZUXQVLVMVKZQZUBUWIUFZVNZUAUMZP
        UMZDUHZPVOZVPZVQZUXAVRVSWBZUWQVJUXMUWPUWOUXCUHZUYJUWOGUXCMVTUXMUXEUXFUW
        OFUERZUYKUYJSAUXEUXLOWAZAUXFUXLJWAZUXLUYLAUWOFWCWDZUAPUBUWOFDEWEWFWGUXM
        UYIUWQUXMUYGUXATZUAUYCUIUYIUXARUXMUYPUAUYCUXMUYDUYCTZQZUYFUXATZPUYDUIZU
        YPUYRUYSPUYDUYRUYEUYDTZQZFUXAUYEDUXMUXFUYQVUAUYNWHZUYRUYDFUYEUYRUYDFUFZ
        TUYDFRZUYRUYDUYBVUDUYQUYDUYBTZUXMUYQVUFUWOUYDUEZRZUYDVLVMVKZQZUYAVUJUBU
        YDUYBUXQUYDSZUXSVUHUXTVUIVUKUXRVUGUWOUXQUYDWIWLUXQUYDVLVMWJWKWMZWNWDAUY
        BVUDSUXLUYQAUWIFUXJWOWHWPUYDFWQVDZWRZWSZWTUYDXBTZUYTUYPUAXCZUYDUYFPXBPU
        YDXAZXDXEVDZWTUAUYCUYGUXAUYHUYHXFZXGVDUXMUWOXHZUYFPVOZUWQUYIUXMUYFUWQPU
        WOFUXMUYEUWOSZQUYEUWODUXMVVCXIXJAUXLXIZUXMFUXAUWODUYNVVDWSZXKUXMVVAUYCT
        ZVVBXBTZVVBUYITUXMVVAUYBTZUWOVVAUEZRZVVAVLVMVKZQZQVVFUXMVVHVVLUXMVVAUWI
        RZVVHUXMUWOUWITVVMUXMUWOFUWIVVDUXMUXFUXHUYNUXIVDXLUWOUWIIXCZXNXMVVAUWIU
        WOXOXPVBUXMVVJVVKVVJUXMVVIUWOUWOVVNXQXRYDUXLVVKAUWOFXSWDVEVEUYAVVLUBVVA
        UYBUXQVVASZUXSVVJUXTVVKVVOUXRVVIUWOUXQVVAWIWLUXQVVAVLVMWJWKWMVBVVGUXMVV
        AUYFPXTYDUAUYCUYGVVBVVAUYHXBVUTUYDVVAUYFPYEYAUSYBYCYFUXMUWPYOTZUXOUWPUK
        SZUXMVVPQZUXOUWQUWPUCUMZYGUOZVJVKZUCYHUIZVVRVWAUCYHVVRVVSYHTZQZUYGVVTVR
        VKZVWAUAUYCVWDUYQQZVWEQZUWQYITZVVTYITZUWQVVTVRVKZVWAUXMVWHVVPVWCUYQVWEU
        XMUXAYIUWQUNUKYJZVVEYKZYLZVWGVVTVWGUWPVVSUXMVVPVWCUYQVWEUUAVWGVVSVWDVWC
        UYQVWEVVRVWCXIZWHUUBUUCUUDZVWGUWQUYGVVTVWMVWGUXAYIUYGVWKVWGUYQUYTUYPVWD
        UYQVWEYMVWGUYSPUYDVWFVWEPVWFPUUFPUYGVVTVRUYDUYFPVURUUGPVRXAPVVTXAUUEUUH
        VWGVUAUYSVWGVUAQFUXAUYEDVWDUXFUYQVWEVUAUXMUXFVVPVWCUYNWHZYPVWGUYDFUYEVW
        FVUEVWEVVRUYQVUEVWCUXMUYQVUEVVPVUMYNYNWAWRWSUUPUUIUYDUYFPUYCVURXDUSYKVW
        OVWFUWQUYGVJVKZVWEVVRUYQVWQVWCUXMUYQVWQVVPUYRUWQUYDUYEUWOYQZDUHZPVOZUYG
        UXMVWHUYQVWLWAUYRUXAYIVWTVWKUYRVUPVWSUXATZPUYDUIVWTUXATVUQUYRVXAPUYDVUB
        FUXAVWRDVUCVUBUXEUYEFTZUXLVWRFTZUXMUXEUYQVUAUYMWHZVUNUXMUXLUYQVUAVVDWHB
        CUYEUWOEFHINUUJWFZWSZWTUYDVWSPXBVURXDUUKYKUYRUXAYIUYGVWKVUSYKUYRPUYDVWR
        YRZDUHUWQVWTVJUYRVXGUWODUYRVXGPUYDUYEYRZUWOYQZUWOPUYDUWOUYEUULUYRUWOVXH
        RVXIUWOSUYRUWOVUGVXHUYRUYQVUHUXMUYQXIZUYQVUHVUIUYQVUFVUJVULUUMZUUNVDPUY
        DUUQUUOUWOVXHUURXMWGXJUYRBCUYDVWRDEFPHIUXMUXFUYQUYNWAAUUSDUHUNSZUXLUYQK
        WHUXMBUMZVLVMVKVXMFRCVXMCUMZUUTUVAZVXMUEDUHVXMVXNDUHCVOSZUYQAVXOVXPUXLL
        YNYNZNUXMUXEUYQUYMWAUYRUYQVUIVXJUYQVUHVUIVXKUVBVDVXEUVCUVDUYRUYDVWSUYFP
        UYCVXJVXFVUOVUBBCVWRUYEDFVUCAVXLUXLUYQVUAKYPUYRVXOVXPVUAVXQYNVXEVUNVUBU
        XEVXBVXCUYEVWRUVGFTVXDVUNVXEBCUYEVWREFHINUVEWFVWRUYERVUBUYEUWOUVFYDUVHU
        VIUVJYNYNWAVWFVWEXIUVKVWHVWIQVWJVWAUWQVVTUVLUVMYSVWDUAUBPUWOFDVVSGEMUXM
        UXEVVPVWCUYMWHVWPUXMUYLVVPVWCUYOWHUXMVVPVWCYMVWNUVNUVOWTVVRVWHVVPUXOVWB
        UTUXMVWHVVPVWLWAUXMVVPXIUCUWQUWPUVPUSYTUXMVVQQZUWQUKUWPVJVXRVWHUWQUKVJV
        KUXMVWHVVQVWLWAUWQUVQVDUXMVVQXIUVRUXMUWPYITZUWPUVSUVTZVVPVVQUWAZUXMUXAY
        IUWPVWKUXMUWJUXAUWOGAUXBUXLUXGWAAFUWJUWOUXKWRWSZYKZUXMUWPUXATVXTVYBUWPU
        WBVDVXSVXTQVYAUWPUWCUWDUSUWEVEUXMVXSVWHUWRUXPUTVYCVWLUWPUWQUWFUSYTWTUWM
        UWNQUWTUWSIUWJFGDUWGUWHYS @.
    @}

    caraext.n @e |- N = { s e. ~P ~P O | ( (/) e. s /\ A. x e. s A. y e. s
      ( ( x i^i y ) e. s /\ E. z e. ~P s ( z e. Fin /\ Disj_ t e. z t
      /\ ( x \ y ) = U. z ) ) ) } @.
    caraext.4 @e |- ( ph -> R e. N ) @.
    @( Caratheodory's Extension Theorem: Given a pre-measure ` P ` on a
       semiring of sets ` R ` , there exists a measure ` M ` which extends
       ` P ` over the sigma-algebra generated by ` R ` .  @)
    caraext @p |- ( ph -> ( M |` S ) = P ) @=
      ? @.
$)

$( Lines 767527-767553. $)
$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Caratheodory's extension theorem: examples and applications
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

$(
  @{
    ovoloms.1 @e |- I = ( ( <_ i^i ( RR X. RR ) ) ^m NN ) @.
    ovoloms.2 @e |- R = U. ran ( f e. I
      |-> { ran ( (,) o. f ) , ran ( ( abs o. - ) o. f ) } ) @.
    @( The pre-measure ` R ` of the Lebesgue measure is defined over unions of
       open intervals.  (Contributed by Thierry Arnoux, 6-Jun-2020.) @)
    ovolomsdm @p |- dom R = U. ran ( f e. I |-> ran ( (,) o. f ) ) @=
      ? @.

    @( The pre-measure of the Lebesgue measure is defined  @)
    ovolomsunidm @p |- U. dom R = RR @=
      ? @.

    @( Express the Lebesgue outer measure as an outer measure.  This could be
       considered as an alternative definition of the Lebesgue outer measure.
       (Contributed by Thierry Arnoux, 6-Jun-2020.) @)
    ovoloms @p |- vol* = ( toOMeas ` R ) @=
      ? @.
  @}
$)

$( Lines 768092-768111. $)
$(
        @( Lemma for ~ sitgadd . @)
        sitgaddlem2 @p |- ( ph -> ( ( W  sitg M ) ` G )
           = ( W gsum ( p e. ( ( ran F X. ran G ) \ { <. .0. , .0. >. } )
           |-> ( ( H ` ( M ` ( ( `' F " { ( 1st ` p ) } )
           i^i ( `' G " { ( 2nd ` p ) } ) ) ) ) .x. ( 2nd ` p ) ) ) ) ) @=
          ? @.

        sitgaddlem1 @p |- ( ph -> ( ( W  sitg M ) ` F )
           = ( W gsum ( p e. ( ( ran F X. ran G ) \ { <. .0. , .0. >. } )
           |-> ( ( H ` ( M ` ( ( `' F " { ( 1st ` p ) } )
           i^i ( `' G " { ( 2nd ` p ) } ) ) ) ) .x. ( 1st ` p ) ) ) ) ) @=
          ? @.

        @( For simple functions, the integral of a sum is the sum of the
           integral. @)
        sitgadd @p |- ( ph -> ( ( W  sitg M ) ` ( F oF .+ G ) )
           = ( ( ( W  sitg M ) ` F ) .+ ( ( W  sitg M ) ` G ) ) ) @=
          ? @.
$)

$( Lines 768114-768122. $)
$(
      sitgle.1 @e |- .<_ = ( le ` W ) @.
      sitgle.2 @e |- ( ph -> W e. oMnd ) @.
      sitgle.4 @e |- ( ph -> F oR .<_ G ) @.
      @( The simple function integral is monotonic.
         @)
      sitgle @p |- ( ph -> ( ( W sitg M ) ` F ) .<_ ( ( W sitg M ) ` G ) ) @=
        ? @.
$)

$( Lines 768303-768319. $)
$(
  @{
    @( The metric identification for simple functions. @)
    sitmmetid @p |- ( ( W e. V /\ M e. U. ran measures ) ->
      ( ~Met ` ( W sitm M ) ) = ( ( _I |` B ) ~ae M ) ) @=
      ? @.
  @}

  @{
    sitmmet.1 @e |- B = ( Base ` W ) @.
    @( The integral metric is a metric for the equivalence classes of simple
       functions equal almost everywhere. @)
    sitmmet @p |- ( ( W e. V /\ M e. U. ran measures ) -> ( W sitm M ) e.
     ( *Met ` ( dom ( W sitg M ) /. ( ( _I |` B ) ~ae M ) ) ) ) @=
      ? @.
  @}
$)

$( Lines 770771-770774. $)
    $( The limit at minus infinity of the cumulative distribution function is
       zero. $)
    $( dstfrvclim0 #p |- ( ph -> ( x e. RR |-> ( F ` -u x ) ) ~~> 0 ) $=
      $. $)

$( Lines 770777-771063. $)
$(

@(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Expected Value
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
@)

  @c Exp @. @( Symbol for the expected value, 'exp' @)

  cexpt @a class Exp @.

  @( Define the expected value of a random variable as the integral of the
     variable, over the entire probability space. An expected value is defined
     with respect to a given probability measure ` p ` .
     (Contributed by Thierry Arnoux, 15-Jan-2017.) @)
  df-expt @a |- Exp = ( p e. Prob |->
    ( x e. ( rRndVar ` p ) |-> S.m U. dom p x _d p ) ) @.

  @{
    @d p x P @. @d p x ph @. @d x X @.
    exptval.1 @e |- ( ph -> P e. Prob ) @.
    exptval.2 @e |- ( ph -> E = ( Exp ` P ) ) @.
    @{
      exptval.3 @e |- ( ph -> X e. ( rRndVar ` P ) ) @.
      @( Expected value with respect to probability measure ` P ` .
         (Contributed by Thierry Arnoux, 15-Jan-2017.) @)
      exptval   @p |- ( ph -> ( E ` X ) =  S.m U. dom P X _d P ) @=
        ( vx vp cdm cuni cv citgm crrv cfv cexpt cmpt cvv wceq eqidd cr df-expt
        cprb a1i wa simpr fveq2d dmeqd unieqd itgmeq123dTMP mpteq12dv wcel fvex
        mptexg mp1i fvmptd eqtrd probmeasd rrvf2 rrvdmss probtotrnd itgmclrdTMP
        unveldomd ) AHDBJZKZHLZBMZVEDBMBNOZCUAACBPOHVHVGQZFAIBHILZNOZVJJZKZVFVJ
        MZQZVIUCPRPIUCVOQSAHIUBUDAVJBSZUEZHVKVNVHVGVQVJBNAVPUFZUGVQVMVEBVFVFVJV
        QVLVDVQVJBVRUHUIVQVFTVRUJUKEVHRULVIRULABNUMHVHVGRUNUOUPUQAVFDSZUEZVEVEB
        VFDBVTVETAVSUFVTBTUJGAVEDBABEURABDEGUSABDEGUTABEVCABEVAVBUP @.

      @( Expected values are real numbers.
         (Contributed by Thierry Arnoux, 20-Jan-2017.) @)
      exptvrn   @p |- ( ph -> ( E ` X ) e. RR ) @=
        ( cfv cdm citgm cr exptval probmeasd rrvf2 rrvdmss unveldomd probvalrnd
        cuni itgmclrdTMP eqeltrd ) ADCHBIRZDBJKABCDEFGLAUADBABEMABDEGNABDEGOABE
        PZAUABEUBQST @.
    @}

    @{
      exptind.1 @e |- ( ph -> A e. dom P ) @.
      @( The expected value of the indicator function of the set ` A `
         is the probability of ` A ` .
         (Contributed by Thierry Arnoux, 20-Jan-2017.) @)
      exptind   @p |- ( ph -> ( E ` ( U. dom P _Ind A ) ) = ( P ` A ) ) @=
        ( cfv citgm cun wcel wceq syl co cc0 c0 a1i cres cuni cdif crrv syl2anc
        cdm cind cprb indrrv fveq1d eleq1d mpbird exptval wss undif itgmeq1dTMP
        elssuni sylib cxad cin disjdif itgmunTMP c1 csn cxp itgmresTMP unveldom
        cmul indval2 eqtrd reseq1d resundir ssid xpssres ax-mp eqeq1i xpdisjres
        incom mpbi uneq12i un0 3eqtri eqtrdi itgmeq2dTMP 3eqtr3rd cr probvalrnd
        inidm 1re itgmcst recnd mullid 3eqtrd uncom eqtri csiga crn domprobsiga
        cc difelsiga syl3anc 0re mul02 oveq12d cxr rexrd xaddrid 3eqtr2d ) ABEJ
        ZDJCUEZUAZXHCKBXJBUBZLZXHCKZBCJZACDXHFGAXHCUCJZMBXJUFJZJZXOMZACUGMZBXIM
        ZXRFHBCUHUDAXHXQXOABEXPIUIZUJUKULAXLXJXHCABXJUMZXLXJNAXTYBHBXIUPOZBXJUN
        UQUOAXMBXHCKZXKXHCKZURPXNQURPZXNABXKXHCBXKUSZRNZABXJUTZSVAAYDXNYEQURAYD
        BBVBVCZVDZCKZVBXNVGPZXNABXHBTZCKZBBUSZXHCKZYLYDYOYQNABBXHCVESABYNYKCAYN
        YKXKQVCZVDZLZBTZYKAXHYTBAXHXQYTYAAXJXIMZYBXQYTNAXSUUBFCVFOZYCBXJXIVHUDV
        IZVJUUAYKBTZYSBTZLYKRLYKYKYSBVKUUEYKUUFRBBUMZUUEYKNBVLZBYJBVMVNXKBUSZRN
        ZUUFRNYHUUJYIYGUUIRBXKVQVOVRXKYRBVPVNVSYKVTWAWBWCAYPBXHCYPBNABWGSUOWDAB
        BVBCHUUGAUUHSVBWEMAWHSABCFHWFZWIAXNWRMYMXNNAXNUUKWJXNWKOWLAYEXKYSCKZQXK
        CJZVGPZQAXKXHXKTZCKZXKXKUSZXHCKZUULYEUUPUURNAXKXKXHCVESAXKUUOYSCAUUOYTX
        KTZYSAXHYTXKUUDVJUUSYKXKTZYSXKTZLRYSLZYSYKYSXKVKUUTRUVAYSYHUUTRNYIBYJXK
        VPVNXKXKUMZUVAYSNXKVLZXKYRXKVMVNVSUVBYSRLYSRYSWMYSVTWNWAWBWCAUUQXKXHCUU
        QXKNAXKWGSUOWDAXKXKQCAXIWOWPUAMZUUBXTXKXIMAXSUVEFCWQOUUCHXJBXIWSWTZUVCA
        UVDSQWEMAXASAXKCFUVFWFZWIAUUMWRMUUNQNAUUMUVGWJUUMXBOWLXCAXNXDMYFXNNAXNU
        UKXEXNXFOWLXG @.
    @}

    expt.3 @e |- ( ph -> X e. ( rRndVar ` P ) ) @.
    @{
      exptmulc.1 @e |- ( ph -> C e. RR ) @.
      @( The expected value of a random variable multiplied by a constant.
         (Contributed by Thierry Arnoux, 16-Jan-2017.) @)
      exptmulc   @p |- ( ph -> ( E ` ( X oFC x. C ) ) = ( ( E ` X ) x. C ) ) @=
        ( cdm cuni cmul cofc co citgm cfv probmeasd rrvf2 rrvdmss exptval
        unveldomd probtotrnd itgmmulc2TMP rrvmulc oveq1d 3eqtr4d ) ACJKZEBLMNZC
        OUGECOZBLNUHDPEDPZBLNAUGBECACFQACEFHRACEFHSACFUAACFUBIUCACDUHFGABCEFHIU
        DTAUJUIBLACDEFGHTUEUF @.
    @}

    @{
      exptadd.1 @e |- ( ph -> Y e. ( rRndVar ` P ) ) @.
      @( The sum of expected values is the expected value of the sum.
         (Contributed by Thierry Arnoux, 15-Jan-2017.) @)
      exptadd   @p |- ( ph ->
                          ( E ` ( X oF + Y ) ) = ( ( E ` X ) + ( E ` Y ) ) ) @=
        ( cdm cuni caddc cof co citgm cfv probmeasd rrvf2 rrvdmss exptval
        unveldomd probtotrnd itgmaddTMP rrvadd oveq12d 3eqtr4d ) ABJKZDELMNZBOU
        GDBOZUGEBOZLNUHCPDCPZECPZLNAUGDEBABFQABDFHRABEFIRABDFHSABEFISABFUAABFUB
        UCABCUHFGABDEFHIUDTAUKUIULUJLABCDFGHTABCEFGITUEUF @.

      exptle.1 @e |- ( ph -> X oR <_ Y ) @.
      @( If two random variables compare, so do their expected values.
         (Contributed by Thierry Arnoux, 15-Jan-2017.) @)
      exptle   @p |- ( ph -> ( E ` X ) <_ ( E ` Y ) ) @=
        ( cdm cuni citgm cfv cle cofr wbr itgmleTMP syl exptval 3brtr4d ) ABKLZ
        DBMZUBEBMZDCNECNOADEOPQUCUDOQJUBDEBRSABCDFGHTABCEFGITUA @.
    @}

    @{
      @d b x A @. @d b I @. @d b p x P @. @d b x X @. @d b p x ph @.
      markovneq.1 @e |- ( ph -> A e. RR+ ) @.
      markovneq.2 @e |- ( ( ph /\ b e. U. dom P ) -> 0 <_ ( X ` b ) ) @.
      markovneq.3 @e |- ( ph -> ( E ` X ) e. RR ) @.
      @{
        @( Lemma for Markov's Inequality
           (Contributed by Thierry Arnoux, 21-Jan-2017.)
           (Revised by Thierry Arnoux, 4-Feb-2017.) @)
        markovneqlem   @p |- ( ph ->
                 ( ( U. dom P _Ind ( X oRVC `' <_ A ) ) oFC x. A ) oR <_ X ) @=
          ( cle cmul wcel cc0 cvv cr ccnv corvc co cfv cofc cofr wbr cv cif cdm
          cuni wral wa crp elorrvc ifbid wn wo exmid a1i pm4.24 wb rpred brcnvg
          fvex sylancr adantr anbi2d bitrid biantrud orbi12d mpbid breq1 elimif
          sylibr ralrimiva crrv cind cprb orvcgteel indrrv fveq1d eleq1d mpbird
          eqbrtrd syl2anc rrvfn csiga domprobsiga elex uniexb sylib ofcfn inidm
          crn 3syl c1 cmpt wss wceq elssuni syl indval eqtrd 1re ifclda fvmpt2d
          0re ofcval ovif rpcnd mullidd mul02d ifeq12d eqtrid eqidd ofrfval ) A
          FBOUAZUBUCZEUDZBPUEUCZFOUFUGGUHZXSQZBRUIZYBFUDZOUGZGCUJZUKZULAYFGYHAY
          BYHQZUMZYDYEBXRUGZBRUIZYEOYJYCYKBRAGBCXRUNFHJKUOUPYJYKBYEOUGZUMZYKUQZ
          RYEOUGZUMZURZYLYEOUGZYJYKYOURZYRYTYJYKUSUTYJYKYNYOYQYKYKYKUMYJYNYKVAY
          JYKYMYKAYKYMVBZYIAYESQBTQUUAYBFVEABKVCZYEBSTOVDVFVGVHVIYJYPYOLVJVKVLY
          KYSYMYPBRYLBYEOVMYLRYEOVMVNVOWEVPAGYHYHYDYEOYHYAFSSAYHBPXTSTACXTHAXTC
          VQUDZQXSYHVRUDZUDZUUCQZACVSQZXSYGQZUUFHABCFHJUUBVTZXSCWAWFAXTUUEUUCAX
          SEUUDNWBZWCWDWGZAYGSQZYHSQZAUUGYGWHWOUKZQUULHCWIYGUUNWJWPYGWKWLZUUBWM
          ACFHJWGUUOUUOYHWNYJYBYAUDYCWQRUIZBPUCZYDAYHUUPBPXTSTYBUUKUUOUUBAGYHUU
          PXTTAXTUUEGYHUUPWRZUUJAUUMXSYHWSZUUEUURWTUUOAUUHUUSUUIXSYGXAXBGXSYHSX
          CWFXDAUUPTQYIAYCWQRTWQTQAYCUMXEUTRTQAYCUQUMXHUTXFVGXGXIAUUQYDWTYIAUUQ
          YCWQBPUCZRBPUCZUIYDYCWQRBPXJAYCUUTBUVARABABKXKZXLABUVBXMXNXOVGXDYJYEX
          PXQWD @.
      @}

      @( Markov's Inequality
         (Contributed by Thierry Arnoux, 21-Jan-2017.)
         (Revised by Thierry Arnoux, 4-Feb-2017.) @)
      markovneq   @p |- ( ph ->
                         ( P ` ( X oRVC `' <_ A ) ) <_ ( ( E `  X ) / A ) ) @=
        ( vx cle co cfv cmul wbr cr wcel ccnv corvc cdiv cpnf cico cv crab cioo
        rpred crn ctg ccld wb wal wceq wa elicopnf brcnvg expcom pm5.32d bitr4d
        syl rabid bitr4di alrimiv nfcv nfrab1 cleqf icopnfcld eqeltrrd orrvccel
        sylibr probvalrnd remulcld cuni cind cofc cprb orvcgteel indrrv syl2anc
        crrv exptmulc eqidd exptind oveq1d rrvmulc markovneqlem exptle eqbrtrrd
        cdm eqtrd lediv1dd recnd rpne0d divcan4d breq1d mpbid ) AEBNUAZUBOZCPZB
        QOZBUCOZEDPZBUCOZNRXAXENRAXBXDBAXABAWTCGAMBCWSSEGIABJUIZABUDUEOZMUFZBWS
        RZMSUGZUHUJUKPULPZAXHXGTZXHXJTZUMZMUNXGXJUOAXNMAXLXHSTZXIUPZXMAXLXOBXHN
        RZUPZXPABSTZXLXRUMXFBXHUQVBAXSXPXRUMXFXSXOXIXQXOXSXIXQUMXHBSSNURUSUTVBV
        AXIMSVCVDVEMXGXJMXGVFXIMSVGVHVLAXSXGXKTXFBVIVBVJVKZVMZXFVNLJAWTCWKZVOVP
        PZPZBQVQOZDPZXBXDNAYFYDDPZBQOXBABCDYDGHACVRTWTYBTYDCWBPTGABCEGIXFVSWTCV
        TWAZXFWCAYGXABQAWTCDYCGHXTAYCWDZWEWFWLACDYEEGHABCYDGYHXFWGIABCDYCEFGHIJ
        KLYIWHWIWJWMAXCXAXENAXABAXAYAWNABXFWNABJWOWPWQWR @.
    @}

  @}

  @{
    exptsum.1 @e |- ( ph -> P e. Prob ) @.
    exptsum.2 @e |- ( ph -> E = ( Exp ` P ) ) @.
    exptsum.3 @e |- ( ph -> X : NN --> ( rRndVar ` P ) ) @.
    exptsum.4 @e |- ( ( ph /\ N e. NN ) -> S = ( seq 1 ( oF + , X ) ` N ) ) @.
    @( The expected value of an indexed sum of random variables is the sum
       of the expected values.  (Contributed by Thierry Arnoux,
       XX-May-2017.) @)
    exptsum @p |- ( ( ph /\ N e. NN ) ->
                       ( E ` S ) = sum_ i e. ( 1 ... N ) ( E ` ( X ` i ) ) ) @=
      ? @.
  @}

@(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Variance and Covariance
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
@)

  @c Var @. @( Symbol for the variance, 'var' @)
  @c Cov @. @( Symbol for the covariance, 'cov' @)

  cvar @a class Var @.
  ccov @a class Cov @.

  @( Define the variance of a random variable.
     (Contributed by Thierry Arnoux, 15-Jan-2017.) @)
  df-var @a |- Var = ( p e. Prob |-> ( x e. ( rRndVar ` p ) |-> ( ( Exp ` p ) `
  ( ( x oFC - ( ( Exp ` p ) ` x ) ) oFC ^ 2 ) ) ) ) @.

  @( Define the covariance of two random variables.
     (Contributed by Thierry Arnoux, 18-May-2017.) @)
  df-cov @a |- Cov = ( p e. Prob |->
    ( x e. ( rRndVar ` p ) , y e. ( rRndVar ` p ) |-> ( ( Exp ` p ) `
    ( ( x oFC - ( ( Exp ` p ) ` x ) ) oFC x. ( y oFC - ( ( Exp ` p ) ` y ) ) )
    ) ) ) @.

  @{
    @d p x E @. @d p x P @. @d p x ph @. @d x X @.
    varval.1 @e |- ( ph -> P e. Prob ) @.
    varval.2 @e |- ( ph -> E = ( Exp ` P ) ) @.
    varval.3 @e |- ( ph -> V = ( Var ` P ) ) @.
    varval.4 @e |- ( ph -> X e. ( rRndVar ` P ) ) @.
    @( Value of the variance of the random variable ` X ` .
       (Contributed by Thierry Arnoux, 15-Jan-2017.) @)
    varval   @p |- ( ph -> ( V ` X ) =
      ( E ` ( ( X oFC - ( E ` X ) ) oFC ^ 2 ) ) ) @=
      ( vx vp cfv co c2 crrv cvv cvar cmpt wceq fveq2d cmin cofc cexp
      cv cexpt cprb df-var a1i wa adantr eqtr4d fveq1d oveq2d oveq1d
      simpr fveq12d mpteq12dv wcel fvex mptexg fvmptd eqtrd oveq12d
      syl ) AJEJUDZVECLZUAUBZMZNUCUBZMZCLZEECLZVGMZNVIMZCLZBOLZDPADBQ
      LJVPVKRZHAKBJKUDZOLZVEVEVRUELZLZVGMZNVIMZVTLZRZVQUFQPQKUFWERSAJ
      KUGUHAVRBSZUIZJVSWDVPVKWGVRBOAWFUOZTWGWCVJVTCWGVTBUELZCWGVRBUEW
      HTACWISWFGUJUKZWGWBVHNVIWGWAVFVEVGWGVEVTCWJULUMUNUPUQFAVPPURZVQ
      PURWKABOUSUHJVPVKPUTVDVAVBAVEESZUIZVJVNCWMVHVMNVIWMVEEVFVLVGAWL
      UOZWMVEECWNTVCUNTIVOPURAVNCUSUHVA @.

    @( Variances are real numbers.
       (Contributed by Thierry Arnoux, 18-May-2017.) @)
    varvrn   @p |- ( ph -> ( V ` X ) e. RR ) @=
      ? @.

    @( Variances are nonnegative.
       (Contributed by Thierry Arnoux, 18-May-2017.) @)
    varge0   @p |- ( ph -> 0 <_ ( V ` X ) ) @=
      ? @.

    @{
      @d b x A @. @d b I @. @d b p x P @. @d b x X @. @d b p x ph @.
      chebneq.1 @e |- ( ph -> A e. RR+ ) @.
      chebneq.2 @e |- ( ( ph /\ b e. U. dom P ) -> 0 <_ ( X ` b ) ) @.
      chebneq.3 @e |- ( ph -> ( E ` X ) e. RR ) @.
      @( Chebyshev's Inequality @)
      chebneq   @p |- ( ph ->
        ( P ` ( ( abs ` ( X oFC - ( E ` X ) ) ) oRVC `' <_ A ) )
                                              <_ ( ( V ` X ) / ( A ^ 2 ) ) ) @=
        ? @.
     @}
  @}

  @{
    @d p x E @. @d p x P @. @d p x ph @. @d x X @.
    covval.1 @e |- ( ph -> P e. Prob ) @.
    covval.2 @e |- ( ph -> E = ( Exp ` P ) ) @.
    covval.3 @e |- ( ph -> C = ( Cov ` P ) ) @.
    @{
      covval.4 @e |- ( ph -> X e. ( rRndVar ` P ) ) @.
      covval.5 @e |- ( ph -> Y e. ( rRndVar ` P ) ) @.
      @( Value of the variance of the random variable ` X ` .
         (Contributed by Thierry Arnoux, 15-Jan-2017.) @)
      covval   @p |- ( ph -> ( X C Y ) =
        ( E ` ( ( X oFC - ( E ` X ) ) oFC x. ( Y oFC - ( E ` Y ) ) ) ) ) @=
        ? @.

      @( Covariance is symmetric. @)
      covsym @p |- ( ph -> ( X C Y ) = ( Y C X ) ) @=
        ? @.
    @}

    @{
      covid.4 @e |- ( ph -> V = ( Var ` P ) ) @.
      covid.5 @e |- ( ph -> X e. ( rRndVar ` P ) ) @.
      @( The covariance of a random variable with itself is its variance. @)
      covid @p |- ( ph -> ( X C X ) = ( V ` X ) ) @=
        ? @.

    @}

    @{
      varsum.3 @e |- ( ph -> V = ( Var ` P ) ) @.
      varsum.5 @e |- ( ph -> X : NN --> ( rRndVar ` P ) ) @.
      varsum.6 @e |- ( ( ph /\ N e NN ) -> S = ( seq 1 ( oF + , X ) ` N ) ) @.
      @( Sum of the variance of a sequence of random variables ` X ` .
         (Contributed by Thierry Arnoux, XX-May-2017.) @)
      varsum @p |- ( ( ph /\ N e. NN ) -> ( V ` S ) =  sum_ i e. ( 1 ... N )
        sum_ j e. ( 1 ... N ) ( ( X ` i ) C ( X ` j ) ) ) @=
        ? @.

      @( Sum of the variance of a sequence of random variables ` X ` ,
         expressed using the sum of the variances.
         (Contributed by Thierry Arnoux, XX-May-2017.) @)
      varsum2 @p |- ( ( ph /\ N e. NN ) -> ( V ` S ) = (
        sum_ i e. ( 1 ... N ) ( V ` ( X ` i ) ) + ( 2 x. sum_ i e. ( 1 ... N )
        sum_ j e. ( 1 ..^ i ) ( ( X ` i ) C ( X ` j ) ) ) ) ) @=
        ? @.
    @}
  @}

$)

$( Lines 771158-771177. $)
$(
    @( The expectation of our gain is one-half.
       (Contributed by Thierry Arnoux, 12-Jan-2017.) @)
    coinflipexp @p |- ( ( Exp ` P ) ` X ) = ( 1 / 2 ) @=
      ( cfv c2 cxdiv co c1 cvv wcel wceq a1i ax-mp cc0 cexpt cpr chash cpw cres
      cofc citgm cdiv cuni cprb coinflipprob eqidd crrv coinfliprv coinflipuniv
      vy exptval coinfliplem itgmeq123dTMP eqtri itgmdiv3TMP cv prex itgmcntTMP
      cdm cesum oveq1i cxad fveq2 adantl cpnf cicc cop fveq1i wne 1ex fvpr1 cxr
      cle wbr cr ressxr 1re sselii 0le1 elxrge0 mpbir2an eqeltri c0ex fvpr2 0xr
      0le0 esumpr oveq12i xaddrid 3eqtri 2re 2ne0 rexdiv mp3an ) DAUAJZJZCBUBZD
      UCXCUDUEZKLUFMZUGZXCDXDUGZKLMZNKUHMZXBAVEUIZDAUGZXFCOPZXBXKQEXLAXADAUJPXL
      ABCDEFGHIUKRXLXAULDAUMJPXLABCDEFGHIUNRUQSXLXKXFQEXLXJXCXEDDAXJXCQXLABCDEF
      GHIUORXLDULAXEQXLABCDEFGHIURRUSSUTXCKDXDVAXHXCUPVBZDJZUPVFZKLMNKLMZXIXGXO
      KLXCOPXGXOQCBVCUPXCDXCOVDSVGXONKLXOCDJZBDJZVHMZNTVHMZNXLXOXSQEXLCBXNXQUPX
      ROOXMCQXNXQQXLXMCDVIVJXMBQXNXRQXLXMBDVIVJXLXLERBOPXLFRXQTVKVLMZPXLXQNYAXQ
      CCNVMBTVMUBZJZNCDYBIVNCBVOZYCNQGCBNTEVPVQSUTZNYAPNVRPZTNVSVTWAVRNWBWCWDZW
      ENWFWGWHRXRYAPXLXRTYAXRBYBJZTBDYBIVNYDYHTQGCBNTFWIWJSUTZTYAPTVRPTTVSVTWKW
      LTWFWGWHRYDXLGRWMSXQNXRTVHYEYIWNYFXTNQYGNWOSWPVGNWAPKWAPKTVOXPXIQWCWQWRNK
      WSWTWPWP @.
$)

$( Lines 771181-771283. $)
$(
@(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Uncorrelated random sequences
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
@)

  @c UnCorr @. @( Symbol for uncorrelated random samples @)
  cuncor @a class UnCorr @.

  @( Define a random sample as an indexed set of ` n ` random variables of
     the same probability measure ` p ` , which are not correlated when taken
     pairwise. @)
  df-uncor @a |- UnCorr = ( p e. Prob |-> { x e. ( ( rRndVar ` p ) ^m NN ) |
    A. i e. NN A. j e. NN  ( ( Exp ` p ) ` ( ( x ` i ) oF * ( x ` j ) ) ) =
    ( ( ( Exp ` p ) ` ( x ` i ) ) * ( ( Exp ` p ) ` ( x ` j ) ) ) } ) @.

  @{
    uncorval.1 @e |- ( ph -> P e. Prob ) @.
    uncorval.2 @e |- ( ph -> E = ( Exp ` P ) ) @.
    uncorval.3 @e |- ( ph -> X e. ( UnCorr ` P ) ) @.

    @( Elements of a sequence of random variables are random variables. @)
    uncorrnd @p |- ( ph -> X : NN --> ( rRndVar ` P ) ) @=
      ? @.

    @( Property of a sequence of pairwise uncorrelated random variables. @)
    uncorval @p |- ( ( ph /\ i e. NN /\ j e. NN ) ->
      ( E ` ( ( X ` i ) oF * ( X ` j ) ) ) =
      ( ( E ` ( X ` i ) ) * ( E ` ( X ` j ) ) ) ) @=
      ? @.

  @}
@(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Convergence
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
@)

  @c ~ms~> @. @( Symbol for convergence in mean square @)
  @c ~p~> @. @( Symbol for convergence in probability @)
  cmsli @a class ~ms~> @.
  cprl @a class ~p~> @.

  @( Define convergence in probability @)
  df-prl @a |- ~p~> = ( p e. Prob |-> { <. x , y >. | A. e e. RR+ ( n e. NN |->
    ( p ` ( ( abs o. ( ( x ` n ) oFC - y ) ) oRVC `' <_ e  ) ) ) ~~> 0 } ) @.

  @( Define convergence in mean square @)
  df-msli @a |- ~ms~> = ( p e. Prob |-> { <. x , y >. | ( n e. NN |->
    ( ( Exp ` p ) ` ( ( ( x ` n ) oFC - y ) oFC ^ 2 ) ) ) ~~> 0 } ) @.

  @{
    plival.1 @e |- ( ph -> P e. Prob ) @.
    @( Convergence in mean square is a relation. @)
    plirel @p |- ( ph -> Rel ( ~p~> ` P ) ) @=
      ? @.
    @( Convergence in mean square is a relation. @)
    mslirel @p |- ( ph -> Rel ( ~ms~> ` P ) ) @=
      ? @.

    plival.2 @e |- ( ph -> X : NN --> ( rRndVar ` P ) ) @.
    plival.3 @e |- ( ph -> Y e. RR ) @.
    @( Express the predicate: ` X ` converges in probability to ` Y ` . @)
    plival @p |- ( ph -> ( X ( ~ms~> ` P ) Y <-> A. e e. RR+ ( n e. NN |->
      ( P ` ( ( abs o. ( ( X ` n ) oFC - Y ) ) oRVC `' <_ e  ) ) ) ~~> 0 ) ) @=
      ? @.

    mslival.1 @e |- ( ph -> E = ( Exp ` P ) ) @.
    @( Express the predicate: ` X ` converges in mean square to ` Y ` . @)
    mslival @p |- ( ph -> ( X ( ~ms~> ` P ) Y <-> ( n e. NN |->
      ( E ` ( ( ( X ` n ) oFC - Y ) oFC ^ 2 ) ) ) ~~> 0 ) ) @=
      ? @.
  @}

@(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Weak Law of Large Numbers
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
@)
  @{
    @( Hypothesis for the Weak Law of Large Numbers. ` X ` is a random sample.
       ~ wllnms.5 expresses the fact that the random variables ` X ` are
       uncorrelated. ~ wllnms.9 defines ` S ` as the partial sum of ` X ` over
       ` ( 1 ... n ) ` . @)
    wllnms.1 @e |- ( ph -> P e. Prob ) @.
    wllnms.2 @e |- ( ph -> E = ( Exp ` P ) ) @.
    wllnms.3 @e |- ( ph -> V = ( Var ` P ) ) @.
    wllnms.4 @e |- ( ph -> X e. ( UnCorr ` P ) ) @.
    wllnms.5 @e |- ( ph -> C e. RR+ ) @.
    wllnms.6 @e |- ( ( ph /\ N e. NN ) -> M = ( E ` ( X ` N ) ) ) @.
    wllnms.7 @e |- ( ( ph /\ N e. NN ) -> ( V ` ( X ` N ) ) <_ C ) @.
    wllnms.8 @e |- ( ( ph /\ n e NN ) -> S = ( seq 1 ( oF + , X ) ` n ) ) @.

    @( Weak Law of Large Numbers - convergence in mean square @)
    wllnms @p |- ( ph -> ( n e. NN |-> ( S oFC / n ) ) ( ~ms~> ` P ) M ) @=
      ? @.

    @( Weak Law of Large Numbers - convergence in probability @)
    wllnp @p |- ( ph -> ( n e. NN |-> ( S oFC / n ) ) ( ~p~> ` P ) M ) @=
      ? @.
  @}
$)

$( Lines 773530-773549. $)
$(
    @{
      @( Shifting the whole word to the right (i.e., multiplying the
         corresponding polynomial by ` x ` ) does not change the parity of the
         sign changes.  (Contributed by Thierry Arnoux, 9-Sep-2018.) @)
      signwmulx @p |- ( ( F e. ( Word RR \ { (/) } ) /\ ( F ` 0 ) =/= 0 )
       -> ( V ` ( <" 0 "> ++ F ) ) = ( V ` F ) ) @=
      ? @.
    @}

    @{
      @( If the first and last coefficients in the word are of opposite sign,
         there is an odd number of sign changes.  (Contributed by Thierry
         Arnoux, 9-Sep-2018.) @)
      signwtog @p |- ( ( ( F e. ( Word RR \ { (/) } ) /\ ( F ` 0 ) =/= 0 )
          /\ ( ( F ` 0 ) x. ( F ` ( ( # ` F ) - 1 ) ) ) < 0 )
        -> -. 2 || ( V ` F ) ) @=
      ? @.
    @}
$)

$( Lines 773569-773609. $)
$(
    @{
      signlem.x @e |- ( ph -> X e. RR ) @.
      signlem.y @e |- ( ph -> Y e. RR ) @.
      signlem.z @e |- ( ph -> Z e. RR ) @.
      signlem.f @e |- ( ph -> G = ( F ++ <" Z "> ) ) @.
      signlem.g @e |- ( ph -> H = ( F ++ <" Y X "> ) ) @.
      signlem.h @e |- ( ph -> F e. ( Word RR \ { (/) } ) ) @.
      signlem.0 @e |- ( ph -> ( H ` 0 ) =/= 0 ) @.
      @( Inserting any coefficient just before the highest one does not change
         the parity.  @)
      signlem1 @p |- ( ( ph /\ 0 < ( Z x. X ) )
        -> ( ( V ` H ) - ( V ` G ) ) e. { 0 , 2 } ) @=
        ? @.

      @( Inserting a coefficient of opposed sign after the highest changes the
         parity.  @)
      signlem2 @p |- ( ( ( ph /\ ( Z x. X ) < 0 ) /\ 0 < ( Y x. Z ) )
        -> ( ( V ` H ) - ( V ` G ) ) = 1 ) @=
        ? @.

      signlem3.i @e |- ( ph -> J = ( ( T ` F ) ` ( ( # ` F ) - 1 ) ) ) @.
      @( Replacing a leading zero with two coefficients of opposed sign changes
         the parity.  @)
      signlem34 @p |- ( ( ph /\ Z = 0 /\ ( X x. Y ) < 0 )
        -> ( V ` H ) = ( ( V ` G ) + if ( ( sgn ` Y ) =/= J , 1 , 0 ) ) ) @=
        ? @.

      @( Replacing a leading zero with two coefficients of opposed sign changes
         the parity.  @)
      signlem3 @p |- ( ( ( ph /\ Z = 0 /\ ( X x. Y ) < 0 ) /\ ( Y x. J ) < 0 )
        -> ( ( V ` H ) - ( V ` G ) ) = 2 ) @=
        ? @.

      @( Replacing a leading zero with two coefficients of opposed sign changes
         the parity.  @)
      signlem4 @p |- ( ( ( ph /\ Z = 0 /\ ( X x. Y ) < 0 ) /\ 0 < ( Y x. J ) )
        -> ( ( V ` H ) - ( V ` G ) ) = 1 ) @=
        ? @.
    @}
$)

$( Lines 773659-773980. $)
$(
    @{
      @( Value of the coefficient of ` H ` , corresponding to the word ` F `
         multiplied by ` ( x - C ) ` .  @)
      signhv @p |- ( ( F e. Word RR /\ I e. ( 1 ..^ ( # ` F ) ) )
        -> ( H ` I ) = ( ( F ` ( I - 1 ) ) - ( ( F ` I ) x. C ) ) ) @=
        ? @.

      @( Value of the lowest coefficient of ` H ` , corresponding to the word
         ` F ` multiplied by ` ( x - C ) ` .  @)
      signhv0 @p |- ( F e. Word RR -> ( H ` 0 ) = -u ( ( F ` 0 ) x. C ) ) @=
        ? @.

      @( The lowest coefficient of ` H ` cannot be zero .  @)
      signshn0 @p |- ( ( F e. Word RR /\ C e. RR+ ) -> ( H ` 0 ) =/= 0 ) @=
        ? @.

      @( Value of the highest coefficient of ` H ` , corresponding to the word
         ` F ` multiplied by ` ( x - C ) ` .  @)
      signhvn @p |- ( F e. Word RR ->
        ( H ` ( ( # ` H ) - 1 ) ) = ( F ` ( ( # ` F ) - 1 ) ) ) @=
        ? @.
    @}

    @{
      signhtv.n @e |- N = ( # ` F ) @.
      signhtv.j @e |- J = ( ( T ` F ) ` ( N - 2 ) ) @.
      signhtv.k @e |- K = ( ( T ` H ) ` ( N - 1 ) ) @.
      @( Lemma for ~ signwlem @)
      signhtv @p |- ( ( ( F e. ( Word RR \ { (/) } ) /\ ( F ` 0 ) =/= 0 )
        /\ ( F ` ( N - 1 ) ) = 0 ) -> J = K ) @=
        ? @.
    @}

    @( The rule of signs for words : value of the coefficient word for a
       monomial with one positive root ` C `  (Contributed by Thierry Arnoux,
       28-Sep-2018.) @)
    signwlem0g @p |- ( ( ( K e. RR /\ C e. RR+ ) /\ F = <" K "> ) ->
      H = <" -u ( K x. C ) K "> ) @=
      ( co cr wcel crp cs1 wceq cc0 cconcat cmul cofc cmin cof cneg oveq2 oveq1
      cs2 oveq1d oveq12d eqtrid adantl df-s2 eqcomi a1i simpl s1cld simpr rpred
      wa ofcccat ofcs1 syldan syl2anc recnd mul02d s1eqd eqtrd eqtr4di remulcld
      0re ofs2 syl22anc df-neg subid1d s2eqd 3eqtrd adantr ) JUAUBZAUCUBZVGZHJU
      DZUEZVGIUFUDZWIUGTZWIWKUGTZAUHUIZTZUJUKZTZJAUHTZULZJUOZWJIWQUEWHWJIWKHUGT
      ZHWKUGTZAWNTZWPTWQSWJXAWLXCWOWPHWIWKUGUMWJXBWMAWNHWIWKUGUNUPUQURUSWHWQWTU
      EWJWHWQUFJUOZWRUFUOZWPTZUFWRUJTZJUFUJTZUOZWTWHWLXDWOXEWPWLXDUEWHXDWLUFJUT
      VAVBWHWOWIAWNTZWKAWNTZUGTZXEWHUHUAUAWIWKAWHJUAWFWGVCZVDWHUFUAUFUAUBZWHVRV
      BZVDWHAWFWGVEVFZVHWHXLWRUDZWKUGTXEWHXJXQXKWKUGWFWGAUAUBZXJXQUEXPJAUHUAUAV
      IVJWHXKUFAUHTZUDZWKWHXNXRXKXTUEXOXPUFAUHUAUAVIVKWHXSUFWHAWHAXPVLVMVNVOUQW
      RUFUTVPVOUQWHXNWFWRUAUBXNXFXIUEXOXMWHJAXMXPVQXOUFJWRUFUJUAUAVSVTWHXGXHWSJ
      XGWSUEWHWSXGWRWAVAVBWHJWHJXMVLWBWCWDWEVO @.

    @( The rule of signs for words : change of signs for a monomial with one
       positive root ` C ` .  (Contributed by Thierry Arnoux, 28-Sep-2018.) @)
    signwlem0gv @p |- ( ( K e. ( RR \ { 0 } ) /\ C e. RR+ /\ F = <" K "> )
      -> ( V ` H ) = 1 ) @=
      ( cc0 cr csn cdif wcel crp cs1 wceq w3a cfv cneg cmul co cconcat chash c1
      clt wbr cif caddc cs2 simp1 eldifad simp2 simp3 signwlem0g syl21anc df-s2
      cmin eqtrdi fveq2d cword c0 wne renegcld s1cld s1nz a1i neneqd elsng syl
      wb mtbird eldifd s1fv recnd wa eldifsn sylib simprd negne0d eqnetrd rpred
      remulcld signsvfn signsvf1 csgn signstf0 s1len 1m1e0 fveq12d sgnclre 3syl
      oveq1d eqtrd eqeltrd sgnmul syl2anc cxr sgnsgn sgnmulrp2 oveq12d mulneg1d
      rexrd msqgt0d lt0neg2d mpbid sgnn 3eqtr3d 3eqtrd sgnnbi iftrue 0p1e1 ) JU
      ATUBZUCUDZAUEUDZHJUFUGZUHZIKUIJUJZUFZJAUKULZUFUMULZKUIZYIKUIZYIUNUIZUOVHU
      LZYICUIZUIZYJUKULZTUPUQZUOTURZUSULZUOYGIYKKYGIYHYJUTZYKYGJUAUDZYEYFIUUBUG
      YGJUAYCYDYEYFVAZVBZYDYEYFVCZYDYEYFVDABCDEFGHIJKLMNOPQRSVEVFYHYJVGVIVJYGYI
      UAVKZVLUBZUCUDTYIUIZTVMYJUAUDZYLUUAUGYGYIUUGUUHYGYHUAYGJUUEVNZVOZYGYIUUHU
      DZYIVLUGZYGYIVLYIVLVMYGYHVPVQVRYGYIUUGUDUUMUUNWAUULYIVLUUGVSVTWBWCYGUUIYH
      TYGYHUAUDZUUIYHUGUUKYHUAWDVTYGJYGJUUEWEZYGUUCJTVMZYGYDUUCUUQWFUUDJUATWGWH
      WIZWJWKYGJAUUEYGAUUFWLWMZBCDEFGYIYJKLMNOPQRWNVFYGUUATUOUSULUOYGYMTYTUOUSY
      GUUOYMTUGUUKBCDEFGYHKLMNOPQRWOVTYGYSYTUOUGYGYRWPUIZUOUJZUGZYSYGUUTYQWPUIZ
      YJWPUIZUKULZYHWPUIZJWPUIZUKULZUVAYGYQUAUDUUJUUTUVEUGYGYQUVFUAYGYQTUVFUFZU
      IZUVFYGYOTYPUVIYGUUOYPUVIUGUUKBCDEFGYHKLMNOPQRWQVTYGYOUOUOVHULTYGYNUOUOVH
      YNUOUGYGYHWRVQXCWSVIWTYGUUOUVFUAUDZUVJUVFUGUUKYHXAZUVFUAWDXBXDZYGUUOUVKUU
      KUVLVTXEZUUSYQYJXFXGYGUVCUVFUVDUVGUKYGUVCUVFWPUIZUVFYGYQUVFWPUVMVJYGYHXHU
      DUVOUVFUGYGYHUUKXMYHXIVTXDYGUUCYEUVDUVGUGUUEUUFJAXJXGXKYGYHJUKULZWPUIZJJU
      KULZUJZWPUIZUVHUVAYGUVPUVSWPYGJJUUPUUPXLVJYGUUOUUCUVQUVHUGUUKUUEYHJXFXGYG
      UVSXHUDUVSTUPUQZUVTUVAUGYGUVSYGUVRYGJJUUEUUEWMZVNXMYGTUVRUPUQUWAYGJUUEUUR
      XNYGUVRUWBXOXPUVSXQXGXRXSYGYRXHUDUVBYSWAYGYRYGYQYJUVNUUSWMXMYRXTVTXPYSUOT
      YAVTXKYBVIXS @.

    @( The rule of signs for words : initial step.  (Contributed by Thierry
       Arnoux, 28-Sep-2018.) @)
    signwlem0 @p |- ( ( K e. ( RR \ { 0 } ) /\ C e. RR+ /\ F = <" K "> )
      -> ( ( V ` F ) < ( V ` H )  /\ -. 2 || ( ( V ` H ) - ( V ` F ) ) ) ) @=
      ( c2 cr cc0 csn cdif wcel crp cs1 wceq w3a cfv clt cmin co cdvds wn c1
      wbr 0lt1 simp3 fveq2d simp1 eldifad signsvf1 syl eqtrd signwlem0gv mpbiri
      breq12d cz 2z iddvds ax-mp caddc wb 1z oddp1even 1p1e2 breq2i bitri mpbir
      ax-1cn subid1i notbii oveq12d breq2d notbid jca ) JUAUBUCZUDUEZAUFUEZHJUG
      ZUHZUIZHKUJZIKUJZUKUQZTWOWNULUMZUNUQZUOZWMWPUBUPUKUQURWMWNUBWOUPUKWMWNWKK
      UJZUBWMHWKKWIWJWLUSUTWMJUAUEWTUBUHWMJUAWHWIWJWLVAVBBCDEFGJKLMNOPQRVCVDVEZ
      ABCDEFGHIJKLMNOPQRSVFZVHVGWMWSTUPUBULUMZUNUQZUOZXETUPUNUQZUOZXGTTUNUQZTVI
      UEXHVJTVKVLXGTUPUPVMUMZUNUQZXHUPVIUEXGXJVNVOUPVPVLXITTUNVQVRVSVTXDXFXCUPT
      UNUPWAWBVRWCVTWMWRXDWMWQXCTUNWMWOUPWNUBULXBXAWDWEWFVGWG @.

    @{
      signs.g @e |- G =
        ( ( <" 0 "> ++ E ) oF - ( ( E ++ <" 0 "> ) oFC x. C ) ) @.
      signs.n @e |- N = ( # ` E ) @.
      signs.j @e |- Z = ( E ` ( N - 1 ) ) @.

      signwlem.1 @e |- ( ph -> E e. ( Word RR \ { (/) } ) ) @.
      signwlem.2 @e |- ( ph -> ( E ` 0 ) =/= 0 ) @.
      signwlem.3 @e |- ( ph -> F = ( E ++ <" K "> ) ) @.
      signwlem.4 @e |- ( ph -> K e. RR ) @.
      signwlem.5 @e |- ( ph -> C e. RR+ ) @.
      @( The words with an additional positive root, ` G ` and ` H ` , have a
         common subword. @)
      signwlems @p |- ( ph -> ( G |` ( 0 ..^ N ) ) = ( H |` ( 0 ..^ N ) ) ) @=
        ? @.

      @( Decompose ` G ` into highest letter and common subword. @)
      signwlemg @p |- ( ph -> G = ( ( G |` ( 0 ..^ N ) ) ++ <" Z "> ) ) @=
        ? @.

      @( Decompose ` H ` into highest 2 letters and common subword. @)
      signwlemh @p |- ( ph -> H = ( ( G |` ( 0 ..^ N ) ) ++
        <" ( Z - ( K x. C ) ) K "> ) ) @=
        ? @.

      @( Main Lemma for fhe rule of signs : multiplying by a polynomial
         ` ( x .- C ) ` has the same effect on words of length ` ( N + 1 ) ` .
         (Contributed by Thierry Arnoux, 30-Sep-2018.) @)
      signwlem @p |- ( ph -> ( ( ( V ` H ) - ( V ` G ) )
        - ( ( V ` F ) - ( V ` E ) ) ) e. { 0 , 2 } ) @=
        ( cfv cmin co cc0 c2 wcel cmul wceq wa cn0 cr wf a1i cs1 cconcat c0 syl
        syl2anc eqeltrd signshwrd ffvelcdmd adantr nn0cnd cfzo cres simpr
        oveq1d
        cs2 cc recnd mul02d eqtrd oveq2d c1 chash wrdf cn wne eldifsn sylib cfn
        wb wrdfin hashnncl 3syl mpbird eqeltrid eqtrdi cfz caddc sselid eqtr4di
        eleqtrrd s1cld 0re syl3anc fveq2d jca sylibr signlem0 subeq0bd eqeltrdi
        oveq12d adantlr simpll wo biimpa imp remulcld ad2antrr mulne0d syl21anc
        mulcld clt simplll simplr cneg msqgt0d mulassd mpbid eqtr3d eqcomd csgn
        wbr eqid rexrd mpjaodan pm2.61dane cpr signsvvf crp eldifad s1cl ccatcl
        cword csn rpred cdif simprd fzo0end oveq2i eleqtrdi subid1d s2eqd df-s2
        signwlemh cop csubstr fzssp1 hashcl eluzfz2 nn0uz eleq2s 4syl signshlen
        cuz oveq1i swrd0valOLD swrdcl eqeltrrd ccatass signwlemg signshnz
        signshn0
        3eqtr4d eqtr4d ffvelcdm sylancr s1eqd subidi c0ex prid1 wn df-ne
        mul0ord
        wi df-or biimtrid necon1d resubcld signstf fzossfz cz nnzd fzval3
        eleqtrd
        0cn signstlen rpne0 necomd neeq1d subne0d signstfvneq0 pm2.21d mulneg2d
        neneqd w3a rpgt0 mulgt0d breqtrd lt0neg2d eqbrtrd 3jca
        swrd0lenOLD signhv0
        df-neg ccatlen eqcomi s1len oveq12i 3eqtrd lbfzo0 fveq1d eqnetrd mulne0
        peano2nnd ccatval1 syl22anc negne0d fvres cvv signstres sylancl fveq12d
        signlem3 sylancom eqtr3id signstfveq0 signhtv sgnmul sgnmulrp2 mulneg1d
        sgnclre sgnneg 3eqtr2rd negcon1ad ax-1cn cxr sgnnbi sgnpbi signsvtp 2cn
        subid1i 2re elexi prid2 signlem4 negeqd signsvtn 1m1e0 lttri2d ltmul1dd
        mulcomd 3brtr3d ltned mulne0bad lttrd posdifd subdird breqtrrd signlem2
        ovex mpdan signsvfnn signsvfpn signlem1 elpr ) ALOUMZKOUMZUNUOZJOUMZIOU
        MZUNUOZUNUOZUPUQUUAZURZQMUSUOZUPAVWIUPUTZVAZVWHMUPAMUPUTZVWHVWJAVWLVAZV
        WFUPVWGVWMVWFUPUPUNUOZUPVWMVWBUPVWEUPUNVWMVVTVWAVWMVVTAVVTVBURVWLAVCUUG
        ZVBLOVWOVBOVDZACDEFGHOPRSTUAUBUCUUBZVEAJVWOURZBUUCURZLVWOURAJIMVFZVGUOZ
        VWOUJAIVWOURZVWTVWOURZVXAVWOURAIVWOVHUUHZUHUUDZAMVCURZVXCUKMVCUUEVIZVCI
        VWTUUFVJVKZULBCDEFGHJLOPRSTUAUBUCUDVLVJVMVNVOVWMVVTKUPVFZVGUOZOUMZVWAVW
        MLVXJOVWMLKUPNVPUOZVQZQVFZVGUOZVXIVGUOZVXJVWMVXMQMBUSUOZUNUOZMVTZVGUOZV
        XMVXNVXIVGUOZVGUOZLVXPVWMVXSVYAVXMVGVWMVXSQUPVTVYAVWMVXRMQUPVWMVXRQUPUN
        UOQVWMVXQUPQUNVWMVXQUPBUSUOZUPVWMMUPBUSAVWLVRZVSVWMBABWAURZVWLABABULUUI
        ZWBZVNWCWDWEVWMQAQWAURZVWLAQAQNWFUNUOZIUMZVCUGAUPIWGUMZVPUOZVCVYIIAVXBV
        YLVCIVDVXEVCIWHVIAVYIVXLVYLANWIURVYIVXLURZANVYKWIUFAVYKWIURZIVHWJZAVXBV
        YOAIVWOVXDUUJZURZVXBVYOVAUHIVWOVHWKWLUUKAVXBIWMURZVYNVYOWNVXEVCIWOZIWPW
        QWRZWSZNUULVIZNVYKUPVPUFUUMUUNVMWSZWBZVNUUOWDVYDUUPQUPUUQWTWEALVXTUTVWL
        ABCDEFGHIJKLMNOPQRSTUAUBUCUDUEUFUGUHUIUJUKULUURZVNAVXPVYBUTZVWLAVXMVWOU
        RZVXNVWOURVXIVWOURWUFAKUPNUUSUUTUOZVXMVWOAKVWOURZNUPKWGUMZXAUOZURZWUHVX
        MUTAVXBVWSWUIVXEULBCDEFGHIKOPRSTUAUBUCUEVLVJZANUPNWFXBUOZXAUOZWUKAUPNXA
        UOZWUONUPNUVAAVXBVYRNVBURNWUPURZVXEVYSVYRNVYKVBUFIUVBWSWUQNUPUVHUMVBUPN
        UVCUVDUVEUVFXCAWUJWUNUPXAAWUJVYKWFXBUOZWUNAVXBVWSWUJWURUTVXEULBCDEFGHIK
        OPRSTUAUBUCUEUVGVJNVYKWFXBUFUVIXDZWEXEZVCKNUVJVJZAWUIWUHVWOURWUMVCKUPNU
        VKVIUVLZAQVCWUCXFAUPVCUPVCURZAXGVEZXFVCVXMVXNVXIUVMXHVNUVQVWMKVXOVXIVGA
        KVXOUTVWLABCDEFGHIJKLMNOPQRSTUAUBUCUDUEUFUGUHUIUJUKULUVNZVNVSUVRXIAVXKV
        WAUTZVWLAKVYPURZUPKUMUPWJZWVFAWUIKVHWJZVAWVGAWUIWVIWUMAVXBVWSWVIVXEULBC
        DEFGHIKOPRSTUAUBUCUEUVOVJXJKVWOVHWKXKZAVXBVWSWVHVXEULBCDEFGHIKOPRSTUAUB
        UCUEUVPVJZCDEFGHKOPRSTUAUBUCXLVJVNWDXMVWMVWCVWDAVWCWAURZVWLAVWCAVWPVWRV
        WCVBURVWQVXHVWOVBJOUVSUVTVOZVNVWMVWCIVXIVGUOZOUMZVWDVWMJWVNOVWMJVXAWVNA
        JVXAUTVWLUJVNVWMVWTVXIIVGVWMMUPVYDUWAWEWDXIAWVOVWDUTZVWLAVYQUPIUMZUPWJZ
        WVPUHUICDEFGHIOPRSTUAUBUCXLVJVNWDXMXOUPUWSUWBZWTUPUQUWCUWDZXNXPVWKMUPWJ
        ZVAAWWAQUPUTZVWHAVWJWWAXQVWKWWAVRVWKWWAWWBVWKQUPMUPQUPWJWWBUWEZVWKVWLQU
        PUWFVWKWWBVWLXRZWWCVWLUWHAVWJWWDAQMWUDAMUKWBZUWGXSWWBVWLUWIWLUWJUWKXTAW
        WAVAZWWBVAZVWHVXRVYIKDUMZUMZUSUOZUPWWGWWJUPUTZVWHWWGWWKVWHWWGWWJUPWWGVX
        RWWIWWFVXRWAURWWBWWFVXRAVXRVCURZWWAAQVXQWUCAMBUKVYFYAZUWLZVNWBVNWWGWWIA
        WWIVCURZWWAWWBAUPWWHWGUMZVPUOZVCVYIWWHAWUIWWHVWOURWWQVCWWHVDWUMCDEFGHKO
        PRSTUAUBUCUWMVCWWHWHWQAVYIUPWUNVPUOZWWQAVYIWUPWWRAVXLWUPVYIUPNUWNWUBXCA
        NUWOURWUPWWRUTANWUAUWPUPNUWQVIUWRZAWWPWUNUPVPAWWPWUJWUNAWUIWWPWUJUTWUMC
        DEFGHKOPRSTUAUBUCUWTVIWUSWDWEXEVMZYBWBWWGQVXQAVYHWWAWWBWUDYBAVXQWAURWWA
        WWBAMBWWEVYGYEZYBZWWGQVXQWJUPVXQWJZWWFWXCWWBWWFVXQUPWWFMBAMWAURZWWAWWEV
        NAVYEWWAVYGVNAWWAVRZABUPWJZWWAAVWSWXFULBUXAVIZVNYCUXBVNWWGQUPVXQWWFWWBV
        RZUXCWRUXDAWWBWWIUPWJZWWAAWWBVAZWVGWVHVYIUPWUJVPUOZURZWXIAWVGWWBWVJVNAW
        VHWWBWVKVNAWXLWWBAVYIWWRWXKWWSAWUJWUNUPVPWUSWEXEVNCDEFGHKVYIOPRSTUAUBUC
        UXEYDXPYCUXHUXFXTWWGWWJUPWJZVAWWJUPYFYPZVWHUPWWJYFYPZWWGWXNVWHWXMWWGWXN
        VAZVWFUQVWGWXPVWFUQUPUNUOZUQWXPVWBUQVWEUPUNWWGWXNAWWBMVXRUSUOZUPYFYPZUX
        IZVWBUQUTZWXPAWWBWXSAWWAWWBWXNYGZWWFWWBWXNYHWWGWXSWXNWWGWXRMVXQUSUOZYIZ
        UPYFWWGWXRMVXQYIZUSUOWYDWWGVXRWYEMUSWWGVXRUPVXQUNUOWYEWWGQUPVXQUNWXHVSV
        XQUXRXDZWEWWGMVXQAWXDWWAWWBWWEYBZWXBUXGWDWWGUPWYCYFYPWYDUPYFYPWWGUPMMUS
        UOZBUSUOWYCYFWWGWYHBWWGMMAVXFWWAWWBUKYBZWYIYAABVCURZWWAWWBVYFYBZWWGMWYI
        WWFWWAWWBWXEVNYJAUPBYFYPZWWAWWBAVWSWYLULBUXJVIYBUXKWWGMMBWYGWYGAVYEWWAW
        WBVYGYBYKUXLWWGWYCWWGMVXQWYIWWGMBWYIWYKYAZYAUXMYLUXNZVNUXOACDEFGHVXMKLW
        WIOPMVXRQRSTUAUBUCUKWWNWUCWVEWUEAWUGVXMVHWJZVAVXMVYPURAWUGWYOWVBAVXMWGU
        MZWIURZWYOAWYPNWIAWUHWGUMZWYPNAWUHVXMWGWVAXIAWUIWULWYRNUTWUMWUTVCKNUXPV
        JYMZWUAVKAWUGVXMWMURWYQWYOWNWVBVCVXMWOVXMWPWQYLXJVXMVWOVHWKXKZAUPLUMZUP
        JUMZBUSUOZYIZUPAVWRXUAXUDUTVXHBCDEFGHJLOPRSTUAUBUCUDUXQVIAXUCAXUBBAXUBA
        UPJWGUMZVPUOZVCUPJAVWRXUFVCJVDVXHVCJWHVIAXUEWIURUPXUFURAXUEWUNWIAXUEVXA
        WGUMZVYKVWTWGUMZXBUOZWUNAJVXAWGUJXIAVXBVXCXUGXUIUTVXEVXGVCIVWTUXSVJXUIW
        UNUTAVYKNXUHWFXBNVYKUFUXTMUYAUYBVEUYCANWUAUYHVKXUEUYDXKVMWBZVYGYEAXUBWA
        URXUBUPWJVYEWXFXUCUPWJXUJAXUBWVQUPAXUBUPVXAUMZWVQAUPJVXAUJUYEAVXBVXCUPV
        YLURZXUKWVQUTVXEVXGAVYNXULVYTVYKUYDXKVCIVWTUPUYIXHWDUIUYFVYGWXGXUBBUYGU
        YJUYKUYFZAVYIWWHVXLVQZUMZWWIWYPWFUNUOZVXMDUMZUMAVYMXUOWWIUTWUBVYIVXLWWH
        UYLVIAVYIXUPXUNXUQAWUIVXLUYMURXUNXUQUTWUMUPNVPVVNVXLCDEFGHKOPRSTUAUBUCU
        YNUYOANWYPWFUNAWYPNWYSYNVSUYPYMZUYQUYRWXPVWCVWDWXPAWVLWYBWVMVIWXPAUPMVY
        IIDUMZUMZUSUOZYFYPZVWCVWDUTWYBWXPXVAYOUMZWFUTZXVBWXPXVCWWJYOUMZYIZWFWWG
        XVCXVFUTZWXNWWGXVCMYOUMZXUTYOUMZUSUOZXVFWWGVXFXUTVCURZXVCXVJUTWYIWWGXUT
        WWIVCWWGAWWBXUTWWIUTAWWAWWBXQZWXHWXJXUTNUQUNUOXUSUMZWWIWXJVYQWVRVYJUPUT
        ZXUTXVMUTAVYQWWBUHVNZAWVRWWBUIVNZWXJVYJQUPUGAWWBVRUYSZCDEFGHINOPRSTUAUB
        UCUFUYTYDWXJVYQWVRXVNXVMWWIUTXVOXVPXVQBCDEFGHIKXVMWWINOPRSTUAUBUCUEUFXV
        MYQWWIYQVUAYDWDVJZWWGAWWOXVLWWTVIZVKZMXUTVUBVJWWGXVJVXQYOUMZWWIYOUMZUSU
        OZXVFWWGXVHXWAXVIXWBUSWWGXWAXVHWWGVXFVWSXWAXVHUTWYIWWGAVWSXVLULVIMBVUCV
        JYNWWGXUTWWIYOXVRXIXOWWGXVFXWCWWGXWCXVEWWGXWAXWBWWGXWAWWGAVXQVCURZXWAVC
        URXVLWWMVXQVUEWQWBZWWGXWBWWGWWOXWBVCURXVSWWIVUEVIWBZYEWWGXVEVXRYOUMZXWB
        USUOZXWAYIZXWBUSUOXWCYIWWGAXVEXWHUTZXVLAWWLWWOXWJWWNWWTVXRWWIVUBVJVIWWG
        XWIXWGXWBUSWWGWYEYOUMZXWIXWGWWGXWDXWKXWIUTWYMVXQVUFVIWWGWYEVXRYOWWGVXRW
        YEWYFYNXIYMVSWWGXWAXWBXWEXWFVUDVUGVUHYNWDWDZVNWXPWFXVEWFWAURWXPVUIVEWXP
        XVEWFYIZWXPXVEXWMUTZWXNWWGWXNVRWXPWWJVUJURZXWNWXNWNWWGXWOWXNWWGWWJWWGVX
        RWWIWWGAWWLXVLWWNVIXVSYAYRZVNWWJVUKVIWRYNVUHWDWXPXVAVUJURZXVDXVBWNWXPXV
        AWXPMXUTWXPAVXFWYBUKVIWWGXVKWXNXVTVNYAYRXVAVULVIYLAMXUTCDEFGHIJNOPRSTUA
        UBUCUHUIUJUKUFXUTYQZVUMVJXMXOUQVUNVUOZWTUPUQUQVCVUPVUQVURZXNXPWWGWXOVWH
        WXMWWGWXOVAZVWFUPVWGXXAVWFWFWFUNUOZUPXXAVWBWFVWEWFUNWWGWXOWXTVWBWFUTZXX
        AAWWBWXSAWWAWWBWXOYGZWWFWWBWXOYHWWGWXSWXOWYNVNUXOACDEFGHVXMKLWWIOPMVXRQ
        RSTUAUBUCUKWWNWUCWVEWUEWYTXUMXURVUSUYRXXAAXVAUPYFYPZVWEWFUTXXDXXAXVCXWM
        UTZXXEXXAXVCXVFXWMWWGXVGWXOXWLVNXXAXVEWFXXAXVEWFUTZWXOWWGWXOVRXXAXWOXXG
        WXOWNWWGXWOWXOXWPVNWWJVULVIWRVUTWDXXAXWQXXFXXEWNWWGXWQWXOWWGXVAWWGMXUTW
        YIXVTYAYRVNXVAVUKVIYLAMXUTCDEFGHIJNOPRSTUAUBUCUHUIUJUKUFXWRVVAVJXOVVBWT
        WVTXNXPWWFWXMWXNWXOXRZWWBAWXMXXHWWAAWXMXXHAWWJUPAVXRWWIWWNWWTYAWVDVVCXS
        XPXPYSYTYDYTAVWIUPWJZVAVWIUPYFYPZVWHUPVWIYFYPZAXXJVWHXXIAXXJVAZVWFUPVWG
        XXLVWFXXBUPXXLVWBWFVWEWFUNXXLUPVXRQUSUOZYFYPXXCXXLUPQQUSUOZVXQQUSUOZUNU
        OZXXMYFXXLXXOXXNYFYPZUPXXPYFYPZXXLXXOUPXXNXXLVXQQXXLMBAVXFXXJUKVNZAWYJX
        XJVYFVNYAAQVCURXXJWUCVNZYAWVCXXLXGVEZXXLQQXXTXXTYAXXLVWIBUSUOZVYCXXOUPY
        FXXLVWIUPBXXLQMXXTXXSYAZXYAAVWSXXJULVNAXXJVRZVVDAXYBXXOUTXXJAXYBQVXQUSU
        OXXOAQMBWUDWWEVYGYKAQVXQWUDWXAVVEWDVNXXLBAVYEXXJVYGVNWCVVFXXLQXXTXXLQMA
        VYHXXJWUDVNAWXDXXJWWEVNXXLVWIUPXYCXYDVVGVVHYJVVIAXXQXXRWNXXJAXXOXXNAVXQ
        QWWMWUCYAAQQWUCWUCYAVVJVNYLAXXMXXPUTXXJAQVXQQWUDWXAWUDVVKVNVVLACDEFGHVX
        MKLOPMVXRQRSTUAUBUCUKWWNWUCWVEWUEWYTXUMVVMVVOAMQCDEFGHIJNOPRSTUAUBUCUHU
        IUJUKUFUGVVPXOVVBWTWVTXNXPAXXKVWHXXIAXXKVAZVWBUPUTZVWHWYAXYEXYFVAZVWFUP
        VWGXYGVWFVWNUPXYGVWBUPVWEUPUNXYEXYFVRXYEVWEUPUTZXYFXYEVWCVWDAWVLXXKWVMV
        NAMQCDEFGHIJNOPRSTUAUBUCUHUIUJUKUFUGVVQXMZVNXOWVSWTWVTXNXYEWYAVAZVWFUQV
        WGXYJVWFWXQUQXYJVWBUQVWEUPUNXYEWYAVRXYEXYHWYAXYIVNXOXWSWTXWTXNXYEVWBVWG
        URXYFWYAXRACDEFGHVXMKLOPMVXRQRSTUAUBUCUKWWNWUCWVEWUEWYTXUMVVRVWBUPUQVVT
        VWAUNVVNVVSWLYSXPAXXIXXJXXKXRAVWIUPAQMWUCUKYAWVDVVCXSYSYT @.

      signwlemn.1 @e |- ( ph -> ( V ` E ) < ( V ` G ) ) @.
      signwlemn.2 @e |- ( ph -> -. 2 || ( ( V ` G ) - ( V ` E ) ) ) @.
      @( The rule of signs for words : induction step.  (Contributed by Thierry
         Arnoux, 27-Sep-2018.) @)
      signwlemn @p |- ( ph
        -> ( ( V ` F ) < ( V ` H )  /\ -. 2 || ( ( V ` H ) - ( V ` F ) ) ) ) @=
        ( cfv cr cword cn0 wf signsvvf a1i c0 csn eldifad ffvelcdmd cconcat
        wcel
        cs1 s1cl syl ccatcl syl2anc eqeltrd crp signshwrd clt wbr cmin cdvds
        co c2 wn jca chash c1 eqid signwlem signslema ) AIOUOZJOUOKOUOZLOUOAUPU
        QZURIOWKUROUSACDEFGHOPRSTUAUBUCUTVAZAIWKVBVCUHVDZVEAWKURJOWLAJIMVHZVFVT
        ZWKUJAIWKVGZWNWKVGZWOWKVGWMAMUPVGWQUKMUPVIVJUPIWNVKVLVMZVEAWKURKOWLAWPB
        VNVGZKWKVGWMULBCDEFGHIKOPRSTUAUBUCUEVOVLVEAWKURLOWLAJWKVGWSLWKVGWRULBCD
        EFGHJLOPRSTUAUBUCUDVOVLVEAWIWJVPVQWAWJWIVRVTVSVQWBUMUNWCABCDEFGHIJKLMIW
        DUOZOPWTWEVRVTIUOZRSTUAUBUCUDUEWTWFXAWFUHUIUJUKULWGWH @.
    @}

    @{
      @d e f k C @.  @d e f k V @.  @d f F @.  @d f H @.
      @( The rule of signs for words : multiplying by a polynomial
         ` ( x .- C ) ` changes the parity of the number of sign changes.
         (Contributed by Thierry Arnoux, 27-Sep-2018.) @)
      signw @p |- ( ( F e. ( Word RR \ { (/) } ) /\ ( F ` 0 ) =/= 0 /\ C e. RR+
      ) -> ( ( V ` F ) < ( V ` H )  /\ -. 2 || ( ( V ` H ) - ( V ` F ) ) ) ) @=
        ( cc0 co ve vk cr cword c0 csn cdif cfv wne crp w3a clt wbr c2 cdvds
        wcel cmin wn simp1 eldifad eldifsn sylib simprd simp2 simp3 cs1 cconcat
        wa cv cmul cofc cof wceq neeq1 fveq1 neeq1d 3anbi12d imbi1d fveq2 oveq2
        oveq1 oveq1d oveq12d fveq2d breq12d breq2d notbid anbi12d imbi12d neirr
        eqtr4di con3i ax-mp pm2.21i simpllr simpr s1cl ccatlid 3syl fveq1d s1fv
        wi eqtrd syl simplr2 eqnetrrd jca sylibr simplr3 eqid signwlem0 syl3anc
        adantllr simplll velsn necon3bbii chash cfzo s1cld hashgt0 syl2anc cz
        wb
        eldifd 0z cfn wrdfin hashcl fzolb2 sylancr mpbird ccatval1 3jca simp-4r
        nn0zd mpd c1 simp11 simpl2 ex 3adant3 eqidd simp13 signwlemn pm2.61dane
        simp3l simp3r wrdind imp syl13anc ) HUCUDZUEUFZUGZUPZSHUHZSUIZAUJUPZUKZ
        HUUKUPZHUEUIZUUPUUQHJUHZIJUHZULUMZUNUVBUVAUQTZUOUMZURZVHZUURHUUKUULUUNU
        UPUUQUSZUTUURUUSUUTUURUUNUUSUUTVHUVHHUUKUEVAVBVCUUNUUPUUQVDUUNUUPUUQVEU
        USUUTUUPUUQUKZUVGDVIZUEUIZSUVJUHZSUIZUUQUKZUVJJUHZSVFZUVJVGTZUVJUVPVGTZ
        AVJVKZTZUQVLZTZJUHZULUMZUNUWCUVOUQTZUOUMZURZVHZXBUEUEUIZSUEUHZSUIZUUQUK
        ZUWHXBUAVIZUEUIZSUWMUHZSUIZUUQUKZUWMJUHZUVPUWMVGTZUWMUVPVGTZAUVSTZUWATZ
        JUHZULUMZUNUXCUWRUQTZUOUMZURZVHZXBZUWMUBVIZVFZVGTZUEUIZSUXLUHZSUIZUUQUK
        ZUXLJUHZUVPUXLVGTZUXLUVPVGTZAUVSTZUWATZJUHZULUMZUNUYBUXQUQTZUOUMZURZVHZ
        XBZUVIUVGXBDUAUBHUCUVJUEVMZUVNUWLUWHUYIUVKUWIUVMUWKUUQUVJUEUEVNUYIUVLUW
        JSSUVJUEVOVPVQVRUVJUWMVMZUVNUWQUWHUXHUYJUVKUWNUVMUWPUUQUVJUWMUEVNUYJUVL
        UWOSSUVJUWMVOVPVQUYJUWDUXDUWGUXGUYJUVOUWRUWCUXCULUVJUWMJVSZUYJUWBUXBJUY
        JUVQUWSUVTUXAUWAUVJUWMUVPVGVTUYJUVRUWTAUVSUVJUWMUVPVGWAWBWCWDZWEUYJUWFU
        XFUYJUWEUXEUNUOUYJUWCUXCUVOUWRUQUYLUYKWCWFWGWHWIUVJUXLVMZUVNUXPUWHUYGUY
        MUVKUXMUVMUXOUUQUVJUXLUEVNUYMUVLUXNSSUVJUXLVOVPVQUYMUWDUYCUWGUYFUYMUVOU
        XQUWCUYBULUVJUXLJVSZUYMUWBUYAJUYMUVQUXRUVTUXTUWAUVJUXLUVPVGVTUYMUVRUXSA
        UVSUVJUXLUVPVGWAWBWCWDZWEUYMUWFUYEUYMUWEUYDUNUOUYMUWCUYBUVOUXQUQUYOUYNW
        CWFWGWHWIUVJHVMZUVNUVIUWHUVGUYPUVKUUTUVMUUPUUQUVJHUEVNUYPUVLUUOSSUVJHVO
        VPVQUYPUWDUVCUWGUVFUYPUVOUVAUWCUVBULUVJHJVSZUYPUWBIJUYPUWBUVPHVGTZHUVPV
        GTZAUVSTZUWATIUYPUVQUYRUVTUYTUWAUVJHUVPVGVTUYPUVRUYSAUVSUVJHUVPVGWAWBWC
        RWKWDZWEUYPUWFUVEUYPUWEUVDUNUOUYPUWCUVBUVOUVAUQVUAUYQWCWFWGWHWIUWLUWHUW
        IURUWLURUEWJUWLUWIUWIUWKUUQUSWLWMWNUWMUUKUPZUXJUCUPZVHZUXIUYHVUDUXIVHZU
        XPUYGVUEUXPVHZUYGUWMUEVUDUXPUWMUEVMZUYGUXIVUDUXPVHZVUGVHZUXJUCSUFUGUPZU
        UQUXLUXKVMUYGVUIVUCUXJSUIZVHVUJVUIVUCVUKVUBVUCUXPVUGWOZVUIUXNUXJSVUIUXN
        SUXKUHZUXJVUISUXLUXKVUIUXLUEUXKVGTZUXKVUIUWMUEUXKVGVUHVUGWPWBVUIVUCUXKU
        UKUPZVUNUXKVMVULUXJUCWQUCUXKWRWSXCZWTVUIVUCVUMUXJVMVULUXJUCXAXDXCUXMUXO
        UUQVUDVUGXEXFXGUXJUCSVAXHUXMUXOUUQVUDVUGXIVUPABCDEFGUXLUYAUXJJKLMNOPQUY
        AXJZXKXLXMVUFUWNVHZUWMUUMUPZUWPUUQUKZVUCUXHUYGVUDUXPUWNVUTUXIVUHUWNVHZV
        USUWPUUQVVAUWMUUKUULVUBVUCUXPUWNXNZVVAUWNUWMUULUPZURVUHUWNWPZVVCUWMUEUA
        UEXOXPXHYDVVAUXNUWOSVVAVUBVUOSSUWMXQUHZXRTUPZUXNUWOVMVVBVVAUXJUCVUBVUCU
        XPUWNWOXSVVAVVFSVVEULUMZVVAVUBUWNVVGVVBVVDUWMUUKXTYAVVASYBUPVVEYBUPZVVF
        VVGYCYEVVAVUBUWMYFUPZVVHVVBUCUWMYGVVIVVEUWMYHYOWSSVVEYIYJYKUCUWMUXKSYLX
        LUXMUXOUUQVUDUWNXEXFZUXMUXOUUQVUDUWNXIZYMXMVUBVUCUXIUXPUWNYNVURUWQUXHVU
        RUWNUWPUUQVUDUXPUWNUWNUXIVVDXMVUDUXPUWNUWPUXIVVJXMVUDUXPUWNUUQUXIVVKXMY
        MVUDUXIUXPUWNWOYPVUTVUCUXHUKZABCDEFGUWMUXLUXBUYAUXJVVEJKVVEYQUQTUWMUHZL
        MNOPQVUQUXBXJVVEXJVVMXJVUSUWPUUQVUCUXHYRVUTVUCUWPUXHVUSUWPUUQVUCYSUUAVV
        LUXLUUBVUTVUCUXHVDVUSUWPUUQVUCUXHUUCVUTVUCUXDUXGUUFVUTVUCUXDUXGUUGUUDXL
        UUEYTYTUUHUUIUUJ @.
    @}
  $)

$( Lines 773984-774046. $)
$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Sign changes in a polynomial with real coefficients
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

$(
  @{
    signs.p @e |- .+^ = ( a e. { -u 1 , 0 , 1 } , b e. { -u 1 , 0 , 1 }
      |-> if ( b = 0 , a , b ) ) @.
    signs.w @e |- W = { <. ( Base ` ndx ) , { -u 1 , 0 , 1 } >. ,
      <. ( +g ` ndx ) , .+^ >. } @.
    signs.t @e |- T = ( w e. Word RR |-> ( n e. ( 0 ..^ ( # ` w ) ) |->
      ( W gsum ( i e. ( 0 ..^ n ) |-> ( sgn ` ( w ` i ) ) ) ) ) ) @.
    signs.u @e |- U = ( w e. Word RR |-> sum_ j e. ( 1 ..^ ( # ` w ) )
      if ( ( ( T ` w ) ` j ) =/= ( ( T ` w ) ` ( j - 1 ) ) , 1 , 0 ) ) @.
    signs.v @e |- V = ( f e. ( Poly ` RR ) |->
      ( U ` ( ( coeff ` f ) |` ( 0 ... ( deg ` f ) ) ) ) ) @.

    @( Sign changes for a polynomial.  (Contributed by Thierry Arnoux,
       20-Sep-2018.) @)
    signsvf @p |- V : ( Poly ` RR ) --> NN0 @=
      ? @.

    @( Sign changes for a polynomial.  (Contributed by Thierry Arnoux,
       20-Sep-2018.) @)
    signsvval @p |- ( F e. ( Poly ` RR )
      -> ( V ` F ) = ( U ` ( ( coeff ` F ) |` ( 0 ... ( deg ` F ) ) ) ) ) @=
      ? @.

    @( Multiplying a polynomial by ` Xp ` does not change the parity of the
       sign changes.  (Contributed by Thierry Arnoux, 20-Sep-2018.) @)
    signsmulx @p |- ( F e. ( ( Poly ` RR ) \ { 0p } )
      -> ( V ` ( F oF x. Xp ) ) = ( V ` F ) ) @=
      ? @.

    signs.z @e |- Z = ( ( `' F " { 0 } ) i^i RR+ ) @.
    signs.l @e |- L = ( ( V ` F ) - ( # ` Z ) ) @.

    @( Descartes's rule of signs, initial step.  @)
    signsz0 @p |- ( ( F e. ( ( Poly ` RR ) \ { 0p } ) /\ ( # ` Z ) = 0 )
      -> ( 0 <_ L /\ 2 || L ) ) @=
      ? @.

    @{
      signszn.y @e |- Y = ( ( `' G " { 0 } ) i^i RR+ ) @.
      signszn.k @e |- K = ( ( V ` G ) - ( # ` Y ) ) @.
      signszn.1 @e |- ( ( G e. ( ( Poly ` RR ) \ { 0p } )
        /\ ( # ` Y ) = N ) -> ( 0 <_ K /\ 2 || K ) ) @.
      @( Descartes's rule of signs, induction step.  @)
      signszn @p |- ( ( F e. ( ( Poly ` RR ) \ { 0p } )
        /\ ( # ` Z ) = ( N + 1 ) ) -> ( 0 <_ L /\ 2 || L ) ) @=
        ? @.
    @}

    @( Descartes's rule of signs.  The difference ` L ` between the number of
       changes of signs ` ( V `` F ) ` of a nonzero polynomial ` F ` and the
       number of nonnegative roots of ` F ` is positive and a multiple of 2.
       @)
    signs @p |- ( F e. ( ( Poly ` RR ) \ { 0p } ) -> ( 0 <_ L /\ 2 || L ) ) @=
      ? @.
  @}
$)

$( Lines 774080-774089. $)
$(
  @{
    divsqrtid.a @e |- ( ph -> A e. RR ) @.
    divsqrtid.1 @e |- ( ph -> 0 <_ A ) @.
    @( A real number divided by its square root.  (Contributed by Thierry
       Arnoux, 29-Dec-2021.) @)
    divsqrtid @p |- ( ph -> ( A / ( sqrt ` A ) ) = ( sqrt ` A ) ) @=
      ? @.
  @}
$)

$( Lines 776785-776890. $)
$(
  @{
    @( Lemma for * morley .  (Contributed by Thierry Arnoux, 5-Oct-2020.) @)
    morleylemrnea @p |- ( ph -> R =/= A ) @=
      ( wceq co wcel wa simpr citv cfv eqid wo wn pm2.46 syl neqned tglinerflx1
      adantr eqeltrd morleylemrneab pm2.65da ) AHBAHBUIZHBCKUJZUKZAVGULHBVHAVGU
      MABVHUKVGAIBCJJUNUOZKLVJUPMOPQABCADVHUKZBCUIZUQURVLURUBVKVLUSUTVAVBVCVDAV
      IURVGABCDEFGHIJKLMNOPQRSTUAUBUCUDUEUFUGUHVEVCVFVA @.

    @( Lemma for * morley .  (Contributed by Thierry Arnoux, 5-Oct-2020.) @)
    morleylemrneb @p |- ( ph -> R =/= B ) @=
      ( wceq co wcel wa simpr citv cfv eqid wo wn pm2.46 syl neqned tglinerflx2
      adantr eqeltrd morleylemrneab pm2.65da ) AHCAHCUIZHBCKUJZUKZAVGULHCVHAVGU
      MACVHUKVGAIBCJJUNUOZKLVJUPMOPQABCADVHUKZBCUIZUQURVLURUBVKVLUSUTVAVBVCVDAV
      IURVGABCDEFGHIJKLMNOPQRSTUAUBUCUDUEUFUGUHVEVCVFVA @.

    @{
      morleylem2.i @e |- I = ( Itv ` G ) @.
      morleylem2.m @e |- M = ( ( ( lInvG ` G ) ` ( R L B ) ) ` P ) @.
      morleylem2.n @e |- N = ( ( ( lInvG ` G ) ` ( R L A ) ) ` Q ) @.
      @( @)
      morleylemmaib @p |- ( ph -> M e. ( A I B ) ) @=
        ? @.

      @( Lemma for * morley @)
      morleylemanen @p |- ( ph -> A =/= N ) @=
        ? @.

      @( The  @)
      morleylem2 @p |- ( ph -> <" B N R "> .~ <" A M R "> ) @=
        ? @.

      morleylem1.d @e |- .- = ( dist ` G ) @.
      @( Two of Morley's triangle sides are of same length.  (Contributed by
         Thierry Arnoux, 5-Oct-2020.) @)
      morleylem1 @p |- ( ph -> ( P .- R ) = ( Q .- R ) ) @=
        ( co wceq wa simpr oveq1d eqcomd wne cstrkg wcel adantr clmi cfv eqcomi
        a1i ncoltgdim2 eqid morleylemrnea tgelrnln lmicl eqeltrrd morleylemrneb
        wn wo morleylemrneab crn morleylemmaib chlg ccgra cs3 morleylem2 breqdi
        cgrane3 tgbtwnne btwnlng1 cgraswaplr tgbtwncom tglinethru eleq2d notbid
        ncolcom mpbird neneqd jca sylibr ncolrot1 ad2antrr morleylemanen necomd
        ioran wbr sacgr cgracom btwnhl1 cgrahl2 tgbtwnexch3 cgrane4 tgbtwnconn3
        mpjaodan isoas tgcgrcomlr pm2.61dane lmiiso tglinerflx1 lmicinv oveq12d
        eqtr3d 3eqtr4rd ) AOHNUQZMHNUQZFHNUQZEHNUQZAYDYEURMOAMOURZUSZYEYDYIMOHN
        AYHUTVAVBAMOVCZUSZHOHMIJKNPUPUMAJVDVEZYJSVFZAHIVEZYJUEVFZAOIVEZYJAFHBLU
        QZJVGVHZVHZVHZOIYTOURAOYTUOVIVJZAFYQIJKLYSNPUPUMSAIJKLBCDPQUMSTUAUBUFVK
        ZYSVLZQAIJKLHBPUMQSUETABCDEFGHIJLPQRSTUAUBUCUDUEUFUGUHUIUJUKULVMZVNZUDV
        OVPZVFZYOAMIVEZYJAEHCLUQZYRVHZVHZMIUUKMURAMUUKUNVIVJZAEUUIIJKLUUJNPUPUM
        SUUBUUJVLZQAIJKLHCPUMQSUEUAABCDEFGHIJLPQRSTUAUBUCUDUEUFUGUHUIUJUKULVQZV
        NZUCVOVPZVFZYKHOMIJKLNPUPUMQYMYOUUGUUQYKIJKLOHMPQUMYMUUGYOUUQYKIJKLMOHP
        QUMYMUUQUUGYOYKHMOLUQZVEZVRZYHVRZUSUUSYHVSVRYKUUTUVAYKUUTHBCLUQZVEZVRZA
        UVDYJABCDEFGHIJLPQRSTUAUBUCUDUEUFUGUHUIUJUKULVTVFYKUUSUVCYKUURUVBHYKUVB
        UURYKUVBIMOJKLPUMQYMUUQUUGAYJUTZUVEAUVBLWAVEYJAIJKLBCPUMQSTUAABMCIJKNPU
        PUMSTUUPUAABCDEFGHIJKLMOPQRSTUAUBUCUDUEUFUGUHUIUJUKULUMUNUOWBZACOHBIMHJ
        KJWCVHZPUMUVGVLZSUAUUFUETUUPUEAGJWDVHZCOHWEBMHWEGUVIURARVJZABCDEFGHIJKL
        MOPQRSTUAUBUCUDUEUFUGUHUIUJUKULUMUNUOWFWGZWHZWIZVNVFAMUVBVEYJAIJKLBCMPU
        MQSTUAUUPUVMUVFWJVFAOUVBVEYJAIJKLBCOPUMQSTUAUUFUVMACOBIJKNPUPUMSUAUUFTA
        CBDFEUVIHIJKLOMPQUVIVLZSUATUBUDUCUEAIJKLBCDPQUMSTUAUBUFWPZAECDHICEJKNPU
        MUPSUCUAUBUEUAUCAGUVIECDWEHCEWEZUVJUJWGWKZABCHHICEJKNPUMUPSTUAUEUEUAUCA
        GUVIBCHWEUVPUVJUIWGWKZAHBCFIBHJKNPUMUPSUETUAUDTUEAGUVIHBCWEFBHWEZUVJUHW
        GWKZADBFFIBHJKNPUMUPSUBTUDUDTUEAGUVIDBFWEUVSUVJUGWGWKZAFDBEIDFJKNPUMUPS
        UDUBTUCUBUDAGUVIFDBWEEDFWEZUVJULWGWKZACDEEIDFJKNPUMUPSUAUBUCUCUBUDAGUVI
        CDEWEUWBUVJUKWGWKZUMUOUNWBZWLZWJVFWMVBWNWOWQYKMOUVEWRWSUUSYHXEWTXAWPYKM
        BOKUQVEZHOMWEHMOWEUVIXFOBMKUQVEZYKUWGUSZHOMHIMCJKUVGOPUMUVHYKYLUWGYMVFZ
        YKYNUWGYOVFZYKYPUWGUUGVFZYKUUHUWGUUQVFZUWKUWMACIVEZYJUWGUAXBZUWIHMCHIOM
        JKUVGPUMUWJUVHUWKUWMUWOUWKUWLUWMUWIHMCHIOBJKUVGMPUMUVHUWJUWKUWMUWOUWKUW
        LABIVEZYJUWGTXBZAHMCWEHOBWEUVIXFYJUWGAHOBHIMCJKUVGPUMSUVHUEUUFTUEUUPUAA
        BOHCIMHJKNPUMUPSTUUFUEUAUUPUEACOHBIMHJKNBCPUMUPSUAUUFUETUUPUETUAUVKUWEU
        VFABOABCDEFGHIJKLMOPQRSTUAUBUCUDUEUFUGUHUIUJUKULUMUNUOXCXDZACMACBDFEUVI
        HIJKLOMPQUVNSUATUBUDUCUEUVOUVQUVRUVTUWAUWCUWDUMUOUNXCXDZXGWKXHXBUWMUWIO
        BMHIJKUVGPUMUVHUWLUWQUWMUWJUWKUWIBMOIJKNPUPUMUWJUWQUWMUWLYKUWGUTZWLAOBV
        CYJUWGUWRXBYKYJUWGUVEVFZXIXJXHUWLUWIMCOHIJKUVGPUMUVHUWMUWOUWLUWJUWKUWIB
        MOCIJKNPUPUMUWJUWQUWMUWLUWOUWTAOBCKUQZVEYJUWGUWFXBXKAMCVCYJUWGUWSXBUWIM
        OUXAXDXIXJYKUWHUSZHOMHIMBJKUVGOPUMUVHYKYLUWHYMVFZYKYNUWHYOVFZYKYPUWHUUG
        VFZYKUUHUWHUUQVFZUXEUXGAUWPYJUWHTXBZUXCHMBHIOMJKUVGPUMUXDUVHUXEUXGUXHUX
        EUXFUXGUXCHMBHIOCJKUVGMPUMUVHUXDUXEUXGUXHUXEUXFAUWNYJUWHUAXBZAHMBWEHOCW
        EUVIXFYJUWHABMHCIOHJKNPUMUPSTUUPUEUAUUFUEACOHBIMHJKUVGPUMSUVHUAUUFUETUU
        PUEUVKXHWKXBZUXGUXCOCMHIJKUVGPUMUVHUXFUXIUXGUXDUXEUXCBOMCIJKNPUPUMUXDUX
        HUXFUXGUXIYKUWHUTZAMUXBVEYJUWHUVFXBXKUXCHMBHIOCJKUVGPUMUVHUXDUXEUXGUXHU
        XEUXFUXIUXJXLYKYJUWHUVEVFZXIXJXHUXFUXCMBOHIJKUVGPUMUVHUXGUXHUXFUXDUXEUX
        CBOMIJKNPUPUMUXDUXHUXFUXGUXKWLAMBVCYJUWHUVLXBUXCMOUXLXDXIXJAUWGUWHVSYJA
        BMOCIJKPUMSTUUPUUFUAUVFUWFXMVFXNXOXPXQAYTHYSVHZNUQYFYDAFHYQIJKLYSNPUPUM
        SUUBUUCQUUEUDUEXRAYTOUXMHNUUAAHYQIJKLYSNPUPUMSUUBUUCQUUEUEAIHBJKLPUMQSU
        ETUUDXSXTYAYBAUUKHUUJVHZNUQYGYEAEHUUIIJKLUUJNPUPUMSUUBUUMQUUOUCUEXRAUUK
        MUXNHNUULAHUUIIJKLUUJNPUPUMSUUBUUMQUUOUEAIHCJKLPUMQSUEUAUUNXSXTYAYBYC
        @.
    @}

    @( Morley's theorem: The three points of intersection of the adjacent
       trisectors of the angles of any triangle form an equilateral triangle.

       Let ABC be any triangle, and PQR the points such that QR trisects BC
       when seen from A, and similarly for other sides.  Then, the triangle
       PQR is equilateral.

       This surprising results has become known as has as Morley's Miracle in
       mathematical folklore. @)
    morley @p |- ( ph -> <" P Q R "> e. ( eqltrG ` G ) ) @=
      ( citv cfv clng eqid co clmi ncolrot2 morleylem1 tgcgrcoml eqcomd iseqlgd
      cds eqtrd ) AEFHIJJUIUJZJUKUJZJUTUJZLVDULZVBULZVCULOSTUAAFHVDUMZEFVDUMZAH
      FEFIJVBVDLVEVFOUATSTADBCHEGFIJVBKHFBKUMJUNUJZUJUJZVDEFDKUMVIUJUJZLMNORPQU
      ASTAIJVBKBCDLMVFOPQRUBUOUGUHUCUDUEUFVFVJULVKULVEUPUQZURAHEVDUMZVGAEHFHIJV
      BVDLVEVFOSUATUAABCDEFGHIJVBKEHCKUMVIUJUJZVDFHBKUMVIUJUJZLMNOPQRSTUAUBUCUD
      UEUFUGUHVFVNULVOULVEUPUQZURAVMVGVHVPVLVAUS @.
  @}
$)

$( Lines 793709-793879. $)
$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Euler's partition theorem
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  $(
  @{
    eulerpartlemm.f @e |- F = ( x e. NN0 , y e. { z e. NN | -. 2 || z } |->
      ( ( 2 ^ x ) x. y ) ) @.
    @( Lemma for ~ eulerpart .  The function ` F ` that decomposes a number
       into its "odd" and "even" parts, which is to say the largest power of
       two and largest odd divisor of a number, is a bijection from
       pairs of a positive integer and an odd number to positive integers. @)
    eulerpartlemm @p |- F : ( NN0 X. { z e. NN | -. 2 || z } ) -1-1-onto->
      NN ) @=
      ( cn0 cn cmap co wcel ccnv cima cfn cv cfv cmul csu wceq wa wf nn0ex nnex
      w3a elmap anbi1i cnveq eleq1d fveq1 oveq1d sumeq2sdv eqeq1d elrab2 3anass
      imaeq1d anbi12d 3bitr4i ) AGHIJZKZALZHMZNKZHDOZAPZVCQJZDRZESZTZTHGAUAZVHT
      ABKVIVBVGUDUSVIVHGHAUBUCUEUFCOZLZHMZNKZHVCVJPZVCQJZDRZESZTVHCAURBVJASZVMV
      BVQVGVRVLVANVRVKUTHVJAUGUOUHVRVPVFEVRHVOVEDVRVNVDVCQVCVJAUIUJUKULUPFUMVIV
      BVGUNUQ @.
      @( [26-Jan-2015] @)
  @}

  @{
    eulerpart.p @e |- P = { f e. ( NN0 ^m NN ) | ( ( `' f " NN ) e. Fin /\
      sum_ k e. NN ( ( f ` k ) x. k ) = N ) } @.
    @( Lemma for ~ eulerpart . @)
    eulerpartleme @p |- ( A e. P <-> ( A : NN --> NN0 /\ ( `' A " NN ) e. Fin
      /\ sum_ k e. NN ( ( A ` k ) x. k ) = N ) ) @=
      ( cn0 cn cmap co wcel ccnv cima cfn cv cfv cmul csu wceq wa wf nn0ex nnex
      w3a elmap anbi1i cnveq eleq1d fveq1 oveq1d sumeq2sdv eqeq1d elrab2 3anass
      imaeq1d anbi12d 3bitr4i ) AGHIJZKZALZHMZNKZHDOZAPZVCQJZDRZESZTZTHGAUAZVHT
      ABKVIVBVGUDUSVIVHGHAUBUCUEUFCOZLZHMZNKZHVCVJPZVCQJZDRZESZTVHCAURBVJASZVMV
      BVQVGVRVLVANVRVKUTHVJAUGUOUHVRVPVFEVRHVOVEDVRVNVDVCQVCVJAUIUJUKULUPFUMVIV
      BVGUNUQ @.
      @( [26-Jan-2015] @)

    @( Lemma for ~ eulerpart .  The set of all partitions of ` N ` is
       finite. @)
    eulerpartlemb @p |- P e. Fin @=
      ( vx cn c1 co wcel cc0 wa wceq adantl cn0 cle wbr syl wi adantr vg vy cfz
      cv csn cif cixp cfn wss wtru fzfid fzfi snfi ifcli a1i wn eldifn iffalse
      cdif eqimss 3syl ixpfi2 mptru ccnv cima cfv cmul csu w3a eulerpartleme
      wfn wf wral ffn 3ad2ant1 cr simp1 ffvelcdm sylan nn0re idiALT remulc
      syl2anc cdm cnvimass fdm sseqtrid cc sselda adantlr syldan nnnn0 nn0mulcl
      nn0cn simpl nnre cvv nn0supp suppssrOLD oveq1d eldifi nncn mul02 eqtrd
      cuz eqimssi sumss
      nnuz nn0sscn caddc nn0addcl simpr 0nn0 fsumcllem eqeltrrd eleq1 syl5ibcom
      3impia nn0ge0 nnge1 lemulge11 syl22anc fveq2 oveq12d simprr fsumge1 eldif
      id expr ralrimiva eqeq1d rspccva sylan2br fsumge0 breqtrd eleqtrdi elfz5
      wb eleqtrrd syld adantrr eqbrtrd pm2.61d 3adantl3 simpl3 letrd nn0uz nn0z
      cz mpbird iftrue lemulge12 syl21anc letr syl3anc syl5 sylibrd con3d elnn0
      mpan2d sylib ord imp fvex elsn sylibr pm2.61dan vex elixp sylanbrc sylbi
      wo ssriv ssfi mp2an ) FGFUDZHDUCIZJZKDUCIZKUEZUFZUGZUHJZAUWBUIAUHJUWCUJFG
      UWAUVQKUJHDUKUWAUHJUJUVPGJZLUVRUVSUVTUHKDULKUMUNUOUJUVPGUVQUSJZLUVRUPZUWA
      UVTMZUWAUVTUIUWEUWFUJUVPGUVQUQNUVRUVSUVTURZUWAUVTUTVAVBVCUAAUWBUAUDZAJGOU
      WIVLZUWIVDZGVEZUHJZGCUDZUWIVFZUWNVGIZCVHZDMZVIZUWIUWBJZUWIABCDEVJUWSUWIGV
      KZUVPUWIVFZUWAJZFGVMUWTUWJUWMUXAUWRGOUWIVNVOUWSUXCFGUWSUWDLZUVRUXCUXDUVRL
      UXBUVSUWAUXDUXBUVSJZUVRUXDUXEUXBDPQZUXDUXBUXBUVPVGIZDUXDUXBOJZUXBVPJZUWSU
      WJUWDUXHUWJUWMUWRVQGOUVPUWIVRVSZUXBVTRZUXDUXIUVPVPJZUXGVPJZUXDUXISUXKWAUX
      DUXLSUWDUXLUWSUVPWPNZWAZUXBUVPWBWCZUXDDOJZDVPJZUWSUXQUWDUWJUWMUWRUXQUWJUW
      MLZUWQOJUWRUXQUXSUWLUWPCVHZUWQOUXSUWLGUWPCHUXSUWIWDZUWLGUWIGWEUWJUYAGMUWM
      GOUWIWFTWGZUXSUWNUWLJZLZUWPOJZUWPWHJUYDUWOOJZUWNOJZUYEUXSUYCUWNGJZUYFUXSU
      WLGUWNUYBWIZUWJUYHUYFUWMGOUWNUWIVRWJWKUYDUYHUYGUYIUWNWLRUWOUWNWMWCZUWPWNR
      UXSUWNGUWLUSZJZLZUWPKUWNVGIZKUYMUWOKUWNVGUXSGOUWIUWLUWNKUWJUWMWOUXSUWKWQU
      VTUSVEZUWLMZUYOUWLUIUWJUYPUWMUWIGWRTUYOUWLUTRWSWTUYMUYHUWNWHJUYNKMUYLUYHU
      XSUWNGUWLXANUWNXBUWNXCVAXDZGHXEVFZUIUXSGUYRXHXFUOXGZUXSFUBUWLUWPOCOWHUIUX
      SXIUOUVPOJZUBUDZOJLUVPVUAXJIOJUXSUVPVUAXKNUWJUWMXLZUYJKOJUXSXMUOXNXOUWQDO
      XPXQXRTZDVTRZUXDUXIUXLKUXBPQZHUVPPQZUXBUXGPQUXKUXNUXDUXHVUEUXDUXHSUXJWAUX
      BXSRUWDVUFUWSUVPXTNUXBUVPYAYBUXDUXGUWQDPUWJUWMUWDUXGUWQPQUWRUXSUWDLZUXGUX
      TUWQPVUGUVPUWLJZUXGUXTPQZUXSUWDVUHVUIUXSUWDVUHLZLUWLUWPUXGCUVPUXSUWMVUJVU
      BTUXSUYCUWPVPJZVUJUYDUYEVUKUYJUWPVTZRWJUXSUYCKUWPPQZVUJUYDUYEVUMUYJUWPXSZ
      RWJUWNUVPMZUWOUXBUWNUVPVGUWNUVPUWIYCVUOYHYDZUXSUWDVUHYEYFYIUXSUWDVUHUPZVU
      IUXSUWDVUQLZLUXGKUXTPVURUXSUVPUYKJZUXGKMZUVPGUWLYGUXSUWPKMZCUYKVMVUSVUTUX
      SVVACUYKUYQYJVVAVUTCUVPUYKVUOUWPUXGKVUPYKYLVSYMUXSUWDKUXTPQVUQVUGUWLUWPCU
      XSUWMUWDVUBTVUGUYCLZUYEVUKUXSUYCUYEUWDUYJWJZVULRVVBUYEVUMVVCVUNRYNUUAUUBY
      IUUCUXSUXTUWQMUWDUYSTYOUUDUWJUWMUWRUWDUUEYOZUUFUXDUXBKXEVFZJDUUIJZUXEUXFY
      RUXDUXBOVVEUXJUUGYPUXDUXQVVFVUCDUUHRZUXBKDYQWCUUJTUVRUWAUVSMUXDUVRUVSUVTU
      UKNYSUXDUWFLZUXBUVTUWAVVHUXBKMZUXBUVTJUXDUWFVVIUXDUWFUXBGJZUPVVIUXDVVJUVR
      UXDVVJUVPDPQZUVRVVJHUXBPQZUXDVVKUXBXTUXDVVLUVPUXGPQZVVKUXDUXLUXIKUVPPQZVV
      LVVMSUXNUXKUXDUYTVVNUWDUYTUWSUVPWLNUVPXSRUXLUXILVVNVVLVVMUVPUXBUULYIUUMUX
      DVVMUXGDPQZVVKVVDUXDUXLUXMUXRVVMVVOLVVKSUXOUXDUXMSUXPWAUXDUXRSVUDWAUVPUXG
      DUUNUUOUUTYTUUPUXDUVPUYRJVVFUVRVVKYRUXDUVPGUYRUWSUWDXLXHYPVVGUVPHDYQWCUUQ
      UURUXDVVJVVIUXDUXHVVJVVIUVLUXJUXBUUSUVAUVBYTUVCUXBKUVPUWIUVDUVEUVFUWFUWGU
      XDUWHNYSUVGYJFGUWAUWIUAUVHUVIUVJUVKUVMUWBAUVNUVO @.
      @( [26-Jan-2015] @)

    eulerpart.o @e |- O = { g e. P | A. n e. ( `' g " NN ) -. 2 || n } @.
    eulerpart.d @e |- D = { g e. P | A. n e. NN ( g ` n ) <_ 1 } @.
    @{
      eulerpart.f @e |- F = ( x e. ( ~P NN0 i^i Fin ) |->
        sum_ y e. x ( 2 ^ y ) ) @.
      @( Lemma for ~ eulerpart . @)
      eulerpartlemi @p |- ( A e. P -> { t e. NN |
      E. n e. ( `' F ` ( A ` t ) ) ( ( 2 ^ n ) x. t ) = M } C_ ( 1 ... M ) ) @=
        ( wcel cn0 c2 cv cexp co cmul wceq cfv ccnv wrex c1 cfz wi cn wral crab
        wss wa cle wbr cr cc0 nnre ad2antlr 2nn cpw cfn cin inss1 eulerpartleme
        wf cima csu simp1bi ffvelcdm wf1o ackbijnn f1ocnv f1of mp2b ffvelcdmi
        syl
        sylan sselid elpwi sselda nnexpcl sylancr simplr nnnn0 nn0ge0 lemulge12
        3syl nnge1 syl22anc cuz cz wb eleqtrdi nnmulcl syl2anc nnz elfz5 mpbird
        nnuz oveq2 eleq2d syl5ibcom rexlimdva ralrimiva rabss sylibr ) DFSZUAJU
        BZUCUDZCUBZUEUDZLUFZJXODUGZKUHZUGZUIZXOUJLUKUDZSZULZCUMUNYACUMUOYBUPXLY
        DCUMXLXOUMSZUQZXQYCJXTYFXMXTSZUQZXOUJXPUKUDZSZXQYCYHYJXOXPURUSZYHXOUTSZ
        XNUTSZVAXOURUSZUJXNURUSZYKYEYLXLYGXOVBVCYHXNUMSZYMYHUAUMSXMTSYPVDYFXTTX
        MYFXTTVEZSXTTUPYFYQVFVGZYQXTYQVFVHYFXRTSZXTYRSXLUMTDVJZYEYSXLYTDUHUMVKV
        FSUMIUBZDUGUUAUEUDIVLMUFDFGIMOVIVMUMTXODVNWBTYRXRXSYRTKVOTYRXSVOTYRXSVJ
        ABKRVPYRTKVQTYRXSVRVSVTWAWCXTTWDWAWEUAXMWFWGZXNVBWAYHYEXOTSYNXLYEYGWHZX
        OWIXOWJWLYHYPYOUUBXNWMWAXOXNWKWNYHXOUJWOUGZSXPWPSZYJYKWQYHXOUMUUDUUCXDW
        RYHXPUMSZUUEYHYPYEUUFUUBUUCXNXOWSWTXPXAWAXOUJXPXBWTXCXQYIYBXOXPLUJUKXEX
        FXGXHXIYACUMYBXJXK @.
        @( [26-Jan-2015] @)

      eulerpart.g @e |- G = ( o e. P |-> ( m e. NN |-> ( # `
     { t e. NN | E. n e. ( `' F ` ( o ` t ) ) ( ( 2 ^ n ) x. t ) = m } ) ) ) @.
      @( Lemma for ~ eulerpart . @)
      eulerpartlemf @p |- ( A e. P -> ( G ` A ) = ( m e. NN |-> ( # `
     { t e. NN | E. n e. ( `' F ` ( A ` t ) ) ( ( 2 ^ n ) x. t ) = m } ) ) ) @=
        ( cn c2 cv cexp co cmul wceq cfv ccnv wrex crab chash cmpt fveq1 fveq2d
        rexeqdv rabbidv mpteq2dv nnex mptex fvmpt ) LDJUBUCKUDUEUFCUDZUGUFJUDUH
        ZKVCLUDZUIZMUJZUIZUKZCUBULZUMUIZUNJUBVDKVCDUIZVGUIZUKZCUBULZUMUIZUNFNVE
        DUHZJUBVKVPVQVJVOUMVQVIVNCUBVQVDKVHVMVQVFVLVGVCVEDUOUPUQURUPUSUAJUBVPUT
        VAVB @.
        @( [26-Jan-2015] @)

      @( Lemma for ~ eulerpart . @)
      eulerpartlema @p |- G : P --> P @=
        ? @.

      @( Lemma for ~ eulerpart . @)
      eulerpartlemh @p |- ( G |` O ) : O --> D @=
        ? @.

      @( Lemma for ~ eulerpart . @)
      eulerpartlemc @p |- ( G |` O ) : O -1-1-> D @=
        ? @.

      @( Lemma for ~ eulerpart . @)
      eulerpartlemg @p |- ( G |` O ) : O -1-1-onto-> D @=
        ? @.

      eulerpart.h @e |- H = ( d e. P |-> ( m e. NN |-> if ( 2 || m , 0 ,
    sum_ n e. NN0 ( ( d ` ( ( 2 ^ n ) x. m ) ) x. ( ( 2 ^ n ) x. m ) ) ) ) ) @.
      @( Lemma for ~ eulerpart . @)
      eulerpartlemj @p |- H : P --> O @=
        ? @.

      @( Lemma for ~ eulerpart . @)
      eulerpartlemk @p |- ( H |` D ) : D -1-1-> O @=
        ? @.

      @( Lemma for ~ eulerpart . @)
      eulerpartleml @p |- ( H |` D ) : D -1-1-onto-> O @=
        ? @.

    @}

    @( Euler's theorem on partitions, also known as a special case of
       Glaisher's theorem. Let ` P ` be the set of all partitions of ` N ` ,
       represented as multisets of positive integers, which is to say functions
       from ` NN ` to ` NN0 ` where the value of the function represents the
       number of repetitions of an individual element, and the sum of all the
       elements with repetition equals ` N ` . Then the set ` O ` of all
       partitions that only consist of odd numbers and the set ` D ` of all
       partitions which have no repeated elements have the same cardinality. @)
    eulerpart @p |- ( N e. NN0 -> ( # ` O ) = ( # ` D ) ) @=
      ? @.
  @}
  $)

$( Lines 796028-796063. $)
  $(
  @{
    iscvm2.1 @e |- X = U. J @.
    iscvm2.2 @e |- A = { j e. Top | E. y
      E. g e. ( ( j tX ~P y ) Homeo ( C |`t ( `' F " U. j ) ) )
       ( g o. ( F |` ( `' F " U. j ) ) ) = ( 1st |` ( U. j X. y ) ) } @.
    @{
      iscvm2.s @e |- S = ( k e. J |->
        { s e. ( ~P C \ { (/) } ) | ( U. s = ( `' F " k ) /\
          A. u e. s ( A. v e. ( s \ { u } ) ( u i^i v ) = (/) /\
             ( F |` u ) e. ( ( C |`t u ) Homeo ( J |`t k ) ) ) ) } ) @.
      @( An alternative characterization of covering maps using the
         ` Locally A `
         predicate. A continuous function ` F ` is a covering map iff ` J ` is
         locally evenly covered, where " ` x ` is evenly covered" means that
         ` ``' F " x ` is homeomorphic to the product of ` x ` with a discrete
         space, and such that ` F ` looks like the first projection function
         under this homeomorphism. @)
      iscvm2lem @p |- ( ( C e. Top /\ J e. Top /\ F e. ( C Cn J ) ) ->
        ( F e. ( C CovMap J ) <-> J e. Locally A ) ) @=
        ? @.
        @( [13-Feb-2015] @)
    @}

    @( An alternative characterization of covering maps using the ` Locally A `
       predicate. A continuous function ` F ` is a covering map iff ` J ` is
       locally evenly covered, where " ` x ` is evenly covered" means that
       ` ``' F " x ` is homeomorphic to the product of ` x ` with a discrete
       space, and such that ` F ` looks like the first projection function
       under this homeomorphism. @)
    iscvm2 @p |- ( ( C e. Top /\ J e. Top /\ F e. ( C Cn J ) ) ->
      ( F e. ( C CovMap J ) <-> J e. Locally A ) ) @=
      ? @.
      @( [13-Feb-2015] @)
  @}
  $)

$( Lines 797232-797287. $)
  $(
    @( Almost all numbers (in the sense of Lebesgue measure) are simply normal
       in base ` R ` . @)
    snmlnul @p |- ( R e. ( ZZ>= ` 2 ) -> ( vol* ` ( RR \ ( S ` R ) ) ) = 0 ) @=
      ? @.

    @( Almost all numbers (in the sense of Lebesgue measure) are normal
       in every base. @)
    nmlnul @p |- ( vol* ` ( RR \ { x e. RR | A. r e. ( ZZ>= ` 2 ) A. n e. NN0
      A. k e. NN ( x x. ( r ^ n ) ) e. ( S ` ( r ^ k ) ) } ) ) = 0 @=
      ( cfv cn0 cn co wcel cr crab covol wral cc0 wceq wbr syl c2 cuz cexp cmul
      cv wn ciun cdif wrex wa iunrab a1i iuneq2dv eqtrdi iuneq2i wtru wb rexnal
      rexbii bitri tru biantrur 3bitri rabbiia difrab rgenw rabid2 mpbir eqcomi
      difeq1i 3eqtr2i 3eqtri fveq2i cdom wss cvv fvex clt eluz2b2 simplbi ssriv
      c1 ssdomg mp2 ssrab2 iunss cen nn0ennn endom ax-mp nnex domrefg difss crp
      cdiv ad2antrr simplr nnexpcl syl2anc nnrp simpr adantr nnre remulcl eldif
      baibr cc recnd mulcom eleq1d bitrd rabbidva nnnn0 adantl exp0 nnz simprbi
      cz 0z nngt0 ltexp2a syl32anc eqbrtrrd sylanbrc snmlnul 0re ovolsca oveq1d
      eqeltrdi wne nncn nnne0 div0 3eqtrd jca ralrimiva ovoliunnul sylancr rgen
      mp2an eqtr3i ) EUAUBHZDICJAUEZEUEZDUEZUCKZUDKZUUDCUEZUCKZBHZLZUFZAMNZUGZU
      GZUGZOHZMUUKCJPZDIPZEUUBPZAMNZUHZOHQUUPUVBOUUPEUUBUULCJUIZDIUIZAMNZUGUVDE
      UUBUIZAMNZUVBEUUBUUOUVEUUDUUBLZUUODIUVCAMNZUGUVEUVHDIUUNUVIUUNUVIRUVHUUEI
      LZUJZUULCAJMUKULUMUVCDAIMUKUNUOUVDEAUUBMUKUVGUPUUTUFZUJZAMNUPAMNZUVAUHUVB
      UVFUVMAMUVFUVMUQUUCMLZUVFUUSUFZEUUBUIUVLUVMUVDUVPEUUBUVDUURUFZDIUIUVPUVCU
      VQDIUUKCJURUSUURDIURUTUSUUSEUUBURUPUVLVAVBVCULVDUPUUTAMVEUVNMUVAMUVNMUVNR
      UPAMPUPAMVAVFUPAMVGVHVIVJVKVLVMUUBJVNSZUUOMVOZUUOOHQRZUJZEUUBPUUQQRUUBVPL
      UUBJVOUVRUAUBVQEUUBJUVHUUDJLZWBUUDVRSZUUDVSZVTZWAUUBJVPWCWDUWAEUUBUVHUVSU
      VTUVSUVHUVSUUNMVOZDIPUWFDIUWFUUMMVOZCJPUWGCJUULAMWEZVFCJUUMMWFVHZVFDIUUNM
      WFVHULUVHIJVNSZUWFUUNOHQRZUJZDIPUVTIJWGSUWJWHIJWIWJUVHUWLDIUVKUWFUWKUWFUV
      KUWIULUVKJJVNSZUWGUUMOHZQRZUJZCJPUWKJVPLUWMWKJVPWLWJUVKUWPCJUVKUUHJLZUJZU
      WGUWOUWGUWRUWHULUWRUWNMUUJUHZOHZUUFWOKQUUFWOKZQUWRAUWSUUMUUFUWSMVOUWRMUUJ
      WMULUWRUUFJLZUUFWNLUWRUWBUVJUXBUVHUWBUVJUWQUWEWPZUVHUVJUWQWQUUDUUEWRWSZUU
      FWTTUWRUULUUFUUCUDKZUWSLZAMUWRUVOUJZUULUUGUWSLZUXFUXGUUGMLZUULUXHUQUXGUVO
      UUFMLZUXIUWRUVOXAZUXGUXBUXJUWRUXBUVOUXDXBUUFXCTZUUCUUFXDWSUXHUXIUULUUGMUU
      JXEXFTUXGUUGUXEUWSUXGUUCXGLUUFXGLZUUGUXERUXGUUCUXKXHUXGUUFUXLXHUUCUUFXIWS
      XJXKXLUWRUWTQMUWRUUIUUBLZUWTQRUWRUUIJLZWBUUIVRSUXNUWRUWBUUHILZUXOUXCUWQUX
      PUVKUUHXMXNUUDUUHWRWSUWRUUDQUCKZWBUUIVRUWRUUDXGLUXQWBRUWRUUDUWRUWBUUDMLZU
      XCUUDXCTZXHUUDXOTUWRUXRQXRLZUUHXRLZUWCQUUHVRSZUXQUUIVRSUXSUXTUWRXSULUWQUY
      AUVKUUHXPXNUVHUWCUVJUWQUVHUWBUWCUWDXQWPUWQUYBUVKUUHXTXNUUDQUUHYAYBYCUUIVS
      YDAUUIBCDEFGYETZYFYIYGUWRUWTQUUFWOUYCYHUWRUXMUUFQYJZUXAQRUWRUXBUXMUXDUUFY
      KTUWRUXBUYDUXDUUFYLTUUFYMWSYNYOYPJUUMCYQYRYOYPIUUNDYQYRYOYSUUBUUOEYQYTUUA
      @.
      @( [8-Apr-2015] @)

    @( Since almost all numbers are normal in every base, there must exist a
       normal number. @)
    nmlex @p |- E. x e. RR A. r e. ( ZZ>= ` 2 ) A. n e. NN0
      A. k e. NN ( x x. ( r ^ n ) ) e. ( S ` ( r ^ k ) ) @=
      ( cv cexp co cfv wcel wral cr c0 cdif covol cpnf mpbi eqtrdi cmul cn0 cuz
      cn c2 crab wne wrex cc0 nmlnul 0re eqeltri wceq wnel pnfnre df-nel difeq2
      wn dif0 fveq2d ovolre eleq1d mtbiri necon2ai ax-mp rabn0 ) AHEHZDHIJUAJVG
      CHIJBKLCUDMDUBMEUEUCKMZANUFZOUGZVHANUHNVIPZQKZNLZVJVLUINABCDEFGUJUKULVMVI
      OVIOUMZVMRNLZRNUNVOURUORNUPSVNVLRNVNVLNQKRVNVKNQVNVKNOPNVIONUQNUSTUTVATVB
      VCVDVEVHANVFS @.
      @( [6-Apr-2015] @)
  $)

$( Lines 797291-797313. $)
$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Compactification
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  $(
  @{
    @d k n s S @.
    alextop.1 @e |- X = U. J @.
    alextop.2 @e |- O = ~P U. X @.
    alextop.3 @e |- K = ( J u. { x | E. y e. J ( x = ( y u. { O } ) /\
                        ( J |`t ( X \ y ) ) e. Comp ) } ) @.
    @( The domain of the Alexandroff extension. @)
    alexuni @p |- ( J e. Top -> ( X u. { O } ) = U. K ) @=
      ? @.

    @( The Alexandroff extension is a compactification of the original
       topology. @)
    alextop @p |- ( J e. Top -> K e. Comp ) @=
      ? @.
  @}
  $)

$( Lines 801614-801681. $)
  $(
  @{
    mclsppsfi.r @e |- R = ( mStRed ` T ) @.
    mclsppsfi.j @e |- J = ( mPPSt ` T ) @.
    mclsppsfi.u @e |- C = ( mCls ` T ) @.
    @( Any theorem has a proof using a _finite_ number of disjoint variable
       conditions and using only finitely many of the provided hypotheses, to
       reach the same conclusion.  This variation on ~ mclsppsfi also allows
       specifying a subset ` B ` of the hypotheses that will not be dropped.
       (Contributed by Mario Carneiro, 18-Jul-2016.) @)
    mclsppsfi2 @p |- ( ( T e. mFS /\ A e. ( D C H ) /\ B e. ( ~P H i^i Fin ) )
    -> E. d e. Fin E. h e. ( ~P H i^i Fin ) ( B C_ h /\ <. d , h , A >. e. J /\
                       ( R ` <. d , h , A >. ) = ( R ` <. D , h , A >. ) ) ) @=
      ? @.
      @( [18-Jul-2016] @)

    @( Any theorem has a proof using a _finite_ number of disjoint variable
       conditions and using only finitely many of the provided hypotheses, to
       reach the same conclusion.  (Contributed by Mario Carneiro,
       18-Jul-2016.) @)
    mclsppsfi @p |- ( ( T e. mFS /\ A e. ( D C H ) ) ->
              E. d e. Fin E. h e. ( ~P H i^i Fin ) ( <. d , h , A >. e. J /\
                       ( R ` <. d , h , A >. ) = ( R ` <. D , h , A >. ) ) ) @=
      ( wcel wa c0 cv wss cotp cfn wrex cmfs co cfv wceq w3a cpw cin 0fi elfpw
      0ss mpbir2an mclsppsfi2 mp3an3 3simpc reximi syl ) EUAMZACGBUBMZNOFPZQZIP
      USARZHMZVADUCCUSARDUCUDZUEZFGUFSUGZTZISTZVBVCNZFVETZISTUQUROVEMZVGVJOGQOS
      MGUJUHOGUIUKAOBCDEFGHIJKLULUMVFVIISVDVHFVEUTVBVCUNUOUOUP @.
      @( [18-Jul-2016] @)
  @}

  @{
    mthmppsfi.r @e |- R = ( mStRed ` T ) @.
    mthmppsfi.j @e |- J = ( mPPSt ` T ) @.
    mthmppsfi.u @e |- U = ( mThm ` T ) @.
    @( Any theorem has a proof using a _finite_ number of disjoint variable
       conditions.  (Unlike ~ mclsppsfi , we do not need to prove that there is
       a finite subset of the hypotheses because ` H ` is already finite.)
       (Contributed by Mario Carneiro, 18-Jul-2016.) @)
    mthmppsfi @p |- ( ( T e. mFS /\ <. D , H , A >. e. U ) ->
                    E. d e. Fin ( <. d , H , A >. e. J /\
                       ( R ` <. d , H , A >. ) = ( R ` <. D , H , A >. ) ) ) @=
      ( vx wcel cotp wa cfv wceq cfn wss eqid vh cmfs cv wrex simpr elmthm c1st
      sylib w3a cpw cin cmcls co simpll cmpst mppspst simprl sselid mpst123 syl
      c2nd eqidd csn cun cima cuni fveq2d simprr eqtr3d eqeltrrd msrval mthmsta
      cmvrs simplr 3eqtr3d fvex inex1 otth simp2d simp3d oteq123d eqtrd simprbi
      cxp elmpps ssid a1i cmex cmdv ccnv elmpst simprd elfpw mclsppsfi2 syl3anc
      sylanbrc wi simpld eqssd oteq2d eleq1d adantr eqeq12d anbi12d biimpd expr
      expd 3impd rexlimdva reximdv mpd ) DUBMZBFANZEMZOZLUCZCPZXMCPZQZLGUDZHUC
      ZFANZGMZYBCPZXRQZOZHRUDZXOXNXTXLXNUELCDEGXMIJKUFUHXOXSYGLGXOXPGMZXSYGXOYH
      XSOZOZFUAUCZSZYAYKANZGMZYMCPZXPUGPZUGPZYKANZCPZQZUIZUAFUJRUKZUDZHRUDZYGYJ
      XLAYQFDULPZUMMZFUUBMZUUDXLXNYIUNYJYQFANZGMZUUFYJXPUUHGYJXPYQYPVAPZXPVAPZN
      ZUUHYJXPDUOPZMXPUULQYJGUUMXPUUMDGUUMTZJUPXOYHXSUQZURZUUMDXPUUNUSUTZYJYQYQ
      UUJFUUKAYJYQVBYJYQDVMPZUUJUUKVCVDVEVFZUUSWDZUKZBUURFAVCVDVEVFZUVBWDUKZQZU
      UJFQZUUKAQZYJUVAUUJUUKNZUVCFANZQUVDUVEUVFUIYJUULCPZXRUVGUVHYJXQUVIXRYJXPU
      ULCUUQVGXOYHXSVHZVIYJUULUUMMUVIUVGQYJXPUULUUMUUQUUPVJUUKYQUUMCDUUJUURUUSU
      URTZUUNIUUSTVKUTYJXMUUMMZXRUVHQYJEUUMXMUUMDEKUUNVLXLXNYIVNURZABUUMCDFUURU
      VBUVKUUNIUVBTVKUTVOUVAUUJUVCFUUKAYQUUTYPUGVPVQYPVAVPXPVAVPVRUHZVSYJUVDUVE
      UVFUVNVTWAWBZUUOVJUUIUUHUUMMUUFAUUEYQUUMDFGUUNJUUETZWEWCUTYJFFSZFRMZUUGUV
      QYJFWFWGYJFDWHPZSZUVRYJBDWIPZSBWJBQOZUVTUVROZAUVSMZYJUVLUWBUWCUWDUIUVMABU
      UMDUVSFUWAUWATUVSTUUNWKUHVSWLFFWMWPAFUUEYQCDUAFGHIJUVPWNWOYJUUCYFHRYJUUAY
      FUAUUBYJYKUUBMZOYLYNYTYFYJUWEYLYNYTYFWQWQYJUWEYLOZOZYNYTYFUWGYNYTOYFUWGYN
      YCYTYEUWGYMYBGUWGYKFYAAUWGYKFUWGYKFSZYKRMZUWGUWEUWHUWIOYJUWEYLUQYKFWMUHWR
      YJUWEYLVHWSZWTZXAUWGYOYDYSXRUWGYMYBCUWKVGUWGYSUUHCPZXRUWGYRUUHCUWGYKFYQAU
      WJWTVGYJUWLXRQUWFYJXQUWLXRYJXPUUHCUVOVGUVJVIXBWBXCXDXEXGXFXHXIXJXKXFXIXK
      @.
      @( [18-Jul-2016] @)
  @}
  $)

$( Lines 801801-801833. $)
  $(
  @{
    mthmco.d @e |- D = ( mDV ` T ) @.
    mthmco.e @e |- E = ( mEx ` T ) @.
    mthmco.1 @e |- ( ph -> T e. mFS ) @.
    mthmco.2 @e |- ( ph -> K C_ D ) @.
    mthmco.3 @e |- ( ph -> B C_ E ) @.
    mthmco.j @e |- U = ( mThm ` T ) @.
    mthmco.l @e |- L = ( mSubst ` T ) @.
    mthmco.v @e |- V = ( mVR ` T ) @.
    mthmco.h @e |- H = ( mVH ` T ) @.
    mthmco.w @e |- W = ( mVars ` T ) @.
    mthmco.4 @e |- ( ph -> <. M , O , P >. e. U ) @.
    mthmco.5 @e |- ( ph -> S e. ran L ) @.
    mthmco.6 @e |- ( ( ph /\ x e. O ) ->
      <. K , B , ( S ` x ) >. e. U ) @.
    mthmco.7 @e |- ( ( ph /\ v e. V ) ->
      <. K , B , ( S ` ( H ` v ) ) >. e. U ) @.
    mthmco.8 @e |- ( ( ph /\ ( x M y /\ a e. ( W ` ( S ` ( H ` x ) ) ) /\
      b e. ( W ` ( S ` ( H ` y ) ) ) ) ) -> a K b ) @.
    @( The application of a theorem to a collection of theorems is a theorem.
       (Compare ~ mclsax .)  This is what justifies the treatment of
       theorems as "equivalent" to axioms once they have been proven: the
       composition of one theorem in the proof of another yields a theorem.

       This theorem has a similar statement to ~ mclspps , but deals with the
       elimination of dummy variables instead of raw composition. The
       assumption ~ mfsinf that there are enough variables of each type is
       essential for this proof. @)
    mthmco @p |- ( ph -> <. K , B , ( S ` P ) >. e. U ) @=
      ? @.
  @}
  $)

$( Lines 803986-804102. $)
  $(
  @{
    @d A w x @. @d B w x @. @d C w x @. @d ph x @. @d R w x @.
    @d w z @. @d X w y @. @d x y @. @d x z @. @d X z @. @d Y w x @.
    ntrivcvgvaulem1.1 @e |- ( ( ph /\ x e. A ) ->
      E. y e. B A. z e. C Y R x ) @.
    @( Lemma for ~ ntrivcvgcau .  Specialization of a particular form
       while avoiding a distinctness requirement between ` x ` and ` X ` .
       (Contributed by Scott Fenton, 30-Dec-2017.) @)
    ntrivcvgcaulem1 @p |- ( ( ph /\ X e. A ) ->
      E. y e. B A. z e. C Y R X ) @=
      ( vw cv wbr wral wrex wcel breq2 ralbidv rexbidv ralrimiva weq sylib wceq
      cbvralv rspcv mpan9 ) AJLMZHNZDGOZCFPZLEOZIEQJIHNZDGOZCFPZAJBMZHNZDGOZCFP
      ZBEOULAUSBEKUAUSUKBLEBLUBZURUJCFUTUQUIDGUPUHJHRSTUEUCUKUOLIEUHIUDZUJUNCFV
      AUIUMDGUHIJHRSTUFUG @.
  @}

  @{
    ntrivcvgcaulem2.1 @e |- Z = ( ZZ>= `  M ) @.
    ntrivcvgcaulem2.2 @e |- ( ph -> K e. Z ) @.
    ntrivcvgcaulem2.3 @e |- ( ( ph /\ k e. Z ) -> A e. CC ) @.
    ntrivcvgcaulem2.4 @e |- ( ( ph /\ m e. ( ZZ>= ` K ) ) ->
       ( abs ` ( prod_ k e. ( K ... m ) A - 1 ) ) < ( 1 / 2 ) ) @.

    @{
      @d K k @. @d k m @. @d k ph @.
    @( Lemma for ~ ntrivcvgcau .  A product whose absolute difference
       from one is less than one half has an absolute value less than two.
       (Contributed by Scott Fenton, 30-Dec-2017.) @)
    ntrivcvgcaulem2 @p |- ( ( ph /\ m e. ( ZZ>= ` K ) ) ->
     ( abs ` prod_ k e. ( K ... m ) A ) < 2 ) @=
      ( cfv wcel co c1 caddc cabs c2 a1i cr cv cuz wa cfz cprod cmin clt elfzuz
      fzfid cc uztrn2 syl2an syldan adantlr fprodcl ax-1cn npcand fveq2d abscld
      eqeltrd subcld abs1 1re eqeltri readdcld 2re abstrid rereccli wbr halflt1
      cdiv 2ne0 lttrd ltadd1dd oveq2i df-2 3brtr4g lelttrd eqbrtrrd ) ADUAZEUBL
      ZMZUCZEVTUDNZBCUEZOUFNZOPNZQLZWEQLRUGWCWGWEQWCWEOWCWDBCWCEVTUIACUAZWDMZBU
      JMZWBAWJWIGMZWKAEGMWIWAMWLWJIWIEVTUHFWIEGHUKULJUMUNUOZOUJMWCUPSZUQZURWCWH
      WFQLZOQLZPNZRWCWGWCWGWEUJWOWMUTUSWCWPWQWCWFWCWEOWMWNVAZUSZWQTMWCWQOTVBVCV
      DSVERTMWCVFSWCWFOWSWNVGWCWPOPNOOPNWRRUGWCWPOOWTOTMWCVCSZXAWCWPORVKNZOWTXB
      TMWCRVFVLVHSXAKXBOUGVIWCVJSVMVNWQOWPPVBVOVPVQVRVS @.
    @}

    @{
      @d A m @. @d K k @. @d k m @. @d K m @. @d k ph @. @d m ph @.
    @( Lemma for ~ ntrivcvgcau .  A product whose absolute difference from
       one is less than one half has no zero values.  (Contributed
       by Scott Fenton, 30-Dec-2017.) @)
    ntrivcvgcaulem3 @p |- ( ( ph /\ k e. ( ZZ>= ` K ) ) -> A =/= 0 ) @=
      ( cfv wcel cc0 wceq co c1 cmin cabs clt cv cuz wne csb wi wa cfz cprod c2
      wral cdiv wbr fzfid elfzuz uztrn2 syl2an syldan fprodcl adantr ax-1cn a1i
      cc subcld abscld cr 2re 2ne0 rereccli ltnsymd halflt1 cneg absnegi df-neg
      fveq2i abs1 3eqtr3i breqtrri oveq1 fveq2d breqtrrid nsyl adantlr fprodm1s
      cmul simpr oveq2 sylan9eqr eqtrd mtand neqned ralrimiva nfv nfcsb1v nfcv
      mul01d nfne weq csbeq1a neeq1d cbvral rsp sylbir syl imp ) ACUAZEUBLZMZBN
      UCZACDUAZBUDZNUCZDXFUJZXGXHUEZAXKDXFAXIXFMZUFZXJNXOXJNOZEXIUGPZBCUHZNOZXO
      QUIUKPZXRQRPZSLZTULXSXOYBXTXOYAXOXRQAXRVBMXNAXQBCAEXIUMAXEXQMZXEGMZBVBMZA
      EGMZXGYDYCIXEEXIUNFXEEGHUOZUPJUQZURUSQVBMXOUTVAVCVDXTVEMXOUIVFVGVHVAKVIXS
      XTNQRPZSLZYBTXTQYJTVJQVKZSLQSLYJQQUTVLYKYISQVMVNVOVPVQXSYAYISXRNQRVRVSVTW
      AXOXPUFXREXIQRPZUGPZBCUHZXJWDPZNXOXRYOOXPXOBCEXIAXNWEAYCYEXNYHWBWCUSXPXOY
      OYNNWDPNXJNYNWDWFXOYNXOYMBCXOEYLUMAXEYMMZYEXNAYPYDYEAYFXGYDYPIXEEYLUNYGUP
      JUQWBURWOWGWHWIWJWKXLXHCXFUJXMXHXKCDXFXHDWLCXJNCXIBWMCNWNWPCDWQBXJNCXIBWR
      WSWTXHCXFXAXBXCXD @.
    @}

    ntrivcvgcaulem4.5 @e |- ( ( ph /\ x e. RR+ ) ->
      E. n e. Z A. q e. ( ZZ>= ` n )
       ( abs ` ( prod_ k e. ( n ... q ) A - 1 ) ) < x ) @.

    ntrivcvgcaulem4 @p |- ( ( ph /\ x e. RR+ ) ->
      E. j e. ( ZZ>= ` K ) A. p e. ( ZZ>= ` j )
      ( abs ` ( prod_ k e. ( ( j + 1 ) ... p ) A - 1 ) ) < ( x / 2 ) ) @= ? @.

    @{
    @d j p @. @d j ph @. @d j x @. @d K p @. @d p ph @. @d p x @. @d A m @.
    @d j k @. @d j m @. @d K k @. @d k m @. @d K m @. @d k p @. @d k ph @.
    @d k x @. @d m ph @.

    @( Lemma for ~ ntrivcvgcau .  Translate final hypothesis into
       a Cauchy-like criterion.  (Contributed by Scott Fenton, 30-Dec-2017.) @)
    ntrivcvgcaulem5 @p |- ( ( ph /\ x e. RR+ ) ->
     E. j e. Z A. p e. ( ZZ>= ` j )
       ( abs ` ( prod_ k e. ( K ... p ) A - prod_ k e. ( K ... j ) A ) )
                 < x ) @=
      ( wcel wa co cv crp c1 caddc cfz cprod cmin cabs cfv c2 cdiv clt wbr wral
      cuz wrex ntrivcvgcaulem4 wss eleqtrdi uzss sseqtrrdi adantr sseld adantrd
      syl wi w3a cmul fzfid simplll simpll elfzuz uztrn2 syl2an syl2anc fprodcl
      cr cc abscld 3adant3 simpl peano2uzs ax-1cn subcld simplr rphalfcld rpred
      2re a1i cc0 cle absge0d simprl eleq1 anbi2d prodeq1d oveq1d fveq2d breq1d
      weq oveq2 imbi12d chvarv ntrivcvgcaulem2 simp3 ltmul12ad wceq c0 eluzelre
      cin ad2antrl fzdisj cun simprr elfzuzb sylanbrc fzsplit fprodsplit muls1d
      ltp1d eqtr4d absmuld eqtr2d simp1r rpcn 2cn 2ne0 divcan2d 3brtr3d anassrs
      wne 3expia ralimdva expimpd jcad reximdv2 mpd ) ABUAZUBRZSZDUAZUCUDTZLUAZ
      UETZCEUFZUCUGTZUHUIZYRUJUKTZULUMZLUUAUOUIZUNZDHUOUIZUPHUUCUETZCEUFZHUUAUE
      TZCEUFZUGTZUHUIZYRULUMZLUUJUNZDJUPABCDEFGHIJKLMNOPQUQYTUUKUUTDUULJYTUUAUU
      LRZUUKSUUAJRZUUTYTUVAUVBUUKYTUULJUUAAUULJURYSAUULIUOUIZJAHUVCRUULUVCURAHJ
      UVCNMUSIHUTVEMVAVBVCVDYTUVAUUKUUTYTUVASUUIUUSLUUJYTUVAUUCUUJRZUUIUUSVFYTU
      VAUVDSZUUIUUSYTUVEUUIVGZUUPUHUIZUUGVHTZUJUUHVHTZUURYRULUVFUVGUJUUGUUHYTUV
      EUVGVQRUUIYTUVESZUUPUVJUUOCEUVJHUUAVIUVJEUAZUUORZSAUVKJRZCVRRZAYSUVEUVLVJ
      UVJHJRZUVKUULRZUVMUVLUVJAUVOAYSUVEVKZNVEZUVKHUUAVLIUVKHJMVMZVNOVOVPZVSVTU
      JVQRUVFWHWIYTUVEUUGVQRUUIUVJUUFUVJUUEUCUVJUUDCEUVJUUBUUCVIUVJUVKUUDRZSAUV
      MUVNAYSUVEUWAVJUVJUUBJRZUVKUUBUOUIRUVMUWAUVJUVBUWBYTUVOUVAUVBUVEAUVOYSNVB
      UVAUVDWAIUUAHJMVMVNIUUAJMWBVEUVKUUBUUCVLIUVKUUBJMVMVNOVOVPZUCVRRUVJWCWIWD
      ZVSVTYTUVEUUHVQRUUIUVJUUHUVJYRAYSUVEWEWFWGVTYTUVEWJUVGWKUMUUIUVJUUPUVTWLV
      TYTUVEUVGUJULUMZUUIUVJAUVAUWEUVQYTUVAUVDWMZACEDHIJMNOAFUAZUULRZSZHUWGUETZ
      CEUFZUCUGTZUHUIZUCUJUKTZULUMZVFAUVASZUUPUCUGTZUHUIZUWNULUMZVFFDFDWTZUWIUW
      PUWOUWSUWTUWHUVAAUWGUUAUULWNWOUWTUWMUWRUWNULUWTUWLUWQUHUWTUWKUUPUCUGUWTUW
      JUUOCEUWGUUAHUEXAWPWQWRWSXBPXCXDVOVTYTUVEWJUUGWKUMUUIUVJUUFUWDWLVTYTUVEUU
      IXEXFYTUVEUVHUURXGUUIUVJUURUUPUUFVHTZUHUIUVHUVJUUQUXAUHUVJUUQUUPUUEVHTZUU
      PUGTUXAUVJUUNUXBUUPUGUVJUUOUUDCUUMEUVJUUAUUBULUMUUOUUDXJXHXGUVJUUAUVAUUAV
      QRYTUVDHUUAXIXKXTHUUAUUBUUCXLVEUVJUUAUUMRZUUMUUOUUDXMXGUVJUVAUVDUXCUWFYTU
      VAUVDXNUUAHUUCXOXPUUAHUUCXQVEUVJHUUCVIUVJUVKUUMRZSAUVMUVNAYSUVEUXDVJUVJUV
      OUVPUVMUXDUVRUVKHUUCVLUVSVNOVOXRWQUVJUUPUUEUVTUWCXSYAWRUVJUUPUUFUVTUWDYBY
      CVTUVFYSUVIYRXGAYSUVEUUIYDYSYRUJYRYEUJVRRYSYFWIUJWJYKYSYGWIYHVEYIYLYJYMYN
      YOYPYQ @.
    @}
  @}
  $)

$( Lines 810744-810769. $)
  $(
  @{
    @d a n @.  @d a p @.  @d a q @.  @d n p @.  @d n q @.  @d P a @.  @d P n @.
    @d P p @.  @d p q @.  @d P q @.  @d p x @.  @d P x @.  @d Q a @.  @d Q n @.
    @d Q p @.  @d Q q @.  @d q x @.  @d Q x @.  @d R a @.  @d R n @.  @d R p @.
    @d R q @.  @d R x @.
    @( Three points are colinear iff there is a line through all three of
       them.  Theorem 6.23 of [Schwabhauser] p. 46.  (Contributed by Scott
       Fenton, 7-Nov-2013). @)
    colinline @p |- ( ( Q e. V /\ R e. W ) -> ( P Colinear <. Q , R >. <->
          E. a e. LinesEE ( P e. a /\ Q e. a /\ R e. a ) ) ) @=
      ( vp vq vn vx wcel wa cop ccolin wbr cv w3a clines2 wrex wne cline2 co
      wceq cee cfv cn wi ellines df-3an cab fvline eqeq2d cvv eleq2 3anbi123d
      breq1 eqid elab4g 3anbi123i bitrdi pm5.32i 3an6 biimtrid adantld expd
      sylbid sylan2br expr impd anassrs rexlimdva rexlimivv sylbi rexlimiv
      impbid1 ) BDKCEKLABCMNOZAFPZKZBVQKZCVQKZQZFRS?WAVPFRVQRKGPZHPZTZVQWBWCUAU
      BZUCZLZHIPZUDUEZSZGWISIUFSWAVPUGZVQIHGUHWJWKIGUFWIWHUFKZWBWIKZLWGWKHWIWLW
      MWCWIKZWGWKUGWLWMWNLZLWDWFWKWLWOWDWFWKUGZWOWDLWLWMWNWDQZWPWMWNWDUIWLWQLZW
      FVQJPZWBWCMZNOZJUJZUCZWKWRWEXBVQJWBWCWHUKULWRXCWAVPXCWALXCAUMKZAWTNOZLZBU
      MKZBWTNOZLZCUMKZCWTNOZLZQZLWRVPXCWAXMXCWAAXBKZBXBKZCXBKZQXMXCVRXNVSXOVTXP
      VQXBAUNVQXBBUNVQXBCUNUOXNXFXOXIXPXLXAXEJAXBWSAWTNUPXBUQZURXAXHJBXBWSBWTNU
      PXQURXAXKJCXBWSCWTNUPXQURUSUTVAWRXMVPXCXMXDXGXJQXEXHXKQLWRVPXDXEXGXHXJXKV
      B?VCVDVCVEVFVGVHVIVJVKVLVMVNVO @.
      @( [19-Apr-2014] @) @( [7-Nov-2013] @)
  @}
  $)

$( Lines 811037-811085. $)
  $(
  @{ @d t y @. @d t z @. @d x y @.
     @( The hereditarily finite sets are a subset of the finite sets. @)
     hfssfin @p |- HF C_ Fin @=
       ( vx vy vt vz cr1 com cfn wss cv wcel cfv wceq con0 cvv fveq2 sseq1d weq
       c0 eqsstri syl chf cima cuni df-hf wral wrex wfun wf1 r111 f1fun fvelima
       ax-mp mpan wi csuc r10 0ss cpw r1suc sylibrd finds sseq1 biimpd rexlimiv
       nnon com12 rgen unissb mpbir ) UAEFUBZUCZGUDVKGHAIZGHZAVJUEVMAVJVLVJJZBI
       ZEKZVLLZBFUFZVMEUGZVNVRMNEUHVSUIMNEUJULBVLFEUKUMVQVMBFVOFJVPGHZVQVMUNCIZ
       EKZGHREKZGHDIZEKZGHZWDUOZEKZGHZVTCDVOWARLWBWCGWAREOPCDQWBWEGWAWDEOPWAWGL
       WBWHGWAWGEOPCBQWBVPGWAVOEOPWCRGUPGUQSWDFJZWFWEURZGHWI?WJWHWKGWJWDMJWHWKL
       WDVEWDUSTPUTVAVQVTVMVQVTVMVPVLGVBVCVFTVDTVGAVJGVHVIS @.
       @( [20-Jul-2015] @)

     @( Any finite set of HF sets is itself an HF set. @)
     hffinhf @p |- ( ( A C_ HF /\ A e. Fin ) -> A e. HF ) @= ? @.

  @}

  @{ @d A z @. @d x z @. @d y z @. @d A a @. @d a b @. @d A b @. @d a c @.
     @d A c @. @d a w @. @d A w @. @d a x @. @d a y @. @d a z @. @d b c @.
     @d b x @. @d b y @. @d b z @. @d c x @. @d c y @. @d c z @. @d w x @.
     @d w y @. @d w z @.

     @( Induction rule for hereditarily finite sets.  If the empty class
        is in a class ` A ` , and ` A ` is closed under adjunction of HF sets,
        then all HF sets are elements of ` A ` . @)
     hfind @p |- ( ( (/) e. A /\ A. x e. A A. y e. A ( ( x e. HF /\ y e. HF )
           -> ( x u. { y } ) e. A ) ) -> HF C_ A ) @=
       ( vz vw va vb vc c0 wcel cv chf wa wi wral crnk cfv com wceq wal csn cun
       wrex risset eqeq1 imbi1d albidv fveq2 eqeq2d eleq1 imbi2d imbi12d cbvalv
       weq bitrdi nn0suc eqcom vex rankeq0 bicomi bitr3i biimprd
       biimtrdi adantrd
       com23 a1dd a1i jaod mpd bi2.04 albii 19.21v bitri ralbii r19.21v 3imtr4g
       a2d alrimdv omsinds sp syl com12 rexlimdv biimtrid elhf2 anbi12i 2ralbii
       imbi1i anbi2i 3imtr4i ssrdv ) ICJZAKZLJZBKZLJZMZWMWOUAUBCJZNZBCOACOZMZDL
       CWLWMPQRJZWOPQRJZMZWRNZBCOACOZMZDKZPQZRJZXHCJZNXAXHLJZXKNXJEKZXISZERUCXG
       XKEXIRUDXGXNXKERXMRJZXGXNXKNXOXNXGXKXOXNXGXKNZNZDTZXQFKZXISZXPNZDTZGKZHK
       ZPQZSZXGYDCJZNZNZHTZXRFGXMFGUNZYBYCXISZXPNZDTYJYKYAYMDYKXTYLXPXSYCXIUEUF
       UGYMYIDHDHUNZYLYFXPYHYNXIYEYCXHYDPUHUIYNXKYGXGXHYDCUJUKULUMUOFEUNZYAXQDY
       OXTXNXPXSXMXIUEUFUGXSRJZYJGXSOZYADYPXGYFYGNZHTZGXSOZNZXGXTXKNZNYQYAYPXGY
       TUUBYP?XGYTUUBNNZ?XSUPYPXSISZUUC?UUDUUCNYPUUDXGUUBYTUUDWLUUBXFUUDXTWLXKU
       UDXTXHISZWLXKNUUDXTIXISZUUEXSIXIUEUUFXIISZUUEXIIUQUUEUUGXHDURZUSUTVAUOUU
       EXKWLXHICUJVBVCVEVDVFVG?VHVIVQYQXGYSNZGXSOUUAYJUUIGXSYJXGYRNZHTUUIYIUUJH
       YFXGYGVJVKXGYRHVLVMVNXGYSGXSVOVMXTXGXKVJVPVRVSXQDVTWAVEWBWCWDWTXFWLWSXEA
       BCCWQXDWRWNXBWPXCWMAURWEWOBURWEWFWHWGWIXLXJXKXHUUHWEWHWJWK @.
       @( [17-Jul-2015] @)
  @}
  $)

$( Lines 828422-828430. $)
$(
${
  bj-mptval2.1 $e |- ( ph -> ( x = <. X , Y >. -> B = C ) ) $.
  @( Value of a function given in maps-to notation.  (Contributed by BJ,
     30-Dec-2020.) @)
    bj-mptval2 $p |- ( ph -> ( X ( x e. A |-> B ) Y ) = C ) $=
     ? $.
$}
$)

$( Lines 828574-828589. $)
$(
  ${
    bj-curval.x $e |- ( ph -> X e. U ) $.
    bj-curval.y $e |- ( ph -> Y e. V ) $.
    bj-curval.z $e |- ( ph -> Z e. W ) $.
    @( Value of the currying function.  (Contributed by BJ, 30-Dec-2020.) @)
    bj-curval $p |- ( ph -> ( curry_ ` <. X , Y , Z >. ) =
                   ( f e. ( ( X X. Y ) -Set-> Z ) |->
                     ( a e. X |-> ( b e. Y |-> ( f ` <. a , b >. ) ) ) ) ) $=
      (  ) ? $.

    @( Property of currying.  (Contributed by BJ, 30-Dec-2020.) @)
    bj-cur $p |- ( ph -> ( curry_ ` <. X , Y , Z >. ) e.
            ( ( ( X X. Y ) -Set-> Z ) -Set-> ( X -Set-> ( Y -Set-> Z ) ) ) ) $=
      (  ) ? $.
$)

$( Lines 829198-829211. $)
$(
  @( The modulo of a number is equal to itself when the number is in the right
     interval.  Not proved from ~ modid because we want to use intervals more
     consistently.  (Contributed by BJ, 29-Jun-2019.)
     (Proof modification is discouraged.) @)
  bj-modid $p |- ( B e. RR+ -> ( A e. ( 0 [,) B ) -> ( A mod B ) = A ) ) $=
    (  ) ? $.

  @( Translation of an open interval.  Remark: in ~ icoshft, ` A , B ` may be
     in ` RR* ` .  (Contributed by BJ, 29-Jun-2019.) @)
  bj-iooshft $p |- ( ( A e. RR* /\ B e. RR* ) -> ( C e. RR ->
        ( X e. ( A (,) B ) -> ( X + C ) e. ( ( A + C ) (,) ( B + C ) ) ) ) ) $=
    (  ) ? $.
$)

$( Lines 829582-829600. $)
  $( Define the temporary real "one-half".  Once the machinery is developed,
     the real number "one-half" is commonly denoted by ` ( 1 / 2 ) ` .
     (Contributed by BJ, 4-Feb-2023.)  (New usage is discouraged.)

     TODO:

     $p |- 1/2 e.  R. $= ? $.  ( ~ riotacl )

     $p |- -. 0R = 1/2 $= ? $.  (since -.  ( 0R +R 0R ) = 1R )

     $p |- 0R <R 1/2 $= ? $.

     $p |- 1/2 <R 1R $= ? $.

     $p |- ( {R `` 0R ) = 0R $= ? $.

     $p |- ( {R `` 1/2 ) = 1/2 $= ? $.

     df-minfty $a |- minfty = ( inftyexpitau `` <. 1/2 , 0R >. ) $. $)

$( Lines 830424-830431. $)
$(
  @( Value of a finite sum.  (Contributed by BJ, 9-Jun-2019.) @)
  bj-finsumval1 $p |- ( ph ->
   ( A FinSum B ) = ( iota s E. f ( f : ( 1 ... ( # ` I ) ) -1-1-onto-> I /\
   s = ( seq 1 ( ( +g ` A ) , ( n e. NN |->
                                   ( B ` ( f ` n ) ) ) ) ` ( # ` I ) ) ) ) ) $=
    (  ) ? $.
$)

$( Lines 830434-830451. $)
$(
  @( Value of a finite sum.  (Contributed by BJ, 9-Jun-2019.) @)
  bj-finsumval2 $p |- ( A e. CMnd ->
    ( ( m e. NN0 /\ B : ( 1 ... m ) --> ( Base ` A ) ) -> ( A FinSum B ) =
                ( seq 1 ( ( +g ` A ) , ( n e. NN |-> ( B ` n ) ) ) ` m ) ) ) $=
    (  ) ? $.

  @( The sum of the empty set is the identity.  (Contributed by BJ,
     9-Jun-2019.) @)
  bj-finsum0 $p |- ( A e. CMnd -> ( A FinSum (/) ) = ( 0g ` A ) ) $=
    (  ) ? $.

  @( The sum of a singleton is the element of that singleton.  (Contributed by
     BJ, 9-Jun-2019.) @)
  bj-finsum1 $p |- ( A e. CMnd -> ( B e. V ->
               ( x e. ( Base ` A ) -> ( A FinSum { <. B , x >. } ) = x ) ) ) $=
    (  ) ? $.
$)

$( Lines 866799-866818. $)
$(
  @{
    nfded2a.1 @e |- ( ph -> F/_ x A ) @.
    nfded2a.2 @e |- ( ph -> F/_ x B ) @.
    nfded2a.3 @e |- ( ph -> C = D ) @.
    nfded2a.4 @e |- F/_ x C @.
    @( A deduction theorem that converts a not-free inference directly to
       deduction form.  The first 2 hypotheses are the hypotheses of the
       deduction form.  The third is an equality deduction (e.g. ` ( ph `
       ` -> <. { y | A. x y e. A } , { y | A. x y e. B } >. = <. A , B >. ) `
       for ~ nfopd ) that starts from ~ abidnf .  The last is assigned to the
       inference form (e.g.,
       ` F/_ x <. { y | A. x y e. A } , { y | A. x y e. B } >. ` for ~ nfop )
       whose hypotheses are satisfied using ~ nfaba1 .  (Contributed by NM,
       13-Nov-2020.) @)
    nfded2a @p |- ( ph -> F/_ x D ) @=
      ? ? ? nfded2a.4 ? ? ? ? ? ? nfded2a.1 nfded2a.2 jca ? ? ? ? ? ? nfceqdf
      syl mpbii @.
  @}
$)

$( Lines 866856-866870. $)
$(
  @{
    @d k x y @.  @d k y ph @.  @d k y A @.
    nfprodd.1 @e |- ( ph -> F/_ x A ) @.
    nfprodd.2 @e |- ( ph -> F/_ x B ) @.
    @( Bound-variable hypothesis builder for product: if ` x ` is (effectively)
       not free in ` A ` and ` B ` , it is not free in ` prod_ k e. A B ` .
       (Contributed by NM, 14-Nov-2020.) @)
    nfprodd @p |- ( ph -> F/_ x prod_ k e. A B ) @=
      ( vy vj cv wcel wal cab cprod wnfc wa wceq abidnf prodeq1d nfaba1 nfcv id
      adantr a1i nfcsbd syl 3eqtr4g adantl eqtrd nfcprod nfded2 ) ABCDHJZCKZBLH
      MZULDKZBLHMZENZCDENZFGBCOZBDOZPUQCUPENZURUSUQVAQUTUSUNCUPEBHCRSUCUTVAURQU
      S????????????????BIJUAUD?UBUE?UF??UGUHUIBUNUPEUMBHTUOBHTUJUK @.
  @}
$)

$( Lines 875767-875776. $)
$(
    @( If the join three non-colinear atoms is less than or equal to three
       others, then the others are also non-colinear. @)
    3atne @p |- ( ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\
     ( S e. A /\ T e. A /\ U e. A ) ) /\ ( -. R .<_ ( P .\/ Q ) /\ P =/= Q )
        /\ ( ( P .\/ Q ) .\/ R ) .<_ ( ( S .\/ T ) .\/ U ) )
     -> ( S =/= T /\ -. U .<_ ( S .\/ T ) ) ) @=
      ? @.
      @( [23-Jun-2012] @)
$)

$( Lines 892757-892762. $)
    $( Part of proof of Lemma E in [Crawley] p. 113. $)
$(
    cdleme31sn1sv $p |- ( ( ( R e. A /\ -. R .<_ W ) /\ R .<_ ( P .\/ Q ) )
            -> [_ R / s ]_ N = [_ R / s ]_ G ) $=
      ? $.
$)

$( Lines 910491-910504. $)
    $( Part of proof after Lemma N of [Crawley] p. 122.  Reverse ordering
       property. TODO: needed? shorten other proof with it? $)
$(
    dihord2d $p |- ( ( ( K e. HL /\ W e. H ) /\ ( X e. B /\ Y e. B
      /\ ( I ` ( X ./\ W ) ) C_ ( ( J ` R ) .(+) ( I ` ( Y ./\ W ) ) ) )
    /\ ( f e. T /\ ( R ` f ) .<_ ( X ./\ W ) ) )
       -> <. f , O >. e. ( I ` ( Y ./\ W ) ) ) $=
      ( chlt wcel wa co cfv wss w3a cv wbr cop wceq wb simp1 cid cres cvv cltrn
      cmpt fvex eqeltri mptex dibopelval3 syl12anc mpbird ) MUMUNQIUNUOZRBUNSBU
      NRQOUPZJUQCKUQSQOUPZJUQZDUPURUSZGUTZEUNZWBCUQZVRNVAUOZUSZWBPVBVTUNZWCWDVS
      NVAUOPPVCUOZ?WFVQVSBUNVSQNVAWGWHVDVQWAWEVE??BCPEHWBIJMNPUMQVSTUAUEUJUKULU
      FPHEVFBVGZVJVHULHEWIEQMVIUQZUQVHUJQWJVKVLVMVLVNVOVP $.
      @( [3-Mar-2014] @)
$)

$( Lines 911939-911958. $)
$(
  @{
    @d s .<_ @.  @d s E @.  @d g s F @.  @d g s H @.  @d g s K @.  @d g s R @.
    @d g s T @.  @d g s W @.
    dih1dim.l @e |- .<_ = ( le ` K ) @.
    dih1dim.h @e |- H = ( LHyp ` K ) @.
    dih1dim.t @e |- T = ( ( LTrn ` K ) ` W ) @.
    dih1dim.r @e |- R = ( ( trL ` K ) ` W ) @.
    dih1dim.e @e |- E = ( ( TEndo ` K ) ` W ) @.
    dih1dim.i @e |- I = ( ( DIsoH ` K ) ` W ) @.
    @( Two expressions for the 1-dimensional subspaces of  vector space
       A (when ` F ` is a nonzero vector i.e. non-identity translation).
       Remark after Lemma L in [Crawley] p. 120 line 21. @)
    dih1dim @p |- ( ( ( K e. HL /\ W e. H ) /\ F e. T )
      -> ( I ` ( R ` F ) ) = { g e. T | E. s e. E g = ( s ` F ) } ) @=
      ? @.
      @( [15-Oct-2013] @)
  @}

$)

$( Lines 911960-911977. $)
$(
  @{
    @d s .<_ @.  @d s E @.  @d g s F @.  @d g s H @.  @d g s K @.  @d g s R @.
    @d g s T @.  @d g s W @.
    dia1dimx.l @e |- .<_ = ( le ` K ) @.
    dia1dimx.h @e |- H = ( LHyp ` K ) @.
    dia1dimx.t @e |- T = ( ( LTrn ` K ) ` W ) @.
    dia1dimx.r @e |- R = ( ( trL ` K ) ` W ) @.
    dia1dimx.e @e |- E = ( ( TEndo ` K ) ` W ) @.
    dia1dimx.i @e |- I = ( ( DIsoA ` K ) ` W ) @.
    @( Two expressions for the 1-dimensional subspaces of partial vector space
       A (when ` F ` is a nonzero vector i.e. non-identity translation).
       Remark after Lemma L in [Crawley] p. 120 line 21. @)
    dia1dimx @p |- ( ( ( K e. HL /\ W e. H ) /\ F e. T )
      -> ( I ` ( R ` F ) ) = { g e. T | E. s e. E g = ( s ` F ) } ) @=
?      @.
  @}
$)

$( Lines 912337-912362. $)
      $( Isomorphism H of a lattice glb when the glb is under the
         fiducial hyperplane ` W ` . $)
$(
      dihglbb $p |- ( ( ( K e. HL /\ W e. H ) /\ ( S C_ B /\ S =/= (/) )
          /\ ( G ` S ) .<_ W )
       -> ( I ` ( G ` S ) ) = |^|_ x e. S ( I ` x ) ) $=
        ( vf vs chlt wcel wa wss c0 wne cfv wbr w3a wrel cv ciin wceq
        dihvalrel
        3ad2ant1 wrex wex simp2r n0 sylib simpr simpl1 syl jca ex eximdv df-rex
        mpd sylibr reliin id cop wb simp1 ccla simp1l hlclat clatglbcl syl2anc
        simp2l simp3 vex dihopelvalbN syl12anc an32 wral simpl1l simprl
        trlcl
        simpl2l clatleglb syl3anc bitrd pm5.32da bitrid cvv opex eliin bicomi
        ax-mp bitrdi eqrelrdv2 syl21anc ) PURUSZTMUSZUTZFCVAZFVBVCZUTZFLVDZTQVE
        ZVFZYGNVDZVGZAFAVHZNVDZVIZVGZYIYJYNVJYCYFYKYHMNPTYGUDUEVKVLYIYMVGZAFVMZ
        YOYIYLFUSZYPUTZAVNZYQYIYRAVNZYTYIYEUUAYCYDYEYHVOAFVPVQYIYRYSAYIYRYSYIYR
        UTZYRYPYIYRVRUUBYCYPYCYFYHYRVSMNPTYLUDUEVKVTWAWBWCWEYPAFWDWFAFYMWGVTYIW
        HYIUPUQYJYNYIUPVHZUQVHZWIZYJUSZUUCGUSZUUCEVDZYGQVEZUTUUDSVJZUTZUUEYNUSZ
        YIYCYGCUSZYHUUFUUKWJYCYFYHWKYIPWLUSZYDUUMYIYAUUNYAYBYFYHWMPWNZVTYCYDYEY
        HWQCFLPUBUCWOWPYCYFYHWRCEUUDGIUUCMNPQSURTYGUBUFUDUKULUOUEUQWSWTXAYIUUK?
        UULUUKUUGUUJUTZUUIUTYI?UUGUUIUUJXBYIUUPUUI?YIUUPUTZUUIUUHYLQVEAFXCZ?UUQ
        UUNUUHCUSZYDUUIUURWJUUQYAUUNYAYBYFYHUUPXDUUOVTUUQYCUUGUUSYCYFYHUUPVSYIU
        UGUUJXECEGUUCMPTUBUDUKULXFWPYDYEYCYHUUPXGACFLPQUUHUBUFUCXHXI?XJXKXLYI?U
        UEYMUSAFXCZUUL?UULUUTUUEXMUSUULUUTWJUUCUUDXNAUUEFYMXMXOXQXPXRXJXJXSXT
        $.
$)

$( Lines 919761-919766. $)
    $( Value of the map defined by ~ df-mapd at an atom. $)
$(
     mapd1dim2 $p |- ( ph -> ( M ` Q ) e. B ) $=
      ( dvhlmod lduallmod eqid islsat syl mpbird ) ??????????UCAFHIMNOUAUEUF?
      ????????UGZUKUKUDUHUIUJ $.
  $)

$( Lines 919784-919790. $)
    $( Value of the map defined by ~ df-mapd at the span of a singleton. $)
$(
     mapd1dim3 $p |- ( ph -> ( M ` ( N ` { X } ) ) = ( J ` { G } ) ) $=
      ( vf csn cfv cv wss crab eqtrd sseq1d rabbidv eqcomd dvhlvec ldual1dim
      ) AOUKKULJULEIULUJUMIULUNUJDUOZEUKGULZ??????????UP????????????UIUQURUSUP
      AVCVBABUJDEIGCUBUCUDUEACFHNPQUFUTUHVAUSUP $.
  $)

$( Lines 919888-919895. $)
    $( Given a dual subspace ` R ` (of functionals with closed
       kernels), construct a subspace ` Q ` that maps to it. $)
$(
     mapdrval2 $p |- ( ph -> ( M ` Q ) = R ) $=
      ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ?  mapdrval.h  mapdrval.u ? eqid
      mapdrval.f
       mapdrval.l  mapdrval.o  mapdrval.m  mapdrval.k ?  mapdval4N ? eqtrd $.
$)

$( Lines 926517-926533. $)
    $( There exists a vector ` w ` satisfying the properties of Proposition
        1 of [Baer] p. 110.  Rather than fix ` w ` as Baer does, we select
        w based on the u, v ( ` C ` , ` D ` ) chosen.  This lets us work
        with the final x and y directly and bypass the conversion of u, v
        to x, y in the last part of Baer's proof by sacrificing one
        dimension (for the existence of ` w ` ) that we already have
        available anyway.  (Alternately, we could
        have used the ` E ` of ~ hdmapevec2 for ` w ` and followed Baer's proof
        directly, which would require one less dimension.)
        TODO: not clear this is possible; it seems we need existence of
        a square-root type factor. $)
$(
    hdmapinvlem0 $p |- ( ph -> E. w e. ( V \ { O } )
      ( ( ( S ` w ) ` w ) = I /\
      C e. ( O ` { w } ) /\ D e. ( O ` { w } ) ) ) $=
? $.
$)

$( Lines 940484-940500. $)
  $(
    If this could be proved, then it would prove ~ arch .  However, proving
    ~ reltm1 from ~ sn-ltp1 is non-trivial, since the statement corresponds to
    ` 1 + A ` instead of ` A + 1 ` .  Specifically, we can show
    ` ( A -R 1 ) = ( 0 -R 1 ) + A ` , but we can only prove
    ` ( A e. RR -> A + ( 0 -R 1 ) < A ) ` .

    @( A number minus 1 is less than itself.  Compare ~ ltm1 . @)
    reltm1 $p |- ( A e. RR -> ( A -R 1 ) < A ) $=
      ? $.

    Of course, there are still further barriers if ~ arch is provable.  In the
    current proof of ~ ax-mulcom from ~ arch
    ~ https://github.com/metamath/set.mm/pull/3792#issuecomment-1910092517 we
    also need to commute ~ sn-ltmul2d and show that the inverse of a natural
    number (additively) commutes with all reals.
  $)

$( Lines 943272-943318. $)
  $(
    TODO: The proof is that <. a , b , c , ... >. has either a = 0 or a =/= 0.
    Since <. 0 , b , c , ... >. .~ <. 0 , nb, nc , ... >., the case a = 0
    corresponds to the (n-1)-dimensional projective space.  When a =/= 0, there
    is <. a , b , c , ... >. .~ <. 1 , b/a, c/a, ... >.  Since the later terms
    are irreducible it corresponds to all (n-1)-tuples of ( Base ` K ) which is
    equivalent to the construction of an affine space.  Note that the closest
    definition to affine space so far seems to be ~ df-ehl , which is specific
    to reals.

    It would be nice to use ~ df-tcph and related theorems to easily
    standardize vectors to a length (norm) of one, but such definitions require
    the scalars to be a subset of the complex numbers.  While these theorems
    may ultimately be only used by subsets of the complex numbers, intermediate
    theorems without such a hypothesis are possible.

    The most relevant theorem for this seems to be ~ f1oun , but due to the
    definition of ordered pairs it is possible for a point in the affine space
    to be equal to a point in the projective space.  It seems the closest
    theorem possible is something like:

    prjspnenm1.f $e |- F = ??? $.
    prjspnenm1.g $e |- G = ??? $.
    @( The canonical bijection from an n-dimensional projective K-space onto
       the disjoint union of the n-dimensional affine K-space and the
       (n-1)-dimensional projective space (its "hypersurface at infinity").
       (Contributed by SN, ??-???-202?.) @)
    prjspnf1om1 @p |- ( ( N e. NN /\ K e. DivRing ) ->
      ( F u. G ) : ( N PrjSpn K ) -1-1-onto-> (
        ( ( K ^m ( 0 ... ( N - 1 ) ) ) |_| ( ( N - 1 ) PrjSpn K ) ) ) @=
      ? $.

    The actual necessity is to define a modular form.  The definition goes as
    follows: consider an ` N ` -variable polynomial ` P ` whose terms _have the
    same degree_.  Crucially, given a zero (an n-dimensional vector where ` P `
    applied to the vector gives zero), all scalar multiples of that zero are
    also zeroes.  So one can define the zeroes in _projective_ ` N ` -space
    for an ` N ` -variable homogeneous polynomial.

    A ` N - 1 ` -variable non-homogeneous polynomial ` Q ` can be converted to
    an ` N ` -variable homogeneous polynomial ` P ` by adding an argument ` a `
    and defining `` ( P ` <. a , x , y , z , ... >. ) `` =
    `` ( ( a ^ ( N - 1 ) ) .s ( Q ` <. x / a , y / a , z / a , ... >. ) ) `` .

    See Wikipedia _homogeneous polynomial_, _homogeneous function_, and
    _algebraic variety_ as well as ~ df-mhp.
  $)

$( Lines 943407-943417. $)
  $( TODO:
    @( Lemma for ~ dffltz .  If two or more terms are negative, then negating
       every term produces a solution with at most one negative term.
       (Contributed by Steven Nguyen, 6-Jun-2023.) @)
    dffltzlem @p |- ( n e. ( ZZ>= ` 3 ) -> (
      E. a e. ( ZZ \ { 0 } ) E. b e. ( ZZ \ { 0 } ) E. c e. ( ZZ \ { 0 } )
      ( ( a ^ n ) + ( b ^ n ) ) = ( c ^ n ) ->
      E. x e. NN E. y e. ( ZZ \ { 0 } ) E. z e. NN
      ( ( x ^ n ) + ( y ^ n ) ) = ( z ^ n ) ) ) @=
      ? @.
  $)

$( Lines 953759-953770. $)
  $(
  @{
    mncdiv.s @e |- ( ph -> S e. ( SubRing ` CCfld ) ) @.
    mncdiv.f @e |- ( ph -> F e. ( Poly ` S ) ) @.
    mncdiv.g @e |- ( ph -> G e. ( Monic ` S ) ) @.
    @( Monic version of polynomial division algorithm, does not require
       division over the base ring. @)
    mncdivex @p |- ( ph -> E. q e. ( Poly ` S ) ( F oF - ( G oF x. q ) ) e.
          ( S Poly< ( deg ` G ) ) ) @=
      ? @.
  @}
  $)

$( Lines 953806-953818. $)
  $(
  @{
    @d x A a b @.  @d x B a b @.
    plydeg1.a @e |- F = ( x e. CC |-> ( ( A x. x ) + B ) ) @.
    @( A polynomial with 2 terms. @)
    plydeg1a @p |- ( ( A e. S /\ B e. S /\ S C_ CC ) -> F e. ( Poly ` S ) ) @=
      ? @.

    @( Degree of a polynomial with 2 terms. @)
    plydeg1b @p |- ( ( A e. CC /\ B e. CC /\ A =/= 0 ) -> ( deg ` A ) = 1 ) @=
      ? @.
  @}
  $)

$( Lines 953893-953905. $)
    $(
    @( Degree of a rational number. @)
    dgraaq @p |- ( A e. QQ -> ( degAA ` A ) = 1 ) @=
      ( va cq wcel cdgraa cfv c1 cle wbr wceq cc cneg cv cmul co caddc cmpt cc0
      oveq1d syl cdgr cply c0p wne qcn oveq2 eqid ovex fvmpt mulm1 negcl addcom
      syl2anc negid 3eqtrd eqtrd dgraaub syl22anc breqtrd cn wb caa qaa dgraacl
      nnle1eq1 mpbid ) ACDZAEFZGHIZVHGJZVGVHBKGLZBMZNOZAPOZQZUAFZGHVGVOCUBFDVOU
      CUDAKDZAVOFZRJVHVPHI??AUEZVGVRVKANOZAPOZRVGVQVRWAJVSBAVNWAKVOVLAJVMVTAPVL
      AVKNUFSVOUGVTAPUHUITVGWAALZAPOZAWBPOZRVGVTWBAPVGVQVTWBJVSAUJTSVGWBKDZVQWC
      WDJVGVQWEVSAUKTVSWBAULUMVGVQWDRJVSAUNTUOUPAVOUQUR?USVGVHUTDZVIVJVAVGAVBDW
      FAVCAVDTVHVETVF @.
      @( [25-Nov-2014] @)
    $)

$( Lines 954008-954012. $)
    $(
    @( The minimal polynomial of a rational number. @)
    mpaaq @p |- ( A e. QQ -> ( minPolyAA ` A ) = ( x e. CC |-> ( x - A ) ) ) @=
      ? @.
    $)

$( Lines 954134-954280. $)
  $(
  @{
    @d ph i a b c @.  @d B i a b c @.  @d G i a b c @.  @d F i a b c @.
    cnplyspn.b @e |- ( ph -> B e. ( SubRing ` CCfld ) ) @.
    cnplyspn.a @e |- ( ph -> A = ( ( subringAlg ` CCfld ) ` B ) ) @.
    cnplyspn.s @e |- ( ph -> S = ( ( LSpan ` A ) ` ran F ) ) @.
    cnplyspn.f @e |- ( ph -> F = ( j e. ( 0 ... ( K - 1 ) ) |-> ( R ^ j ) ) )
        @.
    @( Finite spans of powers are the values of limited-degree polynomials. @)
    cnplyspn @p |- ( ph -> ( X e. S <->
        E. f e. ( B Poly< K ) X = ( f ` R ) ) ) @=
      ? @.
  @}

    @( TODO @)
    @( Finite spans in terms of limited degree polynomials. @)
    @( Patch monic definition into itgo. @)
    @( Transitivity of finite spans. @)
    @( Forward itgofg. @)
    @( Reverse using ac6sfi. @)
    @( itgofg2 and lemmas @)
    @( start on Noetherian @)

  @{
    Xitgofglem5.b @e |- ( ph -> B e. ( SubRing ` CCfld ) ) @.
    Xitgofglem5.x @e |- ( ph -> X e. CC ) @.
    Xitgofglem5.u @e |- ( ph -> U e. ( Poly ` B ) ) @.
    Xitgofglem5.d @e |- ( ph -> D e. NN0 ) @.
    Xitgofglem5.d2 @e |- ( ph -> ( deg ` U ) < D ) @.
    Xitgofglem5.a @e |- A = ( ( subringAlg ` CCfld ) ` B ) @.
    Xitgofglem5.q @e |- Q = { x | E. i e. ( 0 ... ( D - 1 ) ) x = ( X ^ i ) }
        @.
    @( Lemma for ~ itgofg .  The span of the first ` D ` powers of ` X `
       contains all evaluations of polynomials with degree at most ` D ` . @)
    Xitgofglem5 @p |- ( ph -> ( U ` X ) e. ( ( LSpan ` A ) ` Q ) ) @=
      ? @.
  @}

  @{
    Xitgofglem4.b @e |- ( ph -> B e. ( SubRing ` CCfld ) ) @.
    Xitgofglem4.p @e |- ( ph -> P e. ( Monic ` B ) ) @.
    Xitgofglem4.x @e |- ( ph -> X e. CC ) @.
    Xitgofglem4.x0 @e |- ( ph -> ( P ` X ) = 0 ) @.
    Xitgofglem4.u @e |- ( ph -> U e. ( Poly ` B ) ) @.
    Xitgofglem4.f @e |- A = ( ( subringAlg ` CCfld ) ` B ) @.
    Xitgofglem4.g @e |- Q = { x | E. i e. ( 0 ... ( ( deg ` P ) - 1 ) )
        x = ( X ^ i ) } @.
    @( Lemma for ~ itgofg .  Use the polynomial identity to inductively prove
       that the span of Q contains all polynomial evaluations. @)
    Xitgofglem4 @p |- ( ph -> ( U ` X ) e. ( ( LSpan ` A ) ` Q ) ) @=
      ? @.
  @}

  @{
    Xitgofglem3.a @e |- ( ph -> B e. ( SubRing ` CCfld ) ) @.
    Xitgofglem3.b @e |- ( ph -> P e. ( Monic ` B ) ) @.
    Xitgofglem3.c @e |- ( ph -> X e. CC ) @.
    Xitgofglem3.d @e |- ( ph -> ( P ` X ) = 0 ) @.
    Xitgofglem3.e @e |- S = ( ( RingSpan ` CCfld ) ` ( B u. { X } ) ) @.
    Xitgofglem3.f @e |- A = ( ( subringAlg ` ( CCfld |` S ) ) ` B ) @.
    Xitgofglem3.g @e |- Q = { x | E. i e. ( 0 ... ( deg ` P ) )
        x = ( X ^ i ) } @.
    @( Lemma for ~ itgofg .  Given a polynomial witnessing the integrality of
       ` X ` , demonstrate the finite generation of ` A ` . @)
    Xitgofglem3 @p |- ( ph -> ( ( LSpan ` A ) ` Q ) = S ) @=
      ? @.
  @}

  @{
    Xitgofg.s @e |- S = ( ( RingSpan ` CCfld ) ` ( B u. { X } ) ) @.
    Xitgofg.a @e |- A = ( ( subringAlg ` ( CCfld |` S ) ) ` B ) @.
    @( Lemma for ~ itgofg . @)
    Xitgofglem2 @p |- ( ( B e. ( SubRing ` CCfld ) /\ A e. LFinGen ) ->
          X e. ( IntgOver ` B ) ) @=
      ? @.

    @( Lemma for ~ itgofg . @)
    Xitgofglem1 @p |- ( ( B e. ( SubRing ` CCfld ) /\ X e. ( IntgOver ` B ) )
        ->
          A e. LFinGen ) @=
      ? @.

    @( An element is finitely generated over a ring if and only adjoining it to
       the base ring results in a finitely spanned algebra.

       Both directions:  The ring span of a ring R and a singleton is the
       R-linear span of the powers of the singleton.  It is also the set of
       values of R-polynomials evaluated at the singleton.

       Forward:  If X is algebraic, it is the root of a monic polynomial P with
       degree D. The span of the finite set of powers (X^0 ...  X^D) is
       finitely spanned, and it is equal to the span of all the powers: it is a
       subset because the ring span is a ring which contains all the powers,
       and it also a superset, because it is a linear subspace that contains
       all of the powers (by induction).

       Reverse:  Suppose the ring of polynomial values is finitely spanned,
       that is, there is a finite set of polynomials P(i) such that any linear
       subspace that contains P(i)(X) contains all polynomials of X. Let N be
       one more than the supremum of the degrees of P(i).  By assumption (X^N)
       is in the span of P(i)(X), so there is an R-linear combination of
       P(i)(X) equal to (X^N); but an R-linear combination of R-polynomials
       with degree less than N is an R-polynomial with degree less than N, so
       let Q be an R-polynomial such that Q(X) = (X^N) and deg(Q) < N. Then
       (X^N) - Q(X) is a monic R-polynomial with X as a root, i.e., X is
       algebraic. @)
    itgofg @p |- ( B e. ( SubRing ` CCfld ) -> ( X e. ( IntgOver ` B ) <->
          A e. LFinGen ) ) @=
      ? @.
  @}

  @{
    rgspnchn.r @e |- ( ph -> R e. Ring ) @.
    rgspnchn.s @e |- ( ph -> S = ( RingSpan ` R ) ) @.
    rgspnchn.b @e |- ( ph -> B = ( Base ` R ) ) @.
    rgspnchn.x @e |- ( ph -> X C_ B ) @.
    rgspnchn.a @e |- ( ph -> A C_ B ) @.
    @( Chaining lemma for ring spans. @)
    rgspnchn @p |- ( ph -> ( R ` ( ( R ` X ) u. A ) ) = ( R ` ( X u. A ) ) ) @=
      ? @.
  @}

  @{
    itgofg2.ba @e |- ( ph -> B e. ( SubRing ` CCfld ) ) @.
    itgofg2.fi @e |- ( ph -> F e. Fin ) @.
    itgofg2.ss @e |- ( ph -> F C_ ( IntgOver ` B ) ) @.
    itgofg2.sp @e |- ( ph -> S = ( ( RingSpan ` CCfld ) ` ( B u. F ) ) ) @.
    itgofg2.al @e |- ( ph -> A = ( ( subringAlg ` ( CCfld |` S ) ) ` B ) ) @.
    @( Adjoining finitely many integral elements to a ring still gives a finite
       extension. @)
    itgofg2 @p |- ( ph -> A e. LFinGen ) @=
      ? @.
  @}

  @{
    itgocllem.a @e |- S = ( ( RingSpan ` CCfld ) ` ( R u. { X } ) ) @.
    itgocllem.b @e |- T = ( ( RingSpan ` CCfld ) ` ( S u. { Y } ) ) @.
    itgocllem.c @e |- A = ( ( subringAlg ` ( CCfld |` S ) ) ` R ) @.
    itgocllem.d @e |- B = ( ( subringAlg ` ( CCfld |` T ) ) ` S ) @.
    itgocllem.e @e |- C = ( ( subringAlg ` ( CCfld |` T ) ) ` R ) @.
    itgocllem.f @e |- Z e. { ( X + Y ) , ( X x. Y ) } @.
    @( Integrality is transitive(?). @)
    itgocllem @p |- ( ( R e. ( SubRing ` CCfld ) /\ X e. ( IntgOver ` R ) /\
          Y e. ( IntgOver ` R ) ) -> Z e. ( IntgOver ` R ) ) @=
      ? @.
  @}
  $)

$( Lines 954283-954302. $)
$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  The determinant / matrix adjugate/adjunct
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

$(
  @{
    gsumiunfi.b @e |- B = ( Base ` G ) @.
    gsumiunfi.g @e |- ( ph -> G e. CMnd ) @.
    gsumiunfi.c @e |- ( ph -> C e. Fin ) @.
    gsumiunfi.d @e |- ( ( ph /\ i e. C ) -> D e. Fin ) @.
    gsumiunfi.a @e |- ( ( ph /\ j e. A ) -> E! i e. C j e. D ) @.
    gsumiunfi.x @e |- ( ( ph /\ j e. A ) -> X e. B ) @.
    @( An iterated splitting rule for finite sums.  (Contributed by Stefan
       O'Rear, 10-Sep-2015.) @)
    gsumiunfi @p |- ( ph -> ( G gsum ( j e. A |-> X ) ) =
        ( G gsum ( i e. C |-> ( G gsum ( j e. D |-> X ) ) ) ) ) @= ? @.
  @}
$)

$( Lines 954304-954326. $)
$(
  @{
    mdetlap.d @e |- D = ( N maDet R ) @.
    mdetlap.a @e |- A = ( N Mat R ) @.
    mdetlap.b @e |- B = ( Base ` A ) @.
    mdetlap.t @e |- .x. = ( .r ` R ) @.
    mdetlap.j @e |- J = ( N maAdju R ) @.

 @(
   @{
      @( Express the cofactor as a portion of the determinant sum.
         (Contributed by Stefan O'Rear, 10-Sep-2015.) @)
      mdetlaplem @p |- ( ( R e. CRing /\ M e. B )
        -> ( J ` M ) = ( i e. N , j e. N |->  ( R gsum ( p e. { q e. P | ...
    @}
@)

    @( The Laplace formula for the determinant.  (Contributed by Stefan
       O'Rear, 9-Sep-2015.) @)
    mdetlap @p |- ( ( R e. CRing /\ M e. B /\ X e. N ) -> ( D ` M ) =
        ( R gsum ( y e. N |-> ( ( X M y ) .x. ( y ( J ` M ) X ) ) ) ) ) @= ? @.
  @}
$)

$( Lines 954700-954711. $)
$(
  @{
    isgenod.o @e |- O = ( od ` G ) @.
    isgenod.b @e |- B = ( Base ` G ) @.
    isgenod.k @e |- K = ( mrCls ` ( SubGrp ` G ) ) @.

    @( An element generates a (cyclic) group iff it has full order.
      (Contributed by Stefan O'Rear, 11-Sep-2015.) @)
    isgenod @p |- ( ( G e Grp /\ B e. Fin /\ X e. B ) ->
        ( ( K ` { X } ) = B <-> ( O ` X ) = ( # ` B ) ) ) @= ? @.
  @}
$)

$( Lines 954852-954875. $)
$(
  @{
    mon1pvr.x @e |- X = ( var1 ` R ) @.
    mon1pvr.m @e |- M = ( Monic1p ` R ) @.
    mon1pvr.d @e |- D = ( deg1 ` R ) @.
    @( Monicity and degree of the polynomial generator.  (Contributed by
       Stefan O'Rear, 12-Sep-2015.) @)
    mon1pvr @p |- ( R e. NzRing -> ( X e. M /\ ( D ` X ) = 1 ) ) @= ? @.
  @}

  @{
    mon1plin.p @e |- P = ( Poly1 ` R ) @.
    mon1plin.x @e |- X = ( var1 ` R ) @.
    mon1plin.m @e |- M = ( Monic1p ` R ) @.
    mon1plin.d @e |- D = ( deg1 ` R ) @.
    mon1plin.s @e |- .- = ( -g ` P ) @.
    mon1plin.a @e |- A = ( algSc ` P ) @.
    mon1plin.k @e |- K = ( Base ` R ) @.
    @( Monicity and degree of a linear factor.  (Contributed by Stefan O'Rear,
       12-Sep-2015.) @)
    mon1plin @p |- ( ( R e. NzRing /\ Y e. K ) ->
        ( ( X .- ( A ` Y ) ) e. M /\ ( D ` ( X .- ( A ` Y ) ) ) = 1 ) ) @= ? @.
  @}
$)

$( Lines 954954-954988. $)
$(
  @{
    @d r M @.  @d r N @.
    cytpcl.m @e |- M = ( Monic1p ` CCfld ) @.
    @( The ` N ` -th cyclotomic polynomial is a monic polynomial with complex
       coefficients.  (Contributed by Stefan O'Rear, 12-Sep-2015.) @)
    cytpcl @p |- ( N e. NN -> ( CytP ` N ) e. M ) @=
      ( vr cn wcel cfv ccnfld cmgp cc cc0 csn cdif co eqid ax-mp a1i cn0 cndrng
      cvv ccytp cpl1 cress cod ccnv cima cv1 cv cascl csg cmpt cgsu cytpval cfn
      ccmn ccrg cncrng ply1crng crngmgp chash cphi cidom c1 cneg cdiv ccxp wceq
      c0g c2 cdomn cdr drngdomn isidom mpbir2an id proot1ex cui cnfldbas cnfld0
      drngui oveq2i proot1hash syl3anc phicl nnnn0 syl eqeltrd wb cnvexg imaexg
      fvex mp2b hashclb sylibr csubmnd cnzr drngnzr mon1psubm cdg1 cdm cnvimass
      wa unitgrpbas odf fdmi sseqtri difss sstri adantl mon1plin sylancr simpld
      sseli fmptd fisuppfi gsumsubmclOLD )
      BEFZBUAGHUBGZIGZDHIGZJKLZMZUCNZUDGZUEZB
      LZUFZHUGGZDUHZXRUIGZGXRUJGZNZUKZULNAYJXRXSYCYKBYDYHDYCOZYDOZXROZYHOZXSOZY
      KOZYJOZUMXQYGAYMXSUNXSVHGZUUAOXSUOFZXQXRUPFZUUBHUPFZUUCUQXRHYPURPXRXSYRUS
      PQXQYGUTGZRFZYGUNFZXQUUEBVAGZRXQHVBFZXQVCVDVIBVENVFNZYGFUUEUUHVGUUIXQUUIU
      UDHVJFZUQHVKFZUUKSHVLPHVMVNQXQVOYCBYDYNYOVPHYCBYDUUJYBHVQGXTUCJHKVRVSSVTZ
      WAYOWBWCXQUUHEFUUHRFBWDUUHWEWFWGYGTFZUUGUUFWHYDTFYETFUUNYCUDWKYDTWIYEYFTW
      JWLYGTWMPWNZAXSWOGFZXQHWPFZUUPUULUUQSHWQPZXRHXSAYPCYRWRPQXQDYGYLAYMXQYIYG
      FZXBZYLAFZYLHWSGZGVCVGZUUTUUQYIJFZUVAUVCXBUURUUSUVDXQYGJYIYGYBJYGYDWTYBYD
      YFXAYBRYDYCYDYBHYBYCUUMYNXCYOXDXEXFJYAXGXHXMXIYJUVBXRHYKJAYHYIYPYQCUVBOYS
      YTVRXJXKXLYMOXNZXQYGATUUALMYMUUOUVEXOXPWG @.
      @( [12-Sep-2015] @)
  @}

  @{
    cytpdeg.d @e |- D = ( deg1 ` CCfld ) @.
    @( The ` N ` -th cyclotomic polynomial has degree ` ( phi `` N ) ` .
       (Contributed by Stefan O'Rear, 12-Sep-2015.) @)
    cytdeg @p |- ( N e. NN -> ( D ` ( CytP ` N ) ) = ( phi ` N ) ) @= ? @.
  @}
$)

$( Lines 974838-974849. $)
  $( BEGIN WIP

  ${
  relexpempty.1 $e |- ( ph -> Rel R ) $.
  relexpempty.2 $e |- ( ph -> R e. V ) $.
  relexpempty.3 $e |- ( ph -> N e. NN0 ) $.
  relexpempty.4 $e |- ( ph -> ( dom ( R ^r N ) i^i ran ( R ^r N ) ) = (/) ) $.
  relexpempty $p |- ( ph -> ( M e. NN -> ( R ^r ( N + M ) ) = (/) ) ) $=
      ? $.
  $}

  END WIP $)

$( Lines 975265-975284. $)
  $(
    $d x y r R $.  $d x y r A $.  $d x y V $.
    %( When the image of a class is a subclass (the relation is hereditary in
       that class) then the transitive closure of the restriction is equal to
       the restriction of the transitive closure of that relation. %)
    trclubgres $p |- ( ( R e. V /\ ( R " A ) C_ A ) ->
                       |^| { r | ( ( R |` A ) C_ r /\ ( r o. r ) C_ r ) } =
                       ( |^| { r | ( R C_ r /\ ( r o. r ) C_ r ) } |` A ) ) $=
      ( vx vy wcel wss wa cres cv cab cint wrel wb wal cvv relres wi a1i resexg
      cima ccom cop wceq jctir adantr cxp cdm crn trclub xpss sstrdi df-rel syl
      sylibr opex elintab resss sstr2 anim1d imim1d alimdv impbid anbi1i bicomd
      ax-mp jcad 3bitrd vex opelres bitrd gen2 nfv 19.21-2 biimpi eqrel biimpar
      jca ) BCGZBAUBAHZIZBAJZDKZHWDWDUCWDHZIZDLMZNZBWDHWEIZDLMZAJZNZIZEKZFKZUDZ
      WGGZWPWKGZOZFPEPZIWGWKUEZWBWMWTWBWHWLWBWCQGZWCNZIZWHVTXDWAVTXBXCBACUABARU
      FUGXDWGQQUHZHWHXDWGWCUIZWCUJZUHXEWCQDUKXFXGULUMWGUNUPUOWJARUFWBWSSZFPEPZW
      BWTSZXHEFWBWQWPWJGZWNAGZIZWRWBWQWFWPWDGZSDPZWIXNSDPZXLIZXMWQXOOWBWFDWPWNW
      OUQZURT?????????????????????????US???UTVGTVAVBVC?VH?VDWBXMXQXMXQOWBXKXPXL
      WIDWPXRURVETVFVIWBWRXMWRXMOWBWNWOWJAFVJVKTVFVLVMXIXJWBWSEFWBEVNWBFVNVOVPV
      GVSWMXAWTEFWGWKVQVRUO $.
  $)

$( Lines 975286-975295. $)
  $(
    $d r A $.  $d r B $.  $d r R $.
    %( Two ways of expressing the transitive closure of the converse of a
       binary relation.  %)
    brcnvtrclfv2 $p |- ( ( R e. U /\ A e. V /\ B e. W )
                     -> ( A `' ( t+ ` R ) B
                          <-> A. r ( ( R C_ `' r /\ ( r o. r ) C_ r )
                                     -> A r B ) ) ) $=
      ? $.
  $)

$( Lines 975297-975302. $)
  $(
    %( Condition when the restriction of the transitive closure is equal to the
       transitive closure of the restriction. %)
    trclfvres $p |- ( ( ( R e. V /\ A e. W ) /\ ( B C_ A /\ ( R " A ) C_ B ) )
               -> ( ( t+ ` R ) |` A ) = ( t+ ` ( R |` A ) ) $= ? $.
  $)

$( Lines 975304-975314. $)
  $(
    %( The image under the transitive closure of a relation may be decomposed
       into the image under the relation and the image under the transitive
       closure of that image. %)
    trclfvimadecom $p |- ( R e. V ->
                           ( ( t+ ` R ) " A )
                           = ( ( R " A ) u. ( ( t+ ` R ) " ( R " A ) ) ) ) $=
      ( wcel ctcl cfv ccom cun wceq cima imaeq1 imaundir imaco uneq2i eqtri syl
      eqtrdi ) BCDBEFZBRBGZHZIZRAJZBAJZRUCJZHZI?UAUBTAJZUERTAKUFUCSAJZHUEBSALUG
      UDUCRBAMNOQP $.
  $)

$( Lines 975316-975321. $)
  $(
    %( Upper bound for the restriction of the transitive closure. %)
    trclfvresub $p |- ( ( ( R e. V /\ A e. W )
                        /\ ( B C_ A /\ ( R " A ) C_ B ) )
               -> ( ( t+ ` R ) |` A ) C_ ( A X. B ) ) $= ? $.
  $)

$( Lines 975323-975329. $)
  $(
    %( An upper bound on the image of a transitive relation. %)
    trclimaub $p |- ( ( ( R e. U /\ A e. V /\ B e. W )
                      /\ ( R " ( A u. B ) ) C_ B )
                    -> ( ( t+ ` R ) " A ) C_ B ) $=
      (  ) ? $.
  $)

$( Lines 975331-975339. $)
  $(
    %( A special case where union with a Cartesian product may be moved out of
       the transitive closure of a relation. %)
    trclunxp $p |- ( ( ( R e. U /\ A e. V /\ B e. W )
                     /\ ( R " ( A u. B ) ) C_ B )
                   -> ( t+ ` ( R u. ( A X. B ) ) )
                      = ( ( t+ ` R ) u. ( A X. B ) ) ) $=
      (  ) ? $.
  $)

$( Lines 983026-983054. $)
  $( Violates a DV condition on ~ cpcolld.
  @{
    @d ph a @.  @d x y z a @.
    @( ~ cp with an explicit witness, constructed using ` Coll ` .
       (Contributed by Rohan Ridenour, 11-Aug-2023.) @)
    cpcoll @p
      |- A. x e. z ( E. y ph -> E. y e. ( { <. x , y >. | ph } Coll z ) ph ) @=
  ( va wex cv copab ccoll wrex wsb wel nfs1v nfex wceq ax6e sbequ12r wbr nfcv
  wi biimprcd eximdv mpi exlimi wa simpl nfopab2 nfbr weq cop wcel df-br opabid
  bitri breq2 bitr3id biimpi adantl cpcolld nfcoll nfv cbvrexf sylibr rexbii ex
  sbiev sylib exlimdv syl5 rgen ) ACFZACDGZABCHZIZJZTBVLVKACEKZEFZBDLZVOAVQCVPC
  EACEMNAEGZCGZOZEFVQECPAWAVPEWAVPAAECQUAUBUCUDVRVPVOEVRVPVOVRVPUEZBGZVTVMRZCVN
  JZVOWBWCVSVMRZEVNJWEWBBEVLVMVRVPUFVPWFVRVPWFAWFCECWCVSVMCWCSABCUGZCVSSUHZAWDC
  EUIWFWDWCVTUJVMUKAWCVTVMULABCUMUNZVTVSWCVMUOZUPVFUQURUSWDWFCEVNCVLVMWGCVLSUTE
  VNSWDEVAWHWJVBVCWDACVNWIVDVGVEVHVIVJ @.
  @}

  @{
    @d ph w @.  @d x y z w @.
    @( Alternate proof of ~ cp using ~ cpcoll .  (Contributed by Rohan
       Ridenour, 11-Aug-2023.)  (Proof modification is discouraged.)  Use ~ cp
       instead.  (New usage is discouraged.) @)
    rr-cp @p |- E. w A. x e. z ( E. y ph -> E. y e. w ph ) @=
      ( wex cv wrex wral copab ccoll cvv wcel elex collexd elv wceq nfcv nfcoll
      wi nfopab1 nfeq2 nfopab2 rexeqf imbi2d ralbid cpcoll ceqsexv2d ) ACFZACEG
      ZHZTZBDGZIUIACUMABCJZKZHZTZBUMIEUOUOLMDUMLMUMUNLUMLNOPUJUOQZULUQBUMBUJUOB
      UMUNABCUABUMRSUBURUKUPUIACUJUOCUJRCUMUNABCUCCUMRSUDUEUFABCDUGUH @.
  @}
  $)

$( Lines 1057521-1057529. $)
  $(
  @( Four-times-angle formula for sine.  (Contributed by Ender Ting,
     ?date?.) @)
  sin4t @p |- ( A e. CC -> ( sin ` ( 4 x. A ) ) = ? ) @= ? @.

  @( Four-times-angle formula for cosine.  (Contributed by Ender Ting,
     ?date?.) @)
  cos4t @p |- ( A e. CC -> ( cos ` ( 4 x. A ) ) = ? ) @= ? @.
  $)

$( Lines 1074397-1074401. $)
  $(
    @( The binary Goldbach conjecture is valid. @)
    goldbach @p |- A. n e. Even ( 4 < n -> n e. GoldbachEven ) @=
      ? @.
  $)

$( Lines 1081484-1081495. $)
$(
  @{
    gpg31grim3prism.v @e |- V = ( { 0 , 1 , 2 } u. { 3 , 4 , 5 } ) @.
    gpg31grim3prism.e @e |- E = ( { { 0 , 1 } , { 1 , 2 } , { 2 , 0 } }
                             u. ( { { 3 , 4 } , { 4 , 5 } , { 5 , 3 } }
                               u. { { 0 , 3 } , { 1 , 4 } , { 2 , 5 } } ) ) @.
    @( The smallest generalized Petersen graph G(3,1) is (isomorphic to) the
       3-prism. (Contributed  by AV, 26-Aug-2025.) @)
    gpg31grim3prism  @p |- ( 3 gPetersenGr 1 ) ~=gr <. V , ( _I |` E ) >. @=
      ? @.
  @}
$)

$( Lines 1084985-1084992. $)
    $( The extended integers form a subring of the complex numbers.
       Generalization of ~ ezsubrgOLD .  TODO: Would be provable if a variant
       of ~ cnsubrglem is available in deduction form.  (Proposed by SN,
       28-Oct-2026.)  (Contributed by AV, 30-Oct-2026.) $)
    $( lazsubrg $p |- ( ( S e. CC /\ ( S ^ 2 ) e. R )
                    -> ( Z[]l ` S ) e. ( SubRing ` CCfld ) ) $=
      ? $.
    $)

$( Lines 1100207-1100220. $)
$(
  @{
    iscnrm3lem99.1 @e |- ( x = A -> ( ps <-> et ) ) @.
    iscnrm3lem99.2 @e |- ( y = B -> ( et <-> ze ) ) @.
    iscnrm3lem99.3 @e |- ( z = C -> ( ze <-> si ) ) @.
    iscnrm3lem99.4 @e |- ( ( ph /\ ch /\ th ) ->
                        ( A e. R /\ B e. S /\ C e. T ) ) @.
    iscnrm3lem99.5 @e |- ( ( ph /\ ch /\ th ) -> ( si -> ta ) ) @.
    @( Lemma for ~ iscnrm3 .  (Contributed by Zhi Wang, XX-Sep-2024.) @)
    iscnrm3lem99 @p |- ( ph -> ( A. x e. R A. y e. S A. z e. T ps
            -> ( ch -> ( th -> ta ) ) ) ) @=
       ? @.
  @}
$)

$( Lines 1100245-1100256. $)
$(
  @( All subspaces are normal iff in the original topology two separated sets
     can be separated by open neighborhoods.  (Contributed by Zhi Wang,
     XX-Sep-2024.) @)
    restnrmsep @p |- ( J e. Top -> ( ( ( Y e. ~P U. J /\ C e. ( Clsd ` ( J |`t
    Y ) ) /\ D e. ( Clsd ` ( J |`t Y ) ) ) -> ( ( C i^i D ) = (/) -> E. n e. (
    J |`t Y ) E. m e. ( J |`t Y ) ( C C_ n /\ D C_ m /\ ( n i^i m ) = (/) ) ) )
    <-> ( ( S e. ~P U. J /\ T e. ~P U. J ) -> ( ( ( S i^i ( ( cls ` J ) ` T ) )
    = (/) /\ ( ( ( cls ` J ) ` S ) i^i T ) = (/) ) -> E. n e. J E. m e. J ( S
    C_ n /\ T C_ m /\ ( n i^i m ) = (/) ) ) ) ) ) @=
    ? @.
$)

$( Lines 1101488-1101494. $)
$(
      catprs3.k @e |- ( ph -> K = ( C sSet <. ( le ` ndx ) , .<_ >. ) ) @.
      @( A category equipped with the induced preorder is a preordered set, or
         a proset.  (Contributed by Zhi Wang, XX-Sep-2024.) @)
      catprs3 @p |- ( ph -> K e. Proset ) @=
        (  ) ? @.
$)

$( Lines 1101497-1101503. $)
$(
    catprs4.f @e |- ( ph -> F = ( c e. Cat |-> .<_ ) ) @.
    @( There is a function from ` Cat ` to the class of preorders.
       (Contributed by Zhi Wang, XX-Sep-2024.) @)
    catprs4 @p |- ( ph -> F : Cat --> ( le " Proset ) ) @=
      (  ) ? @.
$)

$( Lines 1111874-1111883. $)
$(
    The following cannot be proved without using discouraged theorems such as
    ~ prstchomval .
    @( The dual of a preordered set and the opposite category have the same set
       of objects, morphisms, and compositions.  Example 3.6(1) of [Adamek]
       p. 25.  (Contributed by Zhi Wang, XX-Sep-2025.) @)
    oduoppc @p |- ( ph -> ( ( Homf ` D ) = ( Homf ` O )
                         /\ ( comf ` D ) = ( comf ` O ) ) ) @=
      (  ) ? @.
$)

$( Lines 1111886-1111894. $)
$(
    The following cannot be proved without using discouraged theorems such as
    ~ prstchomval .
  @( The correspondence between order dual and opposite category.  Example
     3.6(1) of [Adamek] p. 25.  (Contributed by Zhi Wang, XX-Sep-2025.) @)
  oduoppccom @p |- ( ProsetToCat o. ( ODual |` Proset ) )
                   = ( ODual o. ( oppCat o. ProsetToCat ) ) @=
    (  ) ? @.
$)

$( Lines 1112211-1112222. $)
$(
    The following is not true yet because base set of converted category
    depends on the original monoid in the current definition.
    @{
      oppgtoppc.o @e |- O = ( oppG ` M ) @.
      oppgtoppc.d @e |- ( ph -> D = ( MndToCat ` O ) ) @.
      @( An opposite monoid is converted to an opposite category.  Example
         3.6(2) of [Adamek] p. 25.  (Contributed by Zhi Wang, XX-Sep-2025.) @)
      oppgtoppc @p |- ( ph -> D = ( oppCat ` C ) ) @=
        (  ) ? @.
    @}
$)

$( Lines 1304128-1304132. $)
  $( Define the value of the ` log_ ` function, the logarithm generalized to an
     arbitrary base.  (Contributed by David A. Wheeler, 14-Jul-2017.)
  log_val $p |- ( ( B e. ( CC \ { 0 , 1 } ) /\ X e. ( CC \ { 0 } ) ) ->
                 ( ( log_ ` B ) ` X ) = ( ( log ` X ) / ( log ` B ) ) ) $= ? $.
  $)
