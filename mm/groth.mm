$( Optional Tarski-Grothendieck extension.  Append to mm/set.mm.
   This adds ax-groth and all 22 proofs that require it, including the
   results from Rohan Ridenour's mathbox.

   From the Metamath contributors, CC0 1.0.  See mm/SOURCES.md and the
   original credits below. $)

$( Section set-tg.mm $)

$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  ZFC Set Theory plus the Tarski-Grothendieck Axiom
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Introduce the Tarski-Grothendieck Axiom
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $d x y z w v u $.
    $( The Tarski-Grothendieck Axiom.  For every set ` x ` there is an
       inaccessible cardinal ` y ` such that ` y ` is not in ` x ` .  The
       addition of this axiom to ZFC set theory provides a framework for
       category theory, thus for all practical purposes giving us a complete
       foundation for "all of mathematics".  This version of the axiom is used
       by the Mizar project
       ( ~ http://www.mizar.org/JFM/Axiomatics/tarski.html ).  Unlike the ZFC
       axioms, this axiom is very long when expressed in terms of primitive
       symbols (see ~ grothprim ).  An open problem is finding a shorter
       equivalent.  (Contributed by NM, 18-Mar-2007.) $)
    ax-groth $a |- E. y ( x e. y /\ A. z e. y ( A. w ( w C_ z -> w e. y ) /\
                       E. w e. y A. v ( v C_ z -> v e. w ) ) /\
                     A. z ( z C_ y -> ( z ~~ y \/ z e. y ) ) ) $.

    $( The Tarski-Grothendieck axiom using abbreviations.  (Contributed by NM,
       22-Jun-2009.) $)
    axgroth5 $p |- E. y ( x e. y /\ A. z e. y ( ~P z C_ y
             /\ E. w e. y ~P z C_ w ) /\ A. z e. ~P y ( z ~~ y \/ z e. y ) ) $=
      ( vv wel cv cpw wss wrex wa wral cen wbr wo w3a wex wi wal pwss biid wcel
      ax-groth rexbii anbi12i ralbii df-ral velpw imbi1i albii bitri 3anbi123i
      exbii mpbir ) ABFZCGZHZBGZIZUQDGZIZDURJZKZCURLZUPURMNCBFOZCURHZLZPZBQUOUT
      UPIDBFRDSZEGUPIEDFRESZDURJZKZCURLZUPURIZVERZCSZPZBQABCDEUCVHVQBUOUOVDVMVG
      VPUOUAVCVLCURUSVIVBVKDUPURTVAVJDUREUPUTTUDUEUFVGUPVFUBZVERZCSVPVECVFUGVSV
      OCVRVNVECURUHUIUJUKULUMUN $.

    $( Alternate version of the Tarski-Grothendieck Axiom.  (Contributed by NM,
       18-Mar-2007.) $)
    axgroth2 $p |- E. y ( x e. y /\ A. z e. y ( A. w ( w C_ z -> w e. y ) /\
                       E. w e. y A. v ( v C_ z -> v e. w ) ) /\
                     A. z ( z C_ y -> ( y ~<_ z \/ z e. y ) ) ) $=
      ( wel cv wss wi wal wrex wa wral cdom wbr wo w3a wex cen ax-groth cvv elv
      ssdomg biantrurd sbthb bitrdi orbi1d pm5.74i albii 3anbi3i exbii mpbir )
      ABFZDGCGZHDBFIDJEGUNHEDFIEJDBGZKLCUOMZUNUOHZUOUNNOZCBFZPZIZCJZQZBRUMUPUQU
      NUOSOZUSPZIZCJZQZBRABCDETVCVHBVBVGUMUPVAVFCUQUTVEUQURVDUSUQURUNUONOZURLVD
      UQVIURUQVIIBUNUOUAUCUBUDUNUOUEUFUGUHUIUJUKUL $.

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Derive the Power Set, Infinity and Choice Axioms
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

    $( Derive the Axiom of Power Sets ~ ax-pow from the Tarski-Grothendieck
       axiom ~ ax-groth .  That it follows is mentioned by Bob Solovay at
       ~ https://fomarchive.ugent.be/2008-March/012783.html .  Note that
       ~ ax-pow is not used by the proof.  (Contributed by G&eacute;rard Lang,
       22-Jun-2009.)  (New usage is discouraged.) $)
    grothpw $p |- E. y A. z ( A. w ( w e. z -> w e. x ) -> z e. y ) $=
      ( cv cpw cvv wcel wel wi wal wex wss wrex wa wral cen wbr wo w3a weq pweq
      ralimi sseq1d rspccv syl anim2i 3adant3 pm3.35 vex ssex axgroth5 exlimiiv
      simpl 3syl axpweq mpbi ) AEZFZGHZDCIDAIJDKCBIZJCKBLABIZCEZFZBEZMZVDDEMDVE
      NZOZCVEPZVCVEQRVASCVEFPZTZUTBVKVBVBUSVEMZJZOZVLUTVBVIVNVJVIVMVBVIVFCVEPVM
      VHVFCVEVFVGUNUCVFVLCURVECAUAVDUSVEVCURUBUDUEUFUGUHVBVLUIUSVEBUJUKUOABCDUL
      UMBCDURUPUQ $.

    $( Derive the Axiom of Power Sets from the Tarski-Grothendieck axiom
       ~ ax-groth .  Note that ~ ax-pow is not used by the proof.  Use ~ axpweq
       to obtain ~ ax-pow .  Use ~ pwex or ~ pwexg instead.  (Contributed by
       G&eacute;rard Lang, 22-Jun-2009.)  (New usage is discouraged.) $)
    grothpwex $p |- ~P x e. _V $=
      ( vy vz vw cv wcel cpw wss wrex wa cen wbr wo w3a cvv wi simpl ralimi weq
      wral pweq sseq1d rspccv anim2i 3adant3 pm3.35 ssex 3syl axgroth5 exlimiiv
      syl vex ) AEZBEZFZCEZGZUNHZUQDEHDUNIZJZCUNTZUPUNKLUPUNFMCUNGTZNZUMGZOFZBV
      CUOUOVDUNHZPZJZVFVEUOVAVHVBVAVGUOVAURCUNTVGUTURCUNURUSQRURVFCUMUNCASUQVDU
      NUPUMUAUBUCUKUDUEUOVFUFVDUNBULUGUHABCDUIUJ $.

    $( The Tarski-Grothendieck axiom using abbreviations.  This version is
       called Tarski's axiom: given a set ` x ` , there exists a set ` y `
       containing ` x ` , the subsets of the members of ` y ` , the power sets
       of the members of ` y ` , and the subsets of ` y ` of cardinality less
       than that of ` y ` .  (Contributed by NM, 21-Jun-2009.) $)
    axgroth6 $p |- E. y ( x e. y /\ A. z e. y ( ~P z C_ y /\ ~P z e. y )
                   /\ A. z e. ~P y ( z ~< y -> z e. y ) ) $=
      ( vw vv wel cv cpw wss wcel wa wral wbr wi w3a wex wb wceq pweq sylbi cen
      csdm wrex wo axgroth5 biid sseq1d cbvralvw ssid sseq2 rspcev mpan2 rspccv
      pwss vpwex sseq1 eleq1 imbi12d spcv syl6 rexlimdv impbid2 ralbidv pm5.32i
      wal r19.26 3bitr4i velpw cdom impexp cvv ssdomg elv pm4.71i imbi1i brsdom
      wn bitri imbi2i 3bitr4ri pm5.74ri pm4.64 bitrdi ralbiia 3anbi123i exbii
      mpbir ) ABFZCGZHZBGZIZWJWKJZKCWKLZWIWKUBMZCBFZNZCWKHZLZOZBPWHWLWJDGZIZDWK
      UCZKCWKLZWIWKUAMZWPUDZCWRLZOZBPABCDUEWTXHBWHWHWNXDWSXGWHUFWLCWKLZWMCWKLZK
      XIXCCWKLZKWNXDXIXJXKXIEGZHZWKIZEWKLZXJXKQWLXNCEWKWIXLRWJXMWKWIXLSUGUHXOWM
      XCCWKXOWMXCWMWJWJIZXCWJUIXBXPDWJWKXAWJWJUJUKULXOXBWMDWKXODBFXAHZWKIZXBWMN
      ZXNXREXAWKXLXARXMXQWKXLXASUGUMXRXLXAIZEBFZNZEVEXSEXAWKUNYBXSEWJCUOXLWJRXT
      XBYAWMXLWJXAUPXLWJWKUQURUSTUTVAVBVCTVDWLWMCWKVFWLXCCWKVFVGWQXFCWRWIWRJWIW
      KIZWQXFQCWKVHYCWQXEVQZWPNZXFYCWQYEYCWIWKVIMZKZYENYCYFYENZNYCYENYCWQNYCYFY
      EVJYCYGYEYCYFYCYFNBWIWKVKVLVMVNVOWQYHYCWQYFYDKZWPNYHWOYIWPWIWKVPVOYFYDWPV
      JVRVSVTWAXEWPWBWCTWDWEWFWG $.

    $( The Tarski-Grothendieck Axiom implies the Axiom of Infinity (in the form
       of ~ omex ).  Note that our proof depends on neither the Axiom of
       Infinity nor Regularity.  (Contributed by Mario Carneiro, 19-Apr-2013.)
       Use ~ omex instead.  (New usage is discouraged.) $)
    grothomex $p |- _om e. _V $=
      ( vy vz vw vx com cr1 cvv wcel con0 wss mp2an c0 cpw wral cfv wceq eleq1d
      cv wa wi cima cres wf1 wf1o r111 omsson f1ores f1of1 ax-mp wel wfn r1fnon
      wrex wb fvelimab csuc fveq2 weq r10 eleq1i biranri pweq rspccv nnon r1suc
      biimprcd syl6 com3r adantld finds2 eleq1 biimpd syl9 rexlimiv sylbi com12
      syl ssrdv vex ssex wex 0ex anbi1d exbidv csdm wbr w3a simpr ralimi anim2i
      axgroth6 3adant3 eximii vtocl exlimiiv f1dmex ) EFEUAZFEUBZUCZWQGHZEGHEWQ
      WRUDZWSIGFUCEIJZXAUEUFIGEFUGKEWQWRUHUILARZHZBRZMZXCHZBXCNZSZWTAXIWQXCJWTX
      ICWQXCCRZWQHZXICAUJZXKDRZFOZXJPZDEUMZXIXLTZFIUKXBXKXPUNULUFDIEXJFUOKXOXQD
      EXMEHXIXNXCHZXOXLXRLFOZXCHZXJFOZXCHZXJUPZFOZXCHZXIDCXMLPZXNXSXCXMLFUQQDCU
      RXNYAXCXMXJFUQQXMYCPXNYDXCXMYCFUQQXTXDXHXSLXCUSUTVAXJEHZXHYBYETXDXHYBYGYE
      XHYBYAMZXCHZYGYETXGYIBYAXCXEYAPXFYHXCXEYAVBQVCYGYEYIYGYDYHXCYGXJIHYDYHPXJ
      VDXJVEVQQVFVGVHVIVJXOXRXLXNXJXCVKVLVMVNVOVPVRWQXCAVSVTVQDAUJZXHSZAWAXIAWA
      DLWBYFYKXIAYFYJXDXHXMLXCVKWCWDYJXFXCJZXGSZBXCNZXEXCWEWFBAUJTBXCMNZWGYKADA
      BWKYJYNYKYOYNXHYJYMXGBXCYLXGWHWIWJWLWMWNWOEWQGWRWPK $.

    $( The Tarski-Grothendieck Axiom implies the Axiom of Choice (in the form
       of ~ cardeqv ).  This can be put in a more conventional form via ~ ween
       and ~ dfac8 .  Note that the mere existence of strongly inaccessible
       cardinals doesn't imply AC, but rather the particular form of the
       Tarski-Grothendieck axiom (see
       ~ https://fomarchive.ugent.be/2008-March/012783.html ).  (Contributed by
       Mario Carneiro, 19-Apr-2013.)  (New usage is discouraged.) $)
    grothac $p |- dom card = _V $=
      ( vy vu vx ccrd cdm cvv cv wcel cpw wss wa wral csdm wbr wi w3a crab cdom
      vex syl2im pweq sseq1d eleq1d anbi12d rspcva simpld rabss biimpri sdomdom
      weq canth2 ax-mp ssdomg elv domtr sylancr tskwe mpan numdom expcom 3impia
      axgroth6 exlimiiv 2th eqriv ) ADEZFAGZVFHZVGFHVGBGZHZCGZIZVIJZVLVIHZKZCVI
      LZVKVIMNZVKVIHOCVIIZLZPVHBVJVPVSVHVJVPKZVGIZVIJZVSVQCVRQVIJZVHVTWBWAVIHZV
      OWBWDKCVGVICAUJZVMWBVNWDWEVLWAVIVKVGUAZUBWEVLWAVIWFUCUDUEUFWCVSVQCVRVIUGU
      HWBVGVIRNZWCVIVFHZVHWBVGWARNZWAVIRNZWGVGWAMNWIVGASZUKVGWAUIULWBWJOBWAVIFU
      MUNVGWAVIUOUPVIFHWCWHBSCVIFUQURWHWGVHVIVGUSUTTTVAABCVBVCWKVDVE $.

    $( Alternate version of the Tarski-Grothendieck Axiom. ~ ax-cc is used to
       derive this version.  (Contributed by NM, 26-Mar-2007.) $)
    axgroth3 $p |- E. y ( x e. y /\ A. z e. y ( A. w ( w C_ z -> w e. y ) /\
                       E. w e. y A. v ( v C_ z -> v e. w ) ) /\
                     A. z ( z C_ y -> ( ( y \ z ) ~<_ z \/ z e. y ) ) ) $=
      ( wel cv wss wi wal wrex wa wral cdom wbr wo w3a wex wb wcel axgroth2 weq
      cdif cuni ssid elequ1 imbi12d spvv mpi reximi eluni2 sylibr adantl ralimi
      sseq1 dfss3 ccrd cdm com cvv vex grothac eleqtrri wne ne0i dominf infdif2
      c0 sylan mp3an12i orbi1d imbi2d albidv sylan2 pm5.32i 3bitr4i exbii mpbir
      df-3an ) ABFZDGCGZHDBFIDJZEGZWAHZEDFZIZEJZDBGZKZLZCWHMZWAWHHZWHWAUCWANOZC
      BFZPZIZCJZQZBRVTWKWLWHWANOZWNPZIZCJZQZBRABCDEUAWRXCBVTWKLZWQLXDXBLWRXCXDW
      QXBWKVTWHWHUDZHZWQXBSWKWAXETZCWHMXFWJXGCWHWIXGWBWICDFZDWHKXGWGXHDWHWGWAWA
      HZXHWAUEWFXIXHIECECUBWDXIWEXHWCWAWAUOECDUFUGUHUIUJDWAWHUKULUMUNCWHXEUPULV
      TXFLZWPXACXJWOWTWLXJWMWSWNWHUQURZTWAXKTXJUSWHNOZWMWSSWHUTXKBVAZVBVCWAUTXK
      CVAVBVCVTWHVHVDXFXLWHAGVEWHXMVFVIWHWAVGVJVKVLVMVNVOVTWKWQVSVTWKXBVSVPVQVR
      $.

    $( Alternate version of the Tarski-Grothendieck Axiom. ~ ax-ac is used to
       derive this version.  (Contributed by NM, 16-Apr-2007.) $)
    axgroth4 $p |- E. y ( x e. y /\ A. z e. y E. v e. y A. w ( w C_ z ->
    w e. ( y i^i v ) ) /\ A. z ( z C_ y -> ( ( y \ z ) ~<_ z \/ z e. y ) ) ) $=
      ( vu wel cv wss wi wal wrex wa wral cdif w3a wex weq anbi2i 3bitr2i sseq1
      cdom wbr wo cin wcel axgroth3 elequ2 imbi2d albidv r19.42v elequ1 imbi12d
      cbvalvw 19.26 pm4.76 elin imbi2i bitr4i albii rexbii ralbii 3anbi2i exbii
      cbvrexvw mpbi ) ABGZDHZCHZIZDBGZJZDKZFHZVIIZFDGZJZFKZDBHZLZMZCVSNZVIVSIVS
      VIOVIUBUCCBGUDJCKZPZBQVGVJVHVSEHZUEUFZJZDKZEVSLZCVSNZWCPZBQABCDFUGWDWKBWB
      WJVGWCWAWICVSWAVMVOFEGZJZFKZEVSLZMVMWNMZEVSLWIVTWOVMVRWNDEVSDERZVQWMFWQVP
      WLVODEFUHUIUJVESVMWNEVSUKWPWHEVSWPVMVJDEGZJZDKZMVLWSMZDKWHWNWTVMWMWSFDFDR
      VOVJWLWRVNVHVIUAFDEULUMUNSVLWSDUOXAWGDXAVJVKWRMZJWGVJVKWRUPWFXBVJVHVSWEUQ
      URUSUTTVATVBVCVDVF $.
  $}

  ${
    $d x y z w v u t h g $.

    $( The Tarski-Grothendieck Axiom ~ ax-groth expanded into set theory
       primitives using 163 symbols (allowing the defined symbols ` /\ ` ,
       ` \/ ` , ` <-> ` , and ` E. ` ).  An open problem is whether a shorter
       equivalent exists (when expanded to primitives).  (Contributed by NM,
       16-Apr-2007.) $)
    grothprim $p |- E. y ( x e. y /\ A. z ( ( z e. y -> E. v ( v e. y /\
       A. w ( A. u ( u e. w -> u e. z ) -> ( w e. y /\ w e. v ) ) ) ) /\ E. w
      ( ( w e. z -> w e. y ) -> ( A. v ( ( v e. z -> E. t A. u ( E. g ( g e. w
      /\ A. h ( h e. g <-> ( h = v \/ h = u ) ) ) -> u = t ) ) /\ ( v e. y ->
      ( v e. z \/ E. u ( u e. z /\ E. g ( g e. w /\ A. h ( h e. g <-> ( h = u
      \/ h = v ) ) ) ) ) ) ) \/ z e. y ) ) ) ) $=
      ( wel cv wcel wi wal wrex wral wo wex wa bitri wss cin cdif cdom axgroth4
      wbr w3a weq wb 3anass df-ss imbi12i albii rexbii df-rex ralbii df-ral cpr
      elin wmo vex difexi disjdifr brdom6disj orbi1i 19.44v bitr4i grothprimlem
      19.35 mobii dfmo wn eldif pm5.6 anbi12i 19.26 imbi2i exbii anbi2i mpbi )
      ABJZDKZCKZUAZWBBKZEKZUBLZMZDNZEWEOZCWEPZWCWEUAZWEWCUCZWCUDUFZCBJZQZMZCNZU
      GZBRWAWOEBJZFDJFCJZMFNZDBJZDEJSZMZDNZSERZMZDCJXCMZECJZHDJZIHJZIEUHZIFUHZQ
      UIINSHRZFGUHMFNGRZMZWTXJXAXKXLXNXMQUIINSHRZSFRZQMZSENZWOQZMZDRZSCNZSZBRAB
      CDEUEWSYFBWSWAWKWRSZSYFWAWKWRUJYGYEWAYGXHCNZYDCNZSYEWKYHWRYIWKXGCWEPYHWJX
      GCWEWJXFEWEOXGWIXFEWEWHXEDWDXBWGXDFWBWCUKWBWEWFUSULUMUNXFEWEUOTUPXGCWEUQT
      WQYDCWQXIWFFKZURWBLZFUTZEWCPZYJWFURWBLZFWCOZEWMPZSZWOQZMZDRZYDWQXIDNZYRDR
      ZMYTWLUUAWPUUBDWCWEUKWPYQDRZWOQUUBWNUUCWOEFWMWCDWEWCBVAVBCVAWCWEVCVDVEYQW
      ODVFVGULXIYRDVIVGYSYCDYRYBXIYQYAWOYQXQENZXTENZSYAYMUUDYPUUEYMXPEWCPUUDYLX
      PEWCYLXOFUTXPYKXOFDFEHIVHVJXOFGVKTUPXPEWCUQTYPWFWMLZYOMZENUUEYOEWMUQUUGXT
      EUUGWTXJVLSZXSMXTUUFUUHYOXSWFWEWCVMYOXRFWCOXSYNXRFWCDEFHIVHUNXRFWCUOTULWT
      XJXSVNTUMTVOXQXTEVPVGVEVQVRTUMVOXHYDCVPVGVSTVRVT $.
  $}

  ${
    $d w x y z $.
    $( The Tarski-Grothendieck Axiom, using abbreviations.  (Contributed by
       Mario Carneiro, 28-May-2013.) $)
    grothtsk $p |- U. Tarski = _V $=
      ( vw vx vy vz ctsk cuni cvv cv wcel wa wex cpw wss wrex wral cen wo mpbir
      wbr w3a axgroth5 wb eltskg elv anbi2i 3anass bitr4i exbii eluni vex eqriv
      2th ) AEFZGAHZUMIZUNGIUOUNBHZIZUPEIZJZBKZUTUQCHZLZUPMVBDHMDUPNJCUPOZVAUPP
      SVAUPIQCUPLOZTZBKABCDUAUSVEBUSUQVCVDJZJVEURVFUQURVFUBBCDUPGUCUDUEUQVCVDUF
      UGUHRBUNEUIRAUJULUK $.
  $}

  ${
    $d w x y z $.
    $( An equivalent to the Tarski-Grothendieck Axiom: there is a proper class
       of inaccessible cardinals.  (Contributed by Mario Carneiro,
       9-Jun-2013.) $)
    inaprc $p |- Inacc e/ _V $=
      ( vx vy vz vw cina cvv cuni con0 wss wcel ssriv wel wrex ctsk eluni2 ccrd
      cv wa sylan2 wb wnel wceq word cwina inawina winaon ssorduni ordsson mp2b
      syl vex grothtsk eleqtrri mpbi cfv c0 wne ne0i tskcard wbr tsksdom adantl
      cdm tskwe2 adantr cardsdomel mpbid eleq2 rspcev syl2an2 rexlimdvaa sylibr
      csdm mpi eqssi ssonprc ax-mp mpbir ) EFUAZEGZHUBZVTHEHIZVTUCVTHIAEHAQZEJW
      CUDJWCHJWCUEWCUFUJKZEUGVTUHUIBHVTBQZHJZBCLZCEMZWEVTJWFBDLZDNMZWHWENGZJWJW
      EFWKBUKULUMDWENOUNWFWIWHDNDQZNJZWIRZWLPUOZEJZWFWEWOJZWHWIWMWLUPUQWPWLWEUR
      WLUSSWFWNRWEWLVMUTZWQWNWRWFWEWLVAVBWNWFWLPVCJZWRWQTWMWSWIWLVDVEWEWLVFSVGW
      GWQCWOECQWOWEVHVIVJVKVNCWEEOVLKVOWBVSWATWDEVPVQVR $.
  $}

  ${
    $d A x y $.
    $( Value of our tarski map.  (Contributed by FL, 30-Dec-2010.)  (Revised by
       Mario Carneiro, 20-Sep-2014.) $)
    tskmval $p |- ( A e. V ->
      ( tarskiMap ` A ) = |^| { x e. Tarski | A e. x } ) $=
      ( vy wcel cvv ctsk crab cint ctskm wceq elex wrex cuni grothtsk eleqtrrdi
      cv cfv eluni2 sylib intexrab eleq1 rabbidv inteqd df-tskm fvmptg syl2anc
      ) BCEZBFEBAQZEZAGHZIZFEZBJRULKBCLZUHUJAGMZUMUHBGNZEUOUHBFUPUNOPABGSTUJAGU
      ATDBDQZUIEZAGHZIULFFJUQBKZUSUKUTURUJAGUQBUIUBUCUDDAUEUFUG $.

    $( The set ` A ` is an element of the smallest Tarski class that contains
       ` A ` .  CLASSES1 th. 5.  (Contributed by FL, 30-Dec-2010.)  (Proof
       shortened by Mario Carneiro, 21-Sep-2014.) $)
    tskmid $p |- ( A e. V -> A e. ( tarskiMap ` A ) ) $=
      ( vx wcel cv ctsk crab cint ctskm cfv wi wral id elintrabg mpbiri tskmval
      rgenw eleqtrrd ) ABDZAACEDZCFGHZAIJSAUADTTKZCFLUBCFTMQTCAFBNOCABPR $.

    $( A Tarski class that contains ` A ` is a Tarski class.  (Contributed by
       FL, 17-Apr-2011.)  (Proof shortened by Mario Carneiro, 21-Sep-2014.) $)
    tskmcl $p |- ( tarskiMap ` A ) e. Tarski $=
      ( vx cvv wcel ctskm cfv ctsk cv crab cint tskmval wss c0 ssrab2 wrex cuni
      wne id grothtsk eleqtrrdi eluni2 sylib rabn0 sylibr sylancr eqeltrd fvprc
      inttsk wn 0tsk eqeltrdi pm2.61i ) ACDZAEFZGDUMUNABHDZBGIZJZGBACKUMUPGLUPM
      QZUQGDUOBGNUMUOBGOZURUMAGPZDUSUMACUTUMRSTBAGUAUBUOBGUCUDUPUHUEUFUMUIUNMGA
      EUGUJUKUL $.
  $}

  ${
    $d A x $.  $d B x $.
    $( Being a part of ` ( tarskiMap `` A ) ` .  (Contributed by FL,
       17-Apr-2011.)  (Proof shortened by Mario Carneiro, 20-Sep-2014.) $)
    sstskm $p |- ( A e. V -> ( B C_ ( tarskiMap ` A ) <->
      A. x e. Tarski ( A e. x -> B C_ x ) ) ) $=
      ( wcel ctskm cfv wss cv ctsk cab cint wral crab tskmval df-rab inteqi wal
      wa wi eqtrdi sseq2d impexp albii ssintab df-ral 3bitr4i bitrdi ) BDEZCBFG
      ZHCAIZJEZBUKEZSZAKZLZHZUMCUKHZTZAJMZUIUJUPCUIUJUMAJNZLUPABDOVAUOUMAJPQUAU
      BUNURTZARULUSTZARUQUTVBVCAULUMURUCUDUNACUEUSAJUFUGUH $.
  $}

  ${
    $d A x $.  $d B x $.
    $( Belonging to ` ( tarskiMap `` A ) ` .  (Contributed by FL, 17-Apr-2011.)
       (Proof shortened by Mario Carneiro, 21-Sep-2014.) $)
    eltskm $p |- ( A e. V -> ( B e. ( tarskiMap ` A ) <->
      A. x e. Tarski ( A e. x -> B e. x ) ) ) $=
      ( wcel ctskm cfv cv ctsk crab cint wi wral tskmval eleq2d cvv elex tskmid
      a1i eleq2 tskmcl wceq imbi12d rspcv ax-mp syl5com syl6 wb elintrabg bitrd
      pm5.21ndd ) BDEZCBFGZEZCBAHZEZAIJKZEZUPCUOEZLZAIMZULUMUQCABDNOULCPEZURVAU
      RVBLULCUQQSULVAUNVBULBUMEZVAUNBDRUMIEVAVCUNLZLBUAUTVDAUMIUOUMUBUPVCUSUNUO
      UMBTUOUMCTUCUDUEUFCUMQUGVBURVAUHLULUPACIPUISUKUJ $.
  $}

$( Section set-mbox-rr.mm $)

  ${
    $d x A $.
    $( Assuming the Tarski-Grothendieck axiom, every ordinal is contained in an
       inaccessible ordinal.  (Contributed by Rohan Ridenour, 13-Aug-2023.) $)
    inaex $p |- ( A e. On -> E. x e. Inacc A e. x ) $=
      ( con0 wcel cv cina csuc cdif cint wceq wa wss cwina inawina winaon ssriv
      syl onmindif c0 cvv mpan adantr simpr eleqtrrd difss sstri inaprc neli wi
      ssdif0 sucexg ssexg expcom biimtrrid neqned onint sylancr eldifad rspcime
      wne mtoi ) BCDZBAEZDAFBGZHZIZFVBVCVFJZKBVFVCVBBVFDZVGFCLVBVHAFCVCFDVCMDVC
      CDVCNVCOQPZFBRUAUBVBVGUCUDVBVFFVDVBVECLVESUTVFVEDVEFCFVDUEVIUFVBVESVBVESJ
      ZFTDZFTUGUHVJFVDLZVBVKFVDUJVBVDTDZVLVKUIBCUKVLVMVKFVDTULUMQUNVAUOVEUPUQUR
      US $.
  $}

  ${
    $d x y z $.
    $( Assuming the Tarski-Grothendieck axiom, every set is contained in a
       Grothendieck universe.  (Contributed by Rohan Ridenour, 13-Aug-2023.) $)
    gruex $p |- E. y e. Univ x e. y $=
      ( vz crnk cfv wcel cina wrex cgru con0 rankon inaex ax-mp cr1 wceq simplr
      cv wa wb syl cwina inawina winaon ad2antrr vex rankr1a mpbird simpr simpl
      eleqtrrd inagrud rspcime rexlimiva ) AQZDEZCQZFZCGHZUNBQZFZBIHZUOJFURUNKC
      UOLMUQVACGUPGFZUQRZUTBUPNEZIVCUSVDOZRZUNVDUSVFUNVDFZUQVBUQVEPVFUPJFZVGUQS
      VBVHUQVEVBUPUAFVHUPUBUPUCTUDUNUPAUEUFTUGVCVEUHUJVCUPVBUQUIUKULUMM $.
  $}

  ${
    $d x y $.  $d y z w v f i k m n q p l $.  $d y z w u f i k m n r p l $.
    $( An equivalent of ~ ax-groth using only simple defined symbols.
       (Contributed by Rohan Ridenour, 13-Aug-2023.) $)
    rr-groth $p |- E. y ( x e. y /\ A. z e. y ( ~P z C_ y /\ A. f E. w e. y
      ( ~P z C_ w /\ A. i e. z ( E. v e. y ( i e. v /\ v e. f )
        -> E. u e. f ( i e. u /\ U. u C_ w ) ) ) ) ) $=
      ( vk vm vn vr vq cv wcel cgru wrex wss wa wex vp vl cpw cuni wi wal gruex
      wral df-rex exancom wb cvv grumnueq ismnu elv anbi2i exbii 3bitri mpbi )
      ANBNZOZBPQZVACNZUCZUTRVDDNZRHNZENZOVGGNZOSEUTQVFFNZOVIUDVERSFVHQUEHVCUHSD
      UTQGUFSCUTUHZSZBTZABUGVBUTPOZVASBTVAVMSZBTVLVABPUIVMVABUJVNVKBVMVJVAVMVJU
      KBCDEFUTGHIJKPULLMUAUBIJKLMUAUBUMUNUOUPUQURUS $.
  $}

  ${
    $d x y $.  $d u o $.  $d z v t $.  $d w o s $.  $d y z w v u f i $.
    $( An equivalent of ~ ax-groth using only primitives.  This uses only 123
       symbols, which is significantly less than the previous record of 163
       established by ~ grothprim (which uses some defined symbols, and
       requires 229 symbols if expanded to primitives).  (Contributed by Rohan
       Ridenour, 13-Aug-2023.) $)
    rr-grothprim $p |- -. A. y ( x e. y -> -. A. z ( z e. y
      -> A. f -. A. w ( w e. y -> -. A. v
        -. ( ( A. t ( t e. v -> t e. z ) -> -. ( v e. y -> -. v e. w ) )
          -> -. A. i ( i e. z -> ( v e. y -> ( i e. v -> ( v e. f
            -> -. A. u ( u e. f -> ( i e. u ->
              -. A. o ( o e. u -> A. s ( s e. o -> s e. w ) ) ) ) ) ) ) ) ) ) )
      ) $=
      ( wel cv wcel wi wal wn cgru wrex gruex ax-gen rr-grothprimbi mpbi spi )
      ABLZCMZBMZNDMZUGNGMZEMZNUIUFNOGPUJUGNZUJUHNQOQOIMZUFNUKULUJNUJHMZNFMZUMNU
      LUNNJMZUNNKMZUONUPUHNOKPOJPQOOFPQOOOOIPQOQEPQODPQHPOCPQOBPQZAUEBRSZAPUQAP
      URAABTUAABCDEFGHIJKUBUCUD $.
  $}

  ${
    $d x y $.  $d f w y z $.
    $( A shorter equivalent of ~ ax-groth than ~ rr-groth using a few more
       simple defined symbols.  (Contributed by Rohan Ridenour, 8-Oct-2024.) $)
    rr-grothshort $p |- E. y ( x e. y /\ A. z e. y A. f e. ~P y E. w e. y
      ( ~P z C_ ( y i^i w ) /\ ( z i^i U. f ) C_ U. ( f i^i ~P ~P w ) ) ) $=
      ( wel cv cpw cin wss cuni wa wrex wral wex cgru wal gruex rr-grothshortbi
      ax-gen mpbi spi ) ABFZCGZHBGZDGZIJUDEGZKIUGUFHHIKJLDUEMEUEHNCUENLBOZAUCBP
      MZAQUHAQUIAABRTABCDESUAUB $.
  $}
