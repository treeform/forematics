"""Goedel's first incompleteness theorem for decidable theories:
~ gincrfirstpr with the computable enumerability of the theorems replaced by
the hypotheses of ~ prvncece .  This module must be anchored after
~ gincrfirstpr and built on top of agent_gce.py."""

from agent_gce import P, T as _T, ALL as _ALL, imp, dvT, HYP, KS, TS, CE

AUTHOR = "opus"
ALL = []

W = "( CCfld |`s NN0 )"
SND = ("A. a ( ( ( 0 Sigma1n a /\\ ( FSh ` a ) = a ) /\\ T |-n a ) -> "
       f"{W} |=n a )")
HT = f"( R0n C_ T /\\ {TS} /\\ {SND} )"
H2 = ("E. h e. PrimRec A. n e. ( SForm ` 1 ) ( h ` n ) = ( FNeg ` ( 0 "
      "( FSubst ` n ) ( Numn ` n ) ) )")
H3 = ("E. c e. PrimRec A. n e. NN0 ( c ` n ) = if ( ( n e. ( SForm ` 1 ) "
      "/\\ ( FSh ` n ) = n ) , 1 , 0 )")
GOAL = "E. g e. Sentn ( -. T |-n g /\\ -. T |-n ( FNeg ` g ) )"


def thm_first():
    pf = P()
    c = f"( {HT} /\\ {KS} /\\ ( {H2} /\\ {H3} ) )"
    ht = pf.s("simp1", [], imp(c, HT))
    ks = pf.s("simp2", [], imp(c, KS))
    hh = pf.s("simp3", [], imp(c, f"( {H2} /\\ {H3} )"))
    ts = pf.s("simp2d", [ht], imp(c, TS))
    j = pf.s("jca", [ks, ts], imp(c, HYP))
    l = pf.s("prvncece", [], imp(HYP, CE))
    ce = pf.s("syl", [j, l], imp(c, CE))
    h2 = pf.s("simpld", [hh], imp(c, H2))
    h3 = pf.s("simprd", [hh], imp(c, H3))
    j = pf.s("3jca", [ce, h2, h3], imp(c, f"( {CE} /\\ {H2} /\\ {H3} )"))
    j = pf.s("jca", [ht, j], imp(c, f"( {HT} /\\ ( {CE} /\\ {H2} /\\ "
                                    f"{H3} ) )"))
    l = pf.s("gincrfirstpr", [], imp(f"( {HT} /\\ ( {CE} /\\ {H2} /\\ "
                                     f"{H3} ) )", GOAL))
    concl = imp(c, GOAL)
    pf.s("syl", [j, l], concl)
    _T("prvncefirst", "Goedel's first incompleteness theorem for decidable "
       "theories:  ~ gincrfirstpr with the computable enumerability of the "
       "theorems of ` T ` obtained from ~ prvncece , that is, from primitive "
       "recursive functions deciding the set ` Drvn ` of derivation codes "
       "and the theory ` T ` and computing the negation ` FNeg ` on "
       "formulas.", concl, pf,
       dv=dvT(["a", "c", "d", "f", "g", "h", "n", "p", "t"]))
    ALL.append(_ALL.pop())


thm_first()
