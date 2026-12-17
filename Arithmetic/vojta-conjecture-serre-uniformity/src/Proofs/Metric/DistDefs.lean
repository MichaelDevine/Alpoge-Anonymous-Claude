module
public import Proofs.Derivation.DerivationMatrixDet10
public import Proofs.Derivation.DerivationMatrixDetDefs
public import Proofs.Derivation.DerivationMvpolyPoly29

@[expose] public section

namespace aux_sym_5167.V.AuxNs1303
open aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.AuxNs1934.AuxNs47

structure AuxStruct341 : Prop where
  aux_sym_7738 : aux_sym_66.AuxNs1230
  short : matrixDetCardDef_4
  bracket : derivationDef_72
  aux_sym_2690 : derivationMatrixDetDef_6
  aux_sym_6266 : auxDef_12438
  ext : AuxNs5957.intermediateFieldDerivationDef_13
  closure : AuxNs289.derivationAlgHomDef_37
  lift : intermediateFieldMvpolyAlgHomDef
  cut : AuxNs5252
  aux_sym_6031 : AuxNs391.auxDef_8382
  parameters : ∀ a, AuxNs391.AuxNs5243 a (AuxNs391.aux_sym_6031 a)^[81]
  factor : ∀ a, AuxNs391.auxDef_13261 a (AuxNs391.aux_sym_6031 a)^[81]
  aux_sym_2624 : One.auxDef_12697

structure AuxStruct118 : Prop where
  aux_sym_10588 : AuxNs4600
  aux_sym_5780 : auxDef_5383
  aux_sym_9962 : AuxNs2165
  aux_sym_5363 : AuxNs1738
  aux_sym_9479 : AuxNs4524
  aux_sym_885 : AuxNs6576
  aux_sym_2507 : AuxNs2356
  aux_sym_7450 : logFinsetSumDef_13

structure AuxStruct103 : Prop where
  aux_sym_7201 : AuxNs5085
  aux_sym_5481 : AuxNs2816
  aux_sym_10742 : auxDef_12382
  aux_sym_10030 : auxDef_13148
  aux_sym_9198 : AuxNs2316
  aux_sym_6049 : AuxNs5993
  aux_sym_9542 : AuxNs839
  aux_sym_9969 : AuxNs1339
  aux_sym_7168 : AuxNs5849
  aux_sym_8802 : auxDef_2532
  aux_sym_985 : auxDef_10347
  aux_sym_8667 : auxDef_2343

structure AuxStruct52 : Prop where
  aux_sym_1896 : derivationPolyCoeffDef
  aux_sym_1642 : AuxNs5934
  aux_sym_5954 : AuxNs732
  aux_sym_9656 : auxDef_6381
  aux_sym_9012 : finsetCardSumDef_14
  aux_sym_4825 : finsetCardDef_85
  aux_sym_5579 : auxDef_1288
  aux_sym_6123 : finsetCardSumDef_13
  aux_sym_5851 : AuxNs2584
  leadingTerm : auxDef_14247
  aux_sym_5459 : mvpolyPolyRingHomDef_3
  aux_sym_4343 : auxDef_9799
  aux_sym_11014 : auxDef_9749
  aux_sym_6861 : derivationMvpolyCoeffDef_2
  aux_sym_3216 : auxDef_12156
  aux_sym_9067 : AuxNs3488
  aux_sym_739 : algHomPrimeDef_3
  aux_sym_10842 : auxDef_7218

structure AuxStruct223 : Prop where
  aux_sym_7544 : auxDef_2951
  aux_sym_11021 : auxDef_11532
  fld_2003 : auxDef_13331
  fld_276 : auxDef_5709
  fld_2393 : auxDef_342
  fld_1517 : auxDef_9864
  fld_2800 : auxDef_11472
  fld_2871 : auxDef_10061
  fld_2169 : auxDef_9989
  aux_sym_5473 : AuxNs3150

structure AuxStruct288 : Prop where
  aux_sym_8750 : AuxNs1494
  aux_sym_906 : AuxNs2285
  aux_sym_6547 : AuxNs2727
  aux_sym_6203 : AuxNs6041
  aux_sym_4801 : auxDef_991
  aux_sym_6997 : AuxNs2026
  aux_sym_1789 : logDef_148
  aux_sym_10559 : AuxNs3379
  aux_sym_598 : AuxNs1771
  aux_sym_5637 : auxDef_10324

structure AuxNs210 : Prop where
  ball : AuxNs4600
  etale : mvpolyFinsetCardDef_13
  sized : cardAevalDef
  reg : derivationMvpolyLogDef
  linear : sumDef_148
  dependent : auxDef_230
  aux_sym_4716 : mvpolyPolyCardDef
  bound : cardDef_125
  above : mvpolyAlgHomFinsetDef_7
  adjoin : auxDef_78
  extension : auxDef_10347
  lift : auxDef_12666
  mult : logDef_148
  basis : linIndepExpDef_2

theorem aux_lem_27563 (k : AuxStruct341) (l : AuxStruct118) (g : AuxStruct103) (s : AuxStruct52) (o : AuxStruct223)
    (c : AuxStruct288) : AuxNs210 :=
  have aux_sym_5421 := l.aux_sym_9962 k.aux_sym_7738
  have add := l.aux_sym_5363 k.aux_sym_7738 l.aux_sym_10588
  have dichotomy := l.aux_sym_885 k.aux_sym_7738 k.short l.aux_sym_10588 l.aux_sym_5780
  have etale := g.aux_sym_7201 k.aux_sym_6031 k.parameters
  have sized := g.aux_sym_5481 k.aux_sym_6266 k.ext etale
  have reg := g.aux_sym_10742 k.ext sized
  have linear := g.aux_sym_10030 reg
  have dual := g.aux_sym_9198 reg linear
  have dependent := g.aux_sym_6049 k.aux_sym_6266 sized reg
  have aux_sym_4716 := g.aux_sym_9542 k.aux_sym_6031 k.factor sized
  have above := g.aux_sym_7168 k.lift k.aux_sym_6266 k.ext etale
  have adjoin := g.aux_sym_8802 k.cut reg above
  have gate := g.aux_sym_8667 k.aux_sym_2624 aux_sym_5421 reg linear dependent
  have roots := s.aux_sym_11014 s.aux_sym_1896 s.aux_sym_1642 s.aux_sym_5459 (s.aux_sym_4343 s.aux_sym_1896
    (s.aux_sym_5954 s.aux_sym_1896) (s.aux_sym_5579 s.aux_sym_9012 s.aux_sym_4825) s.aux_sym_6123 s.aux_sym_5851
    s.leadingTerm) (s.aux_sym_9656 s.aux_sym_1896 s.aux_sym_1642)
  have lift := s.aux_sym_10842 k.closure l.aux_sym_5780 reg linear dual (g.aux_sym_9969 aux_sym_4716) (s.aux_sym_9067
    s.aux_sym_6861 roots (s.aux_sym_3216 s.aux_sym_1896 roots)) s.aux_sym_739
  have iterates := o.fld_2003 reg linear
  have h_step_1416 := o.aux_sym_5473 l.aux_sym_5780 reg linear dual (o.fld_2169 dichotomy reg iterates
    (o.fld_276 reg linear (o.aux_sym_11021 k.aux_sym_7738 l.aux_sym_5780 o.aux_sym_7544) iterates)
    (o.fld_2800 (o.fld_2393 k.aux_sym_7738 l.aux_sym_10588) (o.fld_1517 k.aux_sym_7738))
    (o.fld_2871 reg linear iterates))
  have aux_sym_5874 := c.aux_sym_6997 k.aux_sym_7738 l.aux_sym_10588 l.aux_sym_5780 aux_sym_5421 add (l.aux_sym_2507 k.aux_sym_7738 l.aux_sym_10588)
    l.aux_sym_7450 reg linear g.aux_sym_985 adjoin gate dual (c.aux_sym_8750 reg g.aux_sym_985)
    (c.aux_sym_906 k.bracket k.aux_sym_2690 reg linear) (c.aux_sym_6203 k.bracket k.aux_sym_7738 add
      (l.aux_sym_9479 k.aux_sym_7738) reg linear (c.aux_sym_6547 k.aux_sym_7738 l.aux_sym_10588)) (c.aux_sym_4801 reg dual)
  ⟨l.aux_sym_10588, etale, sized, reg, linear, dependent, aux_sym_4716, g.aux_sym_9969 aux_sym_4716, above, adjoin, g.aux_sym_985,
    lift, c.aux_sym_1789, c.aux_sym_5637 aux_sym_5421 dichotomy reg c.aux_sym_1789 aux_sym_5874 (c.aux_sym_598 aux_sym_5421 reg c.aux_sym_1789 h_step_1416
      (c.aux_sym_10559 k.aux_sym_7738 l.aux_sym_10588 reg linear dual s.aux_sym_6861 c.aux_sym_1789 lift gate) aux_sym_5874)⟩

end aux_sym_5167.V.AuxNs1303
