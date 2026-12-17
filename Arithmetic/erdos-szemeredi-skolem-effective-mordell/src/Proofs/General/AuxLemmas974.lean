module
public import Proofs.Polynomial.PolyFinsetSum3
public import Proofs.IntermediateField.IntermediateFieldValuationDerivation50
public import Proofs.IntermediateField.IntermediateFieldPolyFinrank18
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehler20
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehler19
public import Proofs.Polynomial.PolyComplexFinsetEq
public import Proofs.NumberField.NumberFieldPlaceValuationLt4
public import Proofs.MvPolynomial.MvpolyPolyRingHom55
public import Proofs.IntermediateField.IntermediateFieldValuationPolyLe25
public import Proofs.Norm.ComplexNormEq
public import Proofs.NumberField.NumberFieldMvpolyPolyEq29
public import Proofs.Norm.ComplexNormEqZero
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq26
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq28
public import Proofs.Polynomial.PolyRingHomAlgHomEq5
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankEq15
public import Proofs.NumberField.NumberFieldAlgHom5
public import Proofs.General.LogEq2
public import Proofs.NumberField.NumberFieldPlaceValuationEq5
public import Proofs.Polynomial.PolyFinsetCardLe3
public import Proofs.IntermediateField.IntermediateFieldPolyMatrix15
public import Proofs.IntermediateField.IntermediateFieldPolySubmoduleEq7
public import Proofs.NumberField.NumberFieldMvpolyLogNeZero
public import Proofs.Polynomial.PolyCoeff
public import Proofs.Polynomial.PolyMatrixDetEqZero2
public import Proofs.IntermediateField.IntermediateFieldKaehlerSubmodule
public import Proofs.NumberField.NumberFieldMvpolyFinrank91
public import Proofs.NumberField.NumberFieldAlgHomLogNe
public import Proofs.Euclidean.EuclideanEq
public import Proofs.IntermediateField.IntermediateFieldKaehlerPolyEq3
public import Proofs.Polynomial.PolyPowerSeriesSubmoduleMem
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe49
public import Proofs.NumberField.NumberFieldMatrixSubmodule4
public import Proofs.Valuation.ValuationPolyPowerSeriesLt
public import Proofs.NumberField.NumberFieldFinsetIUnionNe
public import Proofs.NumberField.NumberFieldRingHomAlgHom10
public import Proofs.Complex.ComplexMod10
public import Proofs.Complex.ComplexMod8
public import Proofs.IntermediateField.IntermediateFieldPolyFinrank15
public import Proofs.NumberField.NumberFieldMvpolyAlgHomMem
public import Proofs.Polynomial.PolySubmoduleIdeal4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankEq5
public import Proofs.NumberField.NumberFieldPolyRingHom9
public import Proofs.NumberField.NumberFieldPolyFinrankEqZero2
public import Proofs.IntermediateField.IntermediateFieldPolyFinsetEq
public import Proofs.NumberField.NumberFieldMvpolyMatrixEqZero8
public import Proofs.NumberField.NumberFieldPlaceValuationLt2
public import Proofs.NumberField.NumberFieldPlaceRingHomLe2
public import Proofs.IntermediateField.IntermediateFieldPolyPowerSeries2
public import Proofs.IntermediateField.IntermediateFieldPolyPowerSeriesEq
public import Proofs.Polynomial.PolyCoeffEq2
public import Proofs.Complex.ComplexEq

public section

namespace AuxNs3019.AuxNs4487

open AuxNs3019.AuxNs6255 AuxNs3019.AuxNs2440

theorem aux_lem_28029 : kaehlerSubmoduleLinIndepDef_2 := aux_lem_28119 AuxNs6018.aux_decl_175

theorem aux_sym_9253 : auxDef_1181 :=
  aux_lem_15127 (aux_lem_27956 AuxNs6018.aux_lem_5960 AuxNs6018.aux_decl_175) aux_lem_28029
    aux_lem_31259 aux_lem_31743

theorem aux_lem_28277 : polyAlgHomDef_14 :=
  aux_lem_11331 aux_lem_1097 aux_lem_10254
    (aux_lem_2111 AuxNs6018.aux_decl_175 aux_lem_26496)

theorem aux_lem_10533 : AuxNs2372 where
  aux_sym_10485 := aux_lem_8404
    (aux_lem_15021 aux_lem_26165 aux_lem_32049)
    aux_lem_23080 aux_lem_16574 (aux_lem_6216 aux_lem_26165)
  fld_806 := aux_lem_12642 aux_lem_16280 aux_lem_23079
    (aux_lem_27603 aux_lem_26165)
  fld_1173 n d U h := aux_lem_6532 aux_lem_20502 n d U
    (aux_lem_15333 aux_lem_2070 (aux_lem_6112 aux_lem_1987)
      (aux_lem_20973 aux_lem_1987) aux_lem_27800 aux_lem_1097
      (aux_lem_19063 aux_lem_1097 aux_lem_16281 aux_sym_9253) aux_lem_28277
      n d U h)
  cluster := aux_lem_7854 aux_lem_23079 aux_lem_1853 aux_lem_9685
    (aux_lem_18948 aux_lem_1853)
  aux_sym_9164 B h := aux_lem_15476 (B + 1)
    (aux_lem_4648 B (aux_lem_15658 B h))
  aux_sym_3472 B N h h' := aux_lem_29298 _
    (aux_lem_30139 aux_lem_2186 aux_lem_24346
      aux_lem_2218 aux_lem_9054 B N h h')
  aux_sym_2811 := aux_lem_16968

theorem aux_lem_26637 : AuxNs2440.auxDef_255 :=
  aux_lem_10533.aux_lem_19243 aux_lem_29643
    (aux_lem_31792 aux_lem_27788 aux_lem_17489)

end AuxNs3019.AuxNs4487
