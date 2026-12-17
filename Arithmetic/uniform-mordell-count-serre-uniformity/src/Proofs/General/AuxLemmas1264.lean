import Proofs.Weierstrass.WeierstrassNumberFieldFinrank14
import Proofs.General.AuxLemmas1276
import Proofs.Derivation.DerivationPolyPowerSeries3
import Proofs.MvPolynomial.MvpolyMatrixRingHom31
import Proofs.Weierstrass.WeierstrassNumberFieldMvpoly5
import Proofs.General.AuxLemmas1271
import Proofs.Weierstrass.WeierstrassNumberFieldValuationLe8
import Proofs.MvPolynomial.MvpolyPolyPowerSeriesEq8
import Proofs.Weierstrass.WeierstrassNumberFieldValuationLt4
import Proofs.Valuation.ValuationMvpolyPolyEq7
import Proofs.Weierstrass.WeierstrassNumberFieldValuationLe9
import Proofs.Derivation.DerivationPowerSeriesCoeffEq
import Proofs.MvPolynomial.MvpolyPolyPowerSeriesEqZero
import Proofs.Derivation.DerivationMvpolyPoly52
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberFieldEqZero3
import Proofs.MvPolynomial.MvpolyPowerSeriesComplex
import Proofs.MvPolynomial.MvpolyPolyMatrix136
import Proofs.MvPolynomial.MvpolyMatrixDetEq53
import Proofs.Matrix.MatrixZmodPrime24
import Proofs.Weierstrass.WeierstrassNumberFieldPlaceLe5
import Proofs.NumberField.NumberFieldPlaceValuationEq9
import Proofs.Norm.PrimeComplexNormEq
import Proofs.Matrix.MatrixDetSubmodule29
import Proofs.Polynomial.PolyMatrixTrace3
import Proofs.NumberField.NumberFieldPolyFinrankEq8
import Proofs.Matrix.MatrixDetTraceLe7
import Proofs.Weierstrass.WeierstrassPolyEq
import Proofs.General.AuxLemmas1272
import Proofs.PowerSeries.PowerSeriesMatrixSubring
import Proofs.NumberField.NumberFieldMvpolyMatrix108
import Proofs.Weierstrass.WeierstrassNumberFieldValuation8
import Proofs.Weierstrass.WeierstrassNumberFieldValuationEq14
import Proofs.Weierstrass.WeierstrassNumberFieldValuationEq11
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberFieldEq5
import Proofs.PowerSeries.PowerSeriesMatrixSubgroup
import Proofs.Weierstrass.WeierstrassNumberFieldValuationEq13
import Proofs.General.AuxLemmas1259
import Proofs.Weierstrass.WeierstrassNumberFieldPoly13
import Proofs.General.AuxLemmas1268
import Proofs.Weierstrass.WeierstrassAlgHomFinsetLt
import Proofs.Weierstrass.WeierstrassGaloisIntermediateFieldMem2
import Proofs.Weierstrass.WeierstrassMvpolyMatrixLe
import Proofs.Weierstrass.WeierstrassAlgHomPrimeMem
import Proofs.Weierstrass.WeierstrassMatrixPrimeLe
import Proofs.Weierstrass.WeierstrassZmodPrimeEq
import Proofs.Prime.PrimeEq
import Proofs.Weierstrass.WeierstrassGaloisRingHom
import Proofs.Matrix.MatrixZmodPrimeLt
import Proofs.Weierstrass.WeierstrassNumberFieldMatrix38
import Proofs.Weierstrass.WeierstrassMvpolyPoly2
import Proofs.Weierstrass.WeierstrassMatrixPrimeEq2
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLt3
import Proofs.Weierstrass.WeierstrassNumberFieldFinrankMem
import Proofs.Weierstrass.WeierstrassNumberFieldMatrix37
import Proofs.Weierstrass.WeierstrassNumberFieldValuationLe7
import Proofs.Weierstrass.WeierstrassFinsetSum
import Proofs.Weierstrass.WeierstrassNumberFieldFinrankEq3
import Proofs.Submodule.SubmoduleIdealLocalization4
import Proofs.NumberField.NumberFieldPolyFinrankMem3
import Proofs.Weierstrass.WeierstrassNumberFieldValuationLt2
import Proofs.NumberField.NumberFieldMod41
import Proofs.Weierstrass.WeierstrassGaloisNumberField35
import Proofs.Weierstrass.WeierstrassNumberFieldFinrankLe12
import Proofs.Topology.ZmodComplexFilterLe
import Proofs.Weierstrass.WeierstrassGaloisIntermediateFieldLe3
import Proofs.Weierstrass.WeierstrassNumberFieldPrime
import Proofs.ZMod.ZmodFinsetEq
import Proofs.NumberField.NumberFieldValuationPowerSeries2
import Proofs.Matrix.MatrixSubringPrime
import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEq22
import Proofs.Weierstrass.WeierstrassNumberFieldMatrix30
import Proofs.Weierstrass.WeierstrassNumberFieldValuation9
import Proofs.Weierstrass.WeierstrassNumberFieldMvpoly6
import Proofs.Finset.FinsetCardIUnionLe3
import Proofs.NumberField.NumberFieldPlaceIdealEq13

namespace aux_sym_5167.AuxNs404.AuxNs2272

open aux_sym_4157 AuxNs3019 AuxNs3019.AuxNs4284 aux_sym_5167.AuxNs105.aux_sym_66

theorem aux_lem_27660 : auxDef_1951 := aux_lem_10360 aux_lem_24281

theorem aux_lem_3402 : weierstrassNumberFieldFinrankDef_58 :=
  aux_lem_4705 aux_lem_1626

theorem aux_lem_17169 : weierstrassEvalDef_2 :=
  aux_lem_1262 aux_lem_31308

theorem aux_lem_15051 : numberFieldPrimeFinsetDef_2 :=
  aux_lem_2407 aux_lem_26604 aux_lem_2091
    aux_lem_17169

theorem aux_lem_3979 : numberFieldPowerSeriesLaurentDef :=
  aux_lem_9308 aux_lem_17169 (aux_lem_878 aux_lem_19793
    aux_lem_17169 aux_lem_15051)

theorem aux_lem_12483 : weierstrassNumberFieldPowerSeriesDef :=
  aux_lem_22344 aux_lem_9590 aux_lem_8964 (aux_lem_10711
    aux_lem_19793) aux_lem_17212 aux_lem_26938 aux_lem_17169
    aux_lem_15051 (aux_lem_17269 aux_lem_17169 aux_lem_15051)
    aux_lem_3979 aux_lem_8011 (aux_lem_29582 aux_lem_29380
    aux_lem_9590 (aux_lem_10711 aux_lem_19793) aux_lem_15051
    aux_lem_3979 aux_lem_8011 aux_lem_28656 aux_lem_7029)

theorem aux_lem_32997 : weierstrassNumberFieldFinrankDef_77 :=
  aux_lem_28712 aux_lem_26908 aux_lem_8964 aux_lem_9126
    aux_lem_10591 aux_lem_12483 aux_lem_5886 aux_sym_4319
    aux_lem_22887 aux_lem_8491 aux_lem_18603 aux_lem_4213 aux_lem_5415
    aux_lem_22239 aux_lem_21433 aux_lem_32219 aux_lem_31330

theorem aux_lem_32601 : weierstrassNumberFieldFinrankDef_28 :=
  aux_lem_19597 aux_lem_23397 aux_lem_31480 aux_lem_9523 aux_lem_18219
    aux_lem_20316 (aux_lem_13496 (aux_lem_19461
    aux_lem_11112 aux_lem_12098 aux_lem_9523 aux_lem_30965 aux_lem_19793
    (aux_lem_6794 aux_sym_6140)) (aux_lem_758 aux_lem_9523
    aux_lem_27660 aux_lem_11112 aux_lem_18219)) (aux_lem_9617
    (aux_lem_1828 aux_lem_9523 aux_lem_27660 (aux_lem_8337
    aux_lem_19777) aux_lem_4287 aux_lem_19777
    aux_lem_26560 aux_lem_13728 aux_lem_19464) (aux_lem_1325
    aux_lem_13718) aux_lem_9523) (aux_lem_10137 (aux_lem_7044
    (aux_lem_4771 aux_lem_28432 aux_lem_21060
    aux_lem_7851 (aux_lem_18998 aux_lem_6510) aux_lem_20985 aux_lem_19793)
    aux_lem_20893 aux_lem_23397 aux_lem_31480 aux_lem_18219) aux_lem_19793)
    (aux_lem_23995 aux_lem_30647 aux_lem_13613 aux_lem_30896)
    aux_lem_26586 aux_lem_14272 (aux_lem_17003 aux_lem_28331)

theorem aux_lem_22511 : weierstrassGaloisIntermediateFieldDef_9 :=
  aux_lem_17393
    (AuxNs2974.aux_lem_28230 aux_lem_6510
    aux_lem_9590 aux_lem_19793 aux_lem_20893 aux_lem_23397 aux_lem_31480
    aux_lem_18219) (aux_lem_6625 aux_lem_5535 aux_lem_8772
    aux_lem_2812 aux_lem_30538 (aux_lem_6880
    aux_lem_20893 aux_lem_23397 aux_lem_31480 aux_lem_18219 aux_lem_3465)
    aux_lem_28432 aux_lem_19793)

theorem aux_lem_31074 : weierstrassNumberFieldFinrankDef_19 :=
  aux_lem_20260 aux_lem_19793 aux_lem_18011
    aux_lem_24176 aux_lem_32997 aux_lem_26561 aux_lem_5605 aux_lem_32601
    aux_lem_22511 aux_sym_10364.1 aux_lem_3402

theorem aux_lem_30258 : weierstrassNumberFieldFinrankDef_56 bound :=
  (aux_lem_5312 aux_lem_1012 aux_lem_31074 aux_lem_4414 aux_lem_26224).1

theorem aux_lem_9598 : weierstrassPrimeDef_52 (bound 1 1) :=
  (aux_lem_5312 aux_lem_1012 aux_lem_31074 aux_lem_4414 aux_lem_26224).2

end aux_sym_5167.AuxNs404.AuxNs2272
