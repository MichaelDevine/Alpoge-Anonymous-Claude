import Proofs.MvPolynomial.MvpolyMatrixDet74
import Proofs.MvPolynomial.MvpolyPolyAlgHom22
import Proofs.MvPolynomial.MvpolyMatrixDetLe11
import Proofs.Calculus.ComplexDerivContinuousEq
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEqZero2
import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerEq2
import Proofs.MvPolynomial.MvpolyPolyMatrix86
import Proofs.MvPolynomial.MvpolyPolyRingHom19
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq16
import Proofs.MvPolynomial.MvpolyIdealRingHomExists
import Proofs.MvPolynomial.MvpolyPolySubmoduleIff
import Proofs.MvPolynomial.MvpolyIdealComplexEq
import Proofs.MvPolynomial.MvpolyMatrixIdealIff2
import Proofs.Complex.ComplexFinsetIUnionSubset
import Proofs.Complex.ComplexLe
import Proofs.MvPolynomial.MvpolySubmoduleIdeal16
import Proofs.MvPolynomial.MvpolySubmoduleIdealEq7
import Proofs.Complex.SubgroupComplexIUnion
import Proofs.Polynomial.PolyIdealLocalizationEq
import Proofs.Matrix.MatrixDetSubmodule65
import Proofs.Polynomial.PolyMatrixSubmodule26
import Proofs.MvPolynomial.MvpolyMatrixDet250
import Proofs.Matrix.MatrixComplexFilter17
import Proofs.Matrix.MatrixSubmoduleLinIndepDefs
import Proofs.General.AuxLemmas1589
import Proofs.Polynomial.PolyMatrixComplex8
import Proofs.Matrix.MatrixSubmoduleLinearMapEq60
import Proofs.MvPolynomial.MvpolyMatrixDetLe45
import Proofs.MvPolynomial.MvpolyMatrixFinrankMem4
import Proofs.Matrix.MatrixDetSubmodule45
import Proofs.Matrix.MatrixComplexFilter18
import Proofs.MvPolynomial.MvpolyMatrixComplexNeZero3
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLe3
import Proofs.MvPolynomial.MvpolyMatrixSubmodule49
import Proofs.MvPolynomial.MvpolyPolyMatrixEq72
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealLe12
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq58
import Proofs.MvPolynomial.MvpolyMatrixDetEqZero8
import Proofs.MvPolynomial.MvpolyPolyMatrixEq89
import Proofs.Calculus.ComplexDerivFilter7
import Proofs.MvPolynomial.MvpolyMatrixSubgroup15
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleIff9
import Proofs.MvPolynomial.MvpolyPolyMatrix240
import Proofs.MvPolynomial.MvpolyMatrixComplexMem3
import Proofs.General.AuxDefs64
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34
import Proofs.Matrix.MatrixSubmodule2
import Proofs.Matrix.MatrixSubmoduleIff
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4
import Proofs.Matrix.MatrixDetFinrankEqZero
import Proofs.Matrix.MatrixSubgroupFinset
import Proofs.Matrix.MatrixTraceComplexEq2
import Proofs.MvPolynomial.MvpolyMatrixComplex80
import Proofs.Matrix.MatrixComplexEventually7
import Proofs.General.AuxLemmas1553
import Proofs.Matrix.MatrixFinrankSubmoduleMem4
import Proofs.General.AuxLemmas1507

set_option autoImplicit false
namespace AuxNs5283

structure AuxNs372 : Prop where

theorem aux_lem_18369 (_o : AuxNs372) : aux_sym_9078.F.aux_sym_10678 :=
  aux_sym_9078.F.aux_lem_28231
theorem aux_lem_13765 (o : AuxNs372) : aux_sym_9078.F.subgroupComplexDef_8 :=
  aux_sym_9078.F.aux_lem_1952 (aux_lem_18369 o)
theorem aux_lem_21482 (_o : AuxNs372) : aux_sym_9078.F.auxDef_10148 :=
  aux_sym_9078.F.aux_lem_18131
theorem aux_lem_23700 (o : AuxNs372) : aux_sym_9078.F.AuxNs249 :=
  aux_sym_9078.F.aux_decl_687 (aux_lem_21482 o)
theorem aux_lem_30160 (_o : AuxNs372) : aux_sym_9078.F.AuxNs452 :=
  aux_sym_9078.F.aux_lem_9893
theorem aux_lem_29956 (o : AuxNs372) : aux_sym_9078.F.aux_sym_8323 :=
  aux_sym_9078.F.aux_lem_26517 (aux_lem_23700 o) (aux_lem_30160 o)
theorem aux_sym_7851 (_o : AuxNs372) : aux_sym_9078.F.aux_sym_918 :=
  aux_sym_9078.F.aux_lem_13358
theorem aux_sym_1890 (_o : AuxNs372) : aux_sym_9078.F.auxDef_11238 :=
  aux_sym_9078.F.aux_lem_3728
theorem aux_sym_10219 (o : AuxNs372) : aux_sym_9078.F.mvpolyIdealComplexDef_41 :=
  aux_sym_9078.F.aux_lem_17911 (aux_sym_1890 o)
theorem aux_lem_28573 (o : AuxNs372) : aux_sym_9078.F.aux_sym_3199 :=
  aux_sym_9078.F.aux_lem_28185 (aux_lem_23700 o) (aux_lem_30160 o) (aux_lem_29956 o) (aux_sym_7851 o) (aux_sym_10219 o)
theorem aux_lem_9878 (_o : AuxNs372) : aux_sym_6671.Lie.aux_sym_8163 :=
  aux_sym_6671.L.aux_lem_25823
theorem aux_lem_24715 (_o : AuxNs372) : aux_sym_6671.F.aux_sym_3085 :=
  aux_sym_6671.L.aux_lem_8125
theorem aux_lem_6423 (_o : AuxNs372) : aux_sym_6671.Lie.AuxNs2224 :=
  aux_sym_6671.L.aux_lem_31058
theorem aux_lem_28377 (_o : AuxNs372) : aux_sym_6671.N.aux_sym_8136 :=
  aux_sym_6671.L.aux_lem_6194
theorem aux_lem_7468 (o : AuxNs372) : aux_sym_6671.F.aux_sym_10759 :=
  aux_sym_6671.L.aux_lem_27623 (aux_lem_9878 o) (aux_lem_6423 o) (aux_lem_28377 o)
theorem aux_lem_29894 (_o : AuxNs372) : aux_sym_6671.F.aux_sym_11004 :=
  aux_sym_6671.L.aux_lem_25332
theorem aux_lem_22178 (_o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_11988 :=
  aux_sym_6671.AuxStruct23.aux_sym_4794
theorem aux_lem_28796 (o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_9268 :=
  aux_lem_22178 o (aux_lem_9878 o) (aux_lem_6423 o)
theorem aux_lem_20782 (_o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_11145 :=
  aux_sym_6671.AuxStruct23.aux_sym_6753
theorem aux_lem_3175 (o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_11976 :=
  aux_lem_20782 o (aux_lem_9878 o) (aux_lem_6423 o) (aux_lem_28796 o)
theorem aux_lem_11771 (_o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_6569 :=
  aux_sym_6671.AuxStruct23.aux_sym_204
theorem aux_lem_14610 (o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_13616 :=
  aux_lem_11771 o (aux_lem_24715 o)
theorem aux_lem_21061 (_o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_331 :=
  aux_sym_6671.AuxStruct23.aux_lem_9062
theorem aux_lem_16239 (o : AuxNs372) : aux_sym_6671.AuxStruct23.complexContinuousNormDef_2 :=
  aux_lem_21061 o (aux_lem_28796 o) (aux_lem_3175 o)
theorem aux_lem_24277 (_o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_3304 :=
  aux_sym_6671.AuxStruct23.aux_sym_4706
theorem aux_lem_23222 (_o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_4056 :=
  aux_sym_6671.AuxStruct23.aux_sym_373
theorem aux_lem_10535 (_o : AuxNs372) : aux_sym_6671.N.auxDef_11238 :=
  aux_sym_6671.L.aux_lem_11768
theorem aux_lem_3701 (_o : AuxNs372) : aux_sym_6671.Lie.auxDef_12162 :=
  aux_sym_6671.L.aux_lem_14089
theorem aux_lem_16836 (_o : AuxNs372) : aux_sym_6671.Lie.AuxNs6120 :=
  aux_sym_6671.L.aux_lem_29705
theorem aux_lem_9656 (o : AuxNs372) : aux_sym_6671.aux_sym_10665.auxDef_10560 :=
  aux_sym_6671.aux_sym_10665.P.aux_lem_13551 (aux_lem_28377 o) (aux_lem_10535 o) (aux_lem_9878 o) (aux_lem_6423 o) (aux_lem_3701 o) (aux_lem_16836 o)
theorem aux_lem_6879 (o : AuxNs372) : aux_sym_6671.AuxStruct23.AuxNs1720 :=
  aux_lem_23222 o (aux_lem_24715 o) (aux_lem_9656 o) (aux_lem_28796 o)
theorem aux_lem_20745 (o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_11677 :=
  aux_lem_24277 o (aux_lem_24715 o) (aux_lem_3175 o) (aux_lem_16239 o) (aux_lem_6879 o)
theorem aux_lem_13620 (_o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_5960 :=
  aux_sym_6671.AuxStruct23.aux_sym_7649
theorem aux_lem_24004 (o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_12162 :=
  aux_lem_13620 o (aux_lem_24715 o) (aux_lem_28796 o) (aux_lem_16239 o)
theorem aux_lem_12474 (_o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_1638 :=
  aux_sym_6671.AuxStruct23.aux_sym_6591
theorem aux_lem_5194 (o : AuxNs372) : aux_sym_6671.F.aux_sym_3740 :=
  aux_sym_6671.L.aux_lem_15211 (aux_lem_9878 o) (aux_lem_6423 o) (aux_lem_28377 o) (aux_lem_10535 o)
theorem aux_lem_15633 (_o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_2835 :=
  aux_sym_6671.AuxStruct23.aux_sym_281
theorem aux_lem_13856 (_o : AuxNs372) : aux_sym_9078.auxDef_1447 :=
  aux_sym_9078.aux_sym_956.aux_lem_33471
theorem aux_lem_20360 (_o : AuxNs372) : aux_sym_9078.auxDef_12978 :=
  aux_sym_9078.aux_lem_4310
theorem aux_lem_26296 (o : AuxNs372) : aux_sym_9078.mvpolyIdealComplexDef_48 :=
  aux_lem_13856 o (aux_lem_20360 o)
theorem aux_lem_22427 (_o : AuxNs372) : aux_sym_9078.aux_sym_7370 :=
  aux_sym_9078.aux_lem_29813
theorem aux_lem_5695 (_o : AuxNs372) : aux_sym_9078.aux_sym_7618 :=
  aux_sym_9078.aux_lem_3321
theorem aux_lem_1895 (o : AuxNs372) : aux_sym_6671.auxDef_1901 :=
  aux_sym_6671.R.aux_lem_9510 (aux_lem_5695 o)
theorem aux_lem_20496 (o : AuxNs372) : aux_sym_6671.F.auxDef_4529 :=
  aux_sym_6671.aux_sym_122.find (aux_lem_1895 o)
theorem aux_lem_5283 (o : AuxNs372) : aux_sym_6671.F.auxDef_3095 :=
  aux_sym_6671.aux_sym_122.aux_lem_10147 (aux_lem_22427 o) (aux_lem_24715 o) (aux_lem_5194 o) (aux_lem_7468 o) (aux_lem_29894 o) (aux_lem_20496 o)
theorem aux_lem_5692 (o : AuxNs372) : aux_sym_6671.F.compactDef_3 :=
  aux_sym_6671.aux_sym_122.aux_lem_14111 (aux_lem_24715 o) (aux_lem_7468 o) (aux_lem_29894 o) (aux_lem_3175 o) (aux_lem_5283 o)
theorem aux_lem_25507 (_o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_8170 :=
  aux_sym_6671.AuxStruct23.aux_sym_3955
theorem aux_lem_28666 (o : AuxNs372) : aux_sym_6671.AuxStruct23.complexDerivDistDef_18 :=
  aux_lem_25507 o (aux_lem_9878 o) (aux_lem_6423 o) (aux_lem_5194 o) (aux_lem_28796 o) (aux_lem_3175 o)
theorem aux_lem_18654 (_o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_2392 :=
  aux_sym_6671.AuxStruct23.aux_decl_367
theorem aux_lem_3857 (o : AuxNs372) : aux_sym_6671.AuxStruct23.aux_sym_672 :=
  aux_lem_18654 o (aux_lem_3175 o)
theorem aux_lem_5544 (_o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_9088 :=
  aux_sym_6671.AuxStruct23.aux_sym_5170
theorem aux_lem_18328 (_o : AuxNs372) : aux_sym_9078.aux_sym_3867 :=
  aux_sym_9078.aux_lem_25287
theorem aux_lem_18334 (_o : AuxNs372) : aux_sym_6671.aux_sym_10665.auxDef_9017 :=
  aux_sym_6671.aux_sym_10665.Y.aux_lem_8016
theorem aux_lem_7165 (_o : AuxNs372) : aux_sym_2832.aux_sym_5475.complexDef_17 :=
  aux_sym_2832.aux_sym_5475.Q.aux_sym_1335
theorem aux_lem_27324 (o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_11976 :=
  aux_sym_6671.aux_sym_298.MvpolyMatrixNs34.aux_sym_6753 (aux_lem_9878 o) (aux_lem_6423 o) (aux_lem_7165 o)
theorem aux_lem_21355 (o : AuxNs372) : aux_sym_6671.aux_sym_10665.subalgebraComplexDef_3 :=
  aux_sym_6671.aux_sym_10665.P.aux_lem_1976 (aux_lem_9656 o) (aux_lem_27324 o) (aux_lem_24715 o)
theorem aux_lem_2642 (o : AuxNs372) : aux_sym_6671.aux_sym_10665.aux_sym_4958 :=
  aux_sym_6671.aux_sym_10665.P.aux_lem_17785 (aux_lem_9656 o) (aux_lem_28377 o) (aux_lem_10535 o) (aux_lem_9878 o) (aux_lem_27324 o) (aux_lem_24715 o)
theorem aux_lem_29189 (_o : AuxNs372) : aux_sym_6671.aux_sym_10665.auxDef_6962 :=
  aux_sym_6671.aux_sym_10665.Y.aux_lem_12072
theorem aux_lem_12551 (_o : AuxNs372) : aux_sym_9078.auxDef_12687 :=
  aux_sym_9078.aux_sym_956.aux_lem_9936
theorem aux_lem_4039 (_o : AuxNs372) : aux_sym_9078.AuxNs459 :=
  aux_sym_9078.aux_lem_15994
theorem aux_lem_30094 (_o : AuxNs372) : aux_sym_9078.aux_sym_9301 :=
  aux_sym_9078.aux_lem_22147
theorem aux_lem_21001 (o : AuxNs372) : aux_sym_6671.auxDef_12687 :=
  aux_sym_6671.R.aux_lem_19898 (aux_lem_12551 o) (aux_lem_4039 o) (aux_lem_30094 o) (aux_lem_5695 o)
theorem aux_lem_701 (_o : AuxNs372) : aux_sym_6671.N.auxDef_2633 :=
  aux_sym_6671.N.MatrixDetNs35.aux_sym_1032
theorem aux_lem_26233 (o : AuxNs372) : aux_sym_6671.N.auxDef_13518 :=
  aux_lem_701 o (aux_lem_28377 o) (aux_lem_10535 o)
theorem aux_lem_26798 (o : AuxNs372) : aux_sym_6671.aux_sym_10665.complexEventuallyNhdsDef_4 :=
  aux_sym_6671.N.MatrixFinrankNs3.aux_sym_8191 (aux_lem_28377 o) (aux_lem_10535 o) (aux_lem_26233 o) (aux_lem_5194 o)
theorem aux_lem_30567 (o : AuxNs372) : aux_sym_6671.aux_sym_10665.complexDef_162 :=
  aux_sym_6671.aux_sym_10665.P.aux_lem_2945 (aux_lem_9656 o) (aux_lem_27324 o)
theorem aux_lem_28376 (o : AuxNs372) : aux_sym_6671.aux_sym_10665.aux_sym_4547 :=
  aux_sym_6671.aux_sym_10665.Y.aux_sym_6249 (aux_lem_28377 o) (aux_lem_10535 o) (aux_lem_26233 o) (aux_lem_9656 o)
theorem aux_lem_22210 (_o : AuxNs372) : aux_sym_6671.aux_sym_10665.eventuallyNhdsFilterDef :=
  aux_sym_6671.N.aux_sym_10325.aux_lem_12274
theorem aux_lem_29662 (o : AuxNs372) : aux_sym_6671.aux_sym_10665.complexDef_537 :=
  aux_sym_6671.aux_sym_10665.G.aux_sym_4235 (aux_lem_9878 o) (aux_lem_6423 o) (aux_lem_10535 o) (aux_lem_9656 o)
theorem aux_lem_7553 (o : AuxNs372) : aux_sym_6671.aux_sym_10665.auxDef_6114 :=
  aux_sym_6671.aux_sym_10665.B.aux_sym_7924 (aux_lem_9878 o) (aux_lem_28377 o) (aux_lem_10535 o) (aux_lem_24715 o) (aux_lem_9656 o) (aux_lem_21355 o) (aux_lem_30567 o) (aux_lem_28376 o) (aux_lem_22210 o) (aux_lem_26798 o) (aux_lem_29662 o)
theorem aux_lem_16780 (o : AuxNs372) : aux_sym_6671.aux_sym_10665.auxDef_4933 :=
  aux_lem_29189 o (aux_lem_21001 o) (aux_lem_28377 o) (aux_lem_10535 o) (aux_lem_26233 o) (aux_lem_26798 o) (aux_lem_24715 o) (aux_lem_5194 o) (aux_lem_7468 o) (aux_lem_29894 o) (aux_lem_5283 o) (aux_lem_9656 o) (aux_lem_21355 o) (aux_lem_7553 o) (aux_lem_28376 o)
theorem aux_lem_4038 (_o : AuxNs372) : aux_sym_9078.aux_sym_5345 :=
  aux_sym_9078.aux_lem_9121
theorem aux_lem_6774 (o : AuxNs372) : aux_sym_6671.aux_sym_10665.finrankComplexNormDef_2 :=
  aux_sym_6671.aux_sym_10665.AuxNs317.aux_lem_31211 (aux_lem_4038 o)
theorem aux_lem_33161 (o : AuxNs372) : aux_sym_6671.F.linIndepComplexCardDef :=
  aux_lem_18334 o (aux_lem_5194 o) (aux_lem_21355 o) (aux_lem_2642 o) (aux_lem_16780 o) (aux_lem_6774 o)
theorem aux_lem_25113 (o : AuxNs372) : aux_sym_6671.F.mvpolyComplexAevalDef_8 :=
  aux_sym_6671.aux_sym_122.aux_lem_33510 (aux_lem_33161 o)
theorem aux_lem_25444 (o : AuxNs372) : aux_sym_6671.auxDef_9491 :=
  aux_sym_6671.aux_sym_122.aux_sym_299 (aux_lem_26296 o) (aux_lem_18328 o) (aux_lem_23700 o) (aux_lem_30160 o) (aux_lem_29956 o) (aux_lem_24715 o) (aux_lem_5194 o) (aux_lem_7468 o) (aux_lem_29894 o) (aux_lem_5692 o) (aux_lem_3175 o) (aux_lem_16239 o) (aux_lem_28666 o) (aux_lem_3857 o) (aux_lem_25113 o)
theorem aux_lem_13183 (o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_13554 :=
  aux_lem_5544 o (aux_lem_23700 o) (aux_lem_30160 o) (aux_lem_29956 o) (aux_lem_5194 o) (aux_lem_25444 o)
theorem aux_lem_24735 (_o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_2488 :=
  aux_sym_6671.AuxStruct23.int
theorem aux_lem_31624 (o : AuxNs372) : aux_sym_6671.AuxStruct23.AuxNs2474 :=
  aux_lem_24735 o (aux_lem_24715 o) (aux_lem_16239 o) (aux_lem_6879 o)
theorem aux_lem_20979 (_o : AuxNs372) : aux_sym_6671.AuxStruct23.mvpolyPolyComplexDef_25 :=
  aux_sym_6671.AuxStruct23.aux_lem_9432
theorem aux_lem_29307 (o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_7877 :=
  aux_lem_15633 o (aux_lem_26296 o) (aux_lem_24715 o) (aux_lem_5194 o) (aux_lem_7468 o) (aux_lem_5692 o) (aux_lem_14610 o) (aux_lem_3175 o) (aux_lem_16239 o) (aux_lem_6879 o) (aux_lem_28666 o) (aux_lem_3857 o) (aux_lem_13183 o) (aux_lem_31624 o) (aux_lem_20979 o)
theorem aux_lem_20886 (o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_12418 :=
  aux_lem_12474 o (aux_lem_24715 o) (aux_lem_5194 o) (aux_lem_6879 o) (aux_lem_20745 o) (aux_lem_29307 o)
theorem aux_lem_16419 (_o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_537 :=
  aux_sym_6671.AuxStruct23.aux_sym_212
theorem aux_lem_7713 (o : AuxNs372) : aux_sym_9078.F.AuxNs197 :=
  aux_sym_9078.F.aux_lem_16596 (aux_lem_18369 o)
theorem aux_lem_7190 (_o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_3459 :=
  aux_sym_6671.AuxStruct23.aux_sym_1389
theorem aux_lem_25270 (o : AuxNs372) : aux_sym_6671.auxDef_4396 :=
  aux_lem_7190 o (aux_lem_24715 o) (aux_lem_20745 o)
theorem aux_lem_20021 (o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_229 :=
  aux_sym_6671.aux_sym_298.aux_sym_3719.aux_lem_87 (aux_lem_9878 o) (aux_lem_6423 o) (aux_lem_3701 o) (aux_lem_7165 o)
theorem aux_lem_21662 (o : AuxNs372) : aux_sym_6671.aux_sym_298.complexDef_385 :=
  aux_sym_6671.aux_sym_298.MatrixDetNs28.aux_sym_3870 (aux_lem_9878 o) (aux_lem_6423 o) (aux_lem_20021 o)
theorem aux_lem_6385 (o : AuxNs372) : aux_sym_6671.aux_sym_10665.AuxNs317.complexTendstoEventuallyDef_2 :=
  aux_sym_6671.aux_sym_10665.P.aux_lem_8191 (aux_lem_9656 o) (aux_lem_28377 o) (aux_lem_10535 o) (aux_lem_9878 o) (aux_lem_27324 o) (aux_lem_24715 o)
theorem aux_lem_18059 (o : AuxNs372) : aux_sym_6671.aux_sym_10665.auxDef_9742 :=
  aux_sym_6671.aux_sym_10665.Y.aux_lem_11424 (aux_lem_10535 o) (aux_lem_9656 o)
theorem aux_lem_30037 (o : AuxNs372) : aux_sym_6671.aux_sym_10665.Y.auxDef_4987 :=
  aux_sym_6671.aux_sym_10665.Y.aux_lem_10173 (aux_lem_21001 o) (aux_lem_10535 o) (aux_lem_24715 o) (aux_lem_29894 o) (aux_lem_5283 o) (aux_lem_9656 o) (aux_lem_21355 o) (aux_lem_7553 o)
theorem aux_lem_21660 (o : AuxNs372) : aux_sym_6671.aux_sym_10665.AuxNs317.auxDef_7998 :=
  aux_sym_6671.aux_sym_10665.Y.aux_lem_19650 (aux_lem_30037 o)
theorem aux_lem_20083 (o : AuxNs372) : aux_sym_6671.aux_sym_10665.auxDef_3731 :=
  aux_sym_6671.aux_sym_10665.AuxNs317.aux_sym_7976 (aux_lem_26296 o) (aux_lem_21482 o) (aux_lem_18328 o) (aux_lem_6774 o)
theorem aux_lem_13992 (o : AuxNs372) : aux_sym_6671.aux_sym_10665.AuxNs317.mvpolyLinIndepComplexDef :=
  aux_sym_6671.aux_sym_10665.AuxNs317.aux_lem_11146 (aux_lem_26296 o) (aux_lem_6774 o) (aux_lem_20083 o)
theorem aux_lem_25089 (o : AuxNs372) : aux_sym_6671.aux_sym_10665.AuxNs317.mvpolyLinIndepComplexDef_2 :=
  aux_sym_6671.aux_sym_10665.AuxNs317.aux_lem_29121 (aux_lem_28377 o) (aux_lem_24715 o) (aux_lem_5194 o) (aux_lem_27324 o) (aux_lem_20021 o) (aux_lem_21662 o) (aux_lem_21355 o) (aux_lem_6385 o) (aux_lem_28376 o) (aux_lem_18059 o) (aux_lem_16780 o) (aux_lem_21660 o) (aux_lem_13992 o)
theorem aux_lem_27751 (o : AuxNs372) : aux_sym_6671.auxDef_369 :=
  aux_sym_6671.aux_sym_10665.AuxNs317.aux_sym_363 (aux_lem_25089 o)
theorem aux_lem_16986 (o : AuxNs372) : aux_sym_6671.AuxStruct23.auxDef_12220 :=
  (aux_lem_16419 o (aux_lem_18369 o) (aux_lem_7713 o) (aux_lem_13765 o) (aux_lem_29956 o) (aux_lem_28573 o) (aux_lem_24715 o) (aux_lem_5194 o) (aux_lem_29894 o) (aux_lem_25444 o) (aux_lem_25270 o) (aux_lem_14610 o) (aux_lem_16239 o) (aux_lem_20745 o) (aux_lem_24004 o) (aux_lem_20886 o)).1 (aux_lem_27751 o)
theorem aux_lem_18581 (o : AuxNs372) : aux_sym_6671.G.auxDef_12822 :=
  aux_sym_6671.AuxStruct23.aux_sym_249 (aux_lem_18369 o) (aux_lem_13765 o) (aux_lem_23700 o) (aux_lem_30160 o) (aux_lem_29956 o) (aux_lem_28573 o) (aux_lem_9878 o) (aux_lem_24715 o) (aux_lem_7468 o) (aux_lem_29894 o) (aux_lem_28796 o) (aux_lem_3175 o) (aux_lem_14610 o) (aux_lem_16239 o) (aux_lem_20745 o) (aux_lem_24004 o) (aux_lem_20886 o) (fun _ => (aux_lem_16986 o))
theorem aux_lem_23858 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.aux_sym_10678 :=
  aux_sym_9078.aux_sym_5475.aux_lem_28231
theorem aux_lem_23241 (_o : AuxNs372) : aux_sym_9078.aux_sym_2976 :=
  aux_sym_9078.AuxNs2023.aux_lem_17674
theorem aux_lem_27869 (o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_12013 :=
  aux_sym_6671.aux_sym_298.aux_lem_13422 (aux_lem_23858 o) (aux_lem_23241 o)
theorem aux_lem_15604 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_12466 :=
  aux_sym_6671.aux_sym_298.aux_lem_12778
theorem aux_lem_1800 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.auxDef_1159 :=
  aux_sym_9078.aux_sym_5475.aux_lem_1460
theorem aux_lem_12559 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.complexAnalyticDerivDef_5 :=
  aux_sym_9078.aux_sym_5475.aux_lem_15424
theorem aux_lem_2572 (o : AuxNs372) : aux_sym_9078.aux_sym_5475.mvpolyPolyComplexDef_6 :=
  aux_lem_1800 o (aux_lem_12559 o)
theorem aux_lem_28483 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.auxDef_11126 :=
  aux_sym_9078.aux_sym_5475.aux_lem_32061
theorem aux_lem_24021 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.aux_sym_3759 :=
  aux_sym_9078.aux_sym_5475.R.aux_lem_28841
theorem aux_lem_15385 (o : AuxNs372) : aux_sym_9078.aux_sym_5475.mvpolyPolyComplexDef_13 :=
  aux_lem_28483 o (aux_lem_24021 o)
theorem aux_lem_14035 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.complexFinsetDef_20 :=
  aux_sym_9078.aux_sym_5475.aux_lem_10281
theorem aux_lem_21231 (o : AuxNs372) : aux_sym_6671.aux_sym_298.aux_sym_5841 :=
  aux_lem_15604 o (aux_lem_23858 o) (aux_lem_2572 o) (aux_lem_15385 o) (aux_lem_14035 o)
theorem aux_lem_26668 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_10598 :=
  aux_sym_6671.aux_sym_298.aux_lem_23976
theorem aux_lem_10449 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.AuxNs195 :=
  aux_sym_9078.aux_sym_5475.aux_lem_7285
theorem aux_lem_19653 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.mvpolyPolyComplexDef_3 :=
  aux_sym_9078.aux_sym_5475.aux_lem_14438
theorem aux_lem_14479 (o : AuxNs372) : aux_sym_6671.aux_sym_298.complexDef_286 :=
  aux_lem_26668 o (aux_lem_10449 o) (aux_lem_23858 o) (aux_lem_19653 o)
theorem aux_lem_7438 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_11691 :=
  aux_sym_6671.aux_sym_298.aux_lem_9021
theorem aux_lem_1747 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.aux_sym_4540 :=
  aux_sym_9078.aux_sym_5475.aux_lem_19748
theorem aux_lem_30058 (o : AuxNs372) : aux_sym_6671.aux_sym_298.complexDef_340 :=
  aux_lem_7438 o (aux_lem_1747 o) (aux_lem_12559 o)
theorem aux_lem_18821 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_2713 :=
  aux_sym_6671.aux_sym_298.aux_lem_30624
theorem aux_lem_16144 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.AuxNs335 :=
  aux_sym_6671.aux_sym_298.aux_lem_8134
theorem aux_lem_22391 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.aux_decl_742 :=
  aux_sym_6671.aux_sym_298.aux_lem_30511
theorem aux_lem_10776 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.complexAnalyticDef_5 :=
  aux_sym_6671.aux_sym_298.aux_sym_4079
theorem aux_lem_8810 (o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_11752 :=
  aux_lem_22391 o (aux_lem_10776 o)
theorem aux_lem_15913 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_3551 :=
  aux_sym_6671.aux_sym_298.aux_lem_31029
theorem aux_lem_29974 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.auxDef_7376 :=
  aux_sym_9078.aux_sym_5475.aux_lem_14707
theorem aux_lem_27760 (o : AuxNs372) : aux_sym_9078.aux_sym_5475.aux_sym_7669 :=
  aux_lem_29974 o (aux_lem_24021 o) (aux_lem_19653 o)
theorem aux_lem_12783 (o : AuxNs372) : aux_sym_6671.aux_sym_298.complexDerivDef_4 :=
  aux_lem_15913 o (aux_lem_24021 o) (aux_lem_23858 o) (aux_lem_2572 o) (aux_lem_15385 o) (aux_lem_27760 o)
theorem aux_lem_1478 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.aux_sym_10289 :=
  aux_sym_6671.aux_sym_298.aux_lem_13288
theorem aux_lem_672 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.auxDef_4003 :=
  aux_sym_9078.aux_sym_5475.aux_lem_26989
theorem aux_lem_22083 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.auxDef_10136 :=
  aux_sym_9078.aux_sym_5475.aux_lem_9571
theorem aux_lem_7725 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.aux_sym_9513 :=
  aux_sym_9078.aux_sym_5475.aux_lem_31045
theorem aux_lem_4338 (o : AuxNs372) : aux_sym_9078.aux_sym_5475.complexDef_319 :=
  aux_lem_22083 o (aux_lem_1747 o) (aux_lem_7725 o)
theorem aux_lem_31561 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.auxDef_6786 :=
  aux_sym_9078.aux_sym_5475.aux_lem_28168
theorem aux_lem_23098 (o : AuxNs372) : aux_sym_9078.aux_sym_5475.complexDef_247 :=
  aux_lem_31561 o (aux_lem_1747 o) (aux_lem_24021 o) (aux_lem_23858 o)
theorem aux_lem_18709 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.auxDef_3382 :=
  aux_sym_9078.aux_sym_5475.aux_lem_18601
theorem aux_lem_23185 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.aux_sym_9577 :=
  aux_sym_9078.aux_sym_5475.aux_lem_18587
theorem aux_lem_8580 (o : AuxNs372) : aux_sym_9078.aux_sym_5475.complexDef_580 :=
  aux_lem_18709 o (aux_lem_23185 o)
theorem aux_lem_30527 (o : AuxNs372) : aux_sym_9078.aux_sym_5475.aux_sym_10729 :=
  aux_lem_672 o (aux_lem_24021 o) (aux_lem_23858 o) (aux_lem_4338 o) (aux_lem_23098 o) (aux_lem_8580 o)
theorem aux_lem_26635 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.auxDef_11329 :=
  aux_sym_9078.aux_sym_5475.aux_lem_15076
theorem aux_lem_15046 (o : AuxNs372) : aux_sym_9078.aux_sym_5475.aux_sym_7296 :=
  aux_lem_26635 o (aux_lem_1747 o) (aux_lem_7725 o) (aux_lem_23185 o) (aux_lem_4338 o)
theorem aux_lem_2209 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_10916 :=
  aux_sym_6671.aux_sym_298.aux_lem_25446
theorem aux_lem_24032 (o : AuxNs372) : aux_sym_6671.aux_sym_298.complexDef_538 :=
  aux_lem_2209 o (aux_lem_1747 o)
theorem aux_lem_11048 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.complexSumDef_40 :=
  aux_sym_6671.aux_sym_298.aux_lem_21373
theorem aux_lem_31060 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.aux_decl_861 :=
  aux_sym_6671.aux_sym_298.aux_lem_14441
theorem aux_lem_31191 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_9425 :=
  aux_sym_6671.aux_sym_298.H.aux_lem_29322
theorem aux_lem_18126 (o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_14008 :=
  aux_lem_31191 o (aux_lem_10776 o)
theorem aux_lem_17744 (o : AuxNs372) : aux_sym_6671.aux_sym_298.AuxNs475 :=
  aux_lem_31060 o (aux_lem_1747 o) (aux_lem_18126 o)
theorem aux_lem_17939 (o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_11668 :=
  aux_lem_18821 o (aux_lem_16144 o) (aux_lem_8810 o) (aux_lem_12783 o) (aux_lem_1478 o) (aux_lem_30527 o) (aux_lem_15046 o) (aux_lem_24032 o) (aux_lem_11048 o) (aux_lem_17744 o)
theorem aux_lem_31280 (o : AuxNs372) : aux_sym_6671.F.AuxNs5713 :=
  aux_sym_6671.L.aux_lem_26434 (aux_lem_9878 o) (aux_lem_6423 o) (aux_lem_5194 o) (aux_lem_7468 o)
theorem aux_lem_7440 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_1393 :=
  aux_sym_6671.aux_sym_298.aux_sym_1932
theorem aux_lem_13756 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_10667 :=
  aux_sym_6671.aux_sym_298.aux_sym_110
theorem aux_lem_25293 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.aux_decl_687 :=
  aux_sym_9078.aux_sym_5475.aux_lem_31613
theorem aux_lem_16253 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.matrixTraceDef_5 :=
  aux_sym_9078.aux_sym_5475.aux_lem_16220
theorem aux_lem_28848 (o : AuxNs372) : aux_sym_9078.aux_sym_5475.AuxNs249 :=
  aux_lem_25293 o (aux_lem_1747 o) (aux_lem_7725 o) (aux_lem_16253 o)
theorem aux_lem_13419 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.auxDef_14145 :=
  aux_sym_9078.aux_sym_5475.aux_lem_29597
theorem aux_lem_12109 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_2598 :=
  aux_sym_6671.aux_sym_298.P.aux_sym_7886
theorem aux_lem_32955 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.aux_decl_746 :=
  aux_sym_6671.aux_sym_298.H.aux_lem_19551
theorem aux_lem_17780 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.mvpolyComplexEvalDef_10 :=
  aux_sym_9078.aux_sym_5475.aux_lem_17883
theorem aux_lem_12903 (o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_1825 :=
  aux_lem_32955 o (aux_lem_17780 o)
theorem aux_lem_31285 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.auxDef_4345 :=
  aux_sym_9078.aux_sym_5475.aux_lem_30427
theorem aux_lem_21435 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.normDef_35 :=
  aux_sym_9078.aux_sym_5475.aux_lem_13903
theorem aux_lem_26853 (o : AuxNs372) : aux_sym_9078.aux_sym_5475.AuxNs452 :=
  aux_lem_31285 o (aux_lem_21435 o)
theorem aux_lem_17086 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_633 :=
  aux_sym_6671.aux_sym_298.P.aux_lem_11821
theorem aux_lem_13252 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_9765 :=
  aux_sym_6671.aux_sym_298.H.aux_lem_27338
theorem aux_lem_23523 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_10046 :=
  aux_sym_6671.aux_sym_298.H.aux_lem_19336
theorem aux_lem_1316 (o : AuxNs372) : aux_sym_6671.aux_sym_298.mvpolySubgroupComplexDef_12 :=
  aux_lem_23523 o (aux_lem_10776 o)
theorem aux_lem_23557 (o : AuxNs372) : aux_sym_6671.aux_sym_298.mvpolySubgroupComplexDef_14 :=
  aux_lem_13252 o (aux_lem_10776 o) (aux_lem_1316 o)
theorem aux_lem_5359 (o : AuxNs372) : aux_sym_6671.aux_sym_298.mvpolySubgroupComplexDef_21 :=
  aux_lem_17086 o (aux_lem_10776 o) (aux_lem_23557 o)
theorem aux_lem_23478 (o : AuxNs372) : aux_sym_6671.aux_sym_298.mvpolySubgroupComplexDef_22 :=
  aux_lem_12109 o (aux_lem_12903 o) (aux_lem_18126 o) (aux_lem_26853 o) (aux_lem_5359 o)
theorem aux_lem_8832 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_2349 :=
  aux_sym_6671.aux_sym_298.aux_lem_15171
theorem aux_lem_28485 (o : AuxNs372) : aux_sym_6671.aux_sym_298.aux_sym_10454 :=
  aux_lem_8832 o (aux_lem_18126 o)
theorem aux_lem_23415 (o : AuxNs372) : aux_sym_6671.aux_sym_298.aux_sym_4376 :=
  aux_lem_13756 o (aux_lem_1747 o) (aux_lem_28848 o) (aux_lem_13419 o) (aux_lem_23478 o) (aux_lem_28485 o)
theorem aux_lem_23221 (o : AuxNs372) : aux_sym_6671.aux_sym_298.mvpolyComplexFinsetDef_11 :=
  aux_lem_7440 o (aux_lem_1747 o) (aux_lem_7725 o) (aux_lem_23415 o)
theorem aux_lem_16129 (o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_731 :=
  aux_sym_6671.aux_sym_298.MatrixSubmoduleNs8.aux_sym_1338 (aux_lem_1747 o)
theorem aux_lem_28299 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.complexDerivNormDef_19 :=
  aux_sym_9078.aux_sym_5475.aux_lem_10218
theorem aux_lem_31240 (o : AuxNs372) : aux_sym_6671.aux_sym_10665.complexNormDef_28 :=
  aux_sym_6671.aux_sym_298.aux_sym_3719.aux_sym_5608 (aux_lem_9878 o) (aux_lem_6423 o) (aux_lem_7165 o) (aux_lem_28299 o)
theorem aux_lem_2169 (o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_6274 :=
  aux_lem_16129 o (aux_lem_31240 o)
theorem aux_lem_22389 (o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_11167 :=
  aux_sym_6671.aux_sym_298.aux_sym_176 (aux_lem_24715 o) (aux_lem_31280 o) (aux_lem_23221 o) (aux_lem_2169 o)
theorem aux_lem_26168 (o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_6280 :=
  aux_sym_6671.aux_sym_298.top (aux_lem_31280 o) (aux_lem_9878 o) (aux_lem_6423 o)
theorem aux_lem_25621 (o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_879 :=
  aux_sym_6671.aux_sym_298.MatrixSubmoduleNs8.aux_sym_10594 (aux_lem_27324 o)
theorem aux_lem_12084 (o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_9827 :=
  aux_sym_6671.aux_sym_298.aux_lem_286 (aux_lem_9878 o)
theorem aux_lem_10435 (_o : AuxNs372) : aux_sym_2832.aux_sym_5475.convexComplexDef :=
  aux_sym_2832.aux_sym_5475.P.aux_sym_7554
theorem aux_lem_3841 (_o : AuxNs372) : aux_sym_2832.aux_sym_5475.mvpolyIdealComplexDef_47 :=
  aux_sym_2832.aux_sym_5475.aux_lem_31745
theorem aux_lem_7797 (o : AuxNs372) : aux_sym_6671.aux_sym_298.aux_sym_9017 :=
  aux_lem_12084 o (aux_lem_10435 o) (aux_lem_3841 o) (aux_lem_20021 o)
theorem aux_lem_19344 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_6891 :=
  aux_sym_6671.aux_sym_298.aux_sym_64
theorem aux_lem_792 (o : AuxNs372) : aux_sym_6671.aux_sym_10665.complexDef_430 :=
  aux_sym_6671.aux_sym_10665.P.aux_lem_7180 (aux_lem_9656 o) (aux_lem_28377 o) (aux_lem_10535 o) (aux_lem_9878 o) (aux_lem_27324 o) (aux_lem_24715 o)
theorem aux_lem_23802 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.aux_sym_5369 :=
  aux_sym_9078.aux_sym_5475.aux_lem_5105
theorem aux_lem_21131 (_o : AuxNs372) : aux_sym_9078.aux_sym_5475.aux_sym_4354 :=
  aux_sym_9078.aux_sym_5475.R.aux_lem_18222
theorem aux_lem_31099 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_2884 :=
  aux_sym_6671.aux_sym_298.aux_lem_32883
theorem aux_lem_13297 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_527 :=
  aux_sym_6671.aux_sym_298.aux_lem_22425
theorem aux_lem_8946 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_3502 :=
  aux_sym_6671.aux_sym_298.aux_lem_33077
theorem aux_lem_19900 (o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_13623 :=
  aux_lem_8946 o (aux_lem_10449 o) (aux_lem_12559 o)
theorem aux_lem_9519 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.mvpolyComplexEventuallyDef_6 :=
  aux_sym_6671.aux_sym_298.aux_lem_5071
theorem aux_lem_13185 (o : AuxNs372) : aux_sym_6671.aux_sym_298.mvpolyComplexDistDef_2 :=
  aux_lem_13297 o (aux_lem_19900 o) (aux_lem_9519 o)
theorem aux_lem_7431 (o : AuxNs372) : aux_sym_6671.aux_sym_298.aux_sym_10335 :=
  aux_lem_31099 o (aux_lem_17780 o) (aux_lem_13185 o)
theorem aux_lem_4953 (o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_11638 :=
  aux_sym_6671.aux_sym_298.aux_sym_9447 (aux_lem_14035 o) (aux_lem_19653 o) (aux_lem_23802 o) (aux_lem_21131 o) (aux_lem_7431 o)
theorem aux_lem_22070 (o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_13077 :=
  aux_lem_19344 o (aux_lem_1747 o) (aux_lem_7725 o) (aux_lem_24021 o) (aux_lem_28377 o) (aux_lem_10535 o) (aux_lem_792 o) (aux_lem_20021 o) (aux_lem_21662 o) (aux_lem_4953 o)
theorem aux_lem_13477 (o : AuxNs372) : aux_sym_6671.aux_sym_5475 :=
  aux_lem_27869 o (aux_lem_27324 o) (aux_lem_21231 o) (aux_lem_14479 o) (aux_lem_30058 o) (aux_lem_17939 o) (aux_lem_22389 o) (aux_lem_26168 o) (aux_lem_25621 o) (aux_lem_7797 o) (aux_lem_22070 o)
theorem aux_lem_14567 (o : AuxNs372) : aux_sym_6671.G.complexDistDef :=
  aux_sym_6671.aux_sym_779.aux_sym_866 (aux_lem_23241 o) (aux_lem_28377 o) (aux_lem_10535 o)
theorem aux_lem_18790 (o : AuxNs372) : aux_sym_6671.G.iUnionDef_9 :=
  aux_sym_6671.aux_sym_122.aux_sym_8219 (aux_lem_28573 o) (aux_lem_24715 o) (aux_lem_7468 o) (aux_lem_29894 o) (aux_lem_25444 o)
theorem aux_lem_3119 (o : AuxNs372) : aux_sym_6671.G.auxDef_11621 :=
  aux_sym_6671.G.aux_sym_3431 (aux_lem_23700 o) (aux_lem_30160 o) (aux_lem_29956 o) (aux_lem_18369 o) (aux_lem_23241 o)
theorem aux_lem_29203 (_o : AuxNs372) : aux_sym_6671.G.auxDef_1199 :=
  aux_sym_6671.G.aux_sym_11031
theorem aux_lem_1098 (_o : AuxNs372) : aux_sym_6671.G.complexAnalyticDerivDef :=
  aux_sym_6671.G.ComplexDerivNs8.aux_sym_1089
theorem aux_lem_18643 (o : AuxNs372) : aux_sym_6671.G.aux_sym_4804 :=
  aux_sym_6671.G.IntermediateFieldMvpolyNs39.aux_decl_204 (aux_lem_23700 o) (aux_sym_7851 o)
theorem aux_lem_9431 (o : AuxNs372) : aux_sym_6671.G.auxDef_10212 :=
  aux_lem_29203 o (aux_sym_1890 o) (aux_lem_1098 o) (aux_lem_18643 o)
theorem aux_lem_10710 (o : AuxNs372) : aux_sym_6671.G.AuxNs2885 :=
  aux_sym_6671.G.aux_sym_7426 (aux_lem_28377 o) (aux_lem_10535 o) (aux_lem_792 o) (aux_lem_20021 o) (aux_lem_21662 o)
theorem aux_lem_16575 (o : AuxNs372) : aux_sym_6671.G.auxDef_4329 :=
  aux_sym_6671.aux_sym_298.aux_decl_349 (aux_lem_23700 o) (aux_lem_30160 o) (aux_lem_29956 o) (aux_lem_19653 o) (aux_lem_23802 o) (aux_lem_21131 o) (aux_lem_7431 o) (aux_lem_3841 o) (aux_lem_27324 o) (aux_lem_7797 o)
theorem aux_lem_645 (o : AuxNs372) : aux_sym_6671.G.complexAnalyticDef_7 :=
  aux_sym_6671.aux_sym_779.aux_sym_3953 (aux_lem_5194 o) (aux_lem_28377 o) (aux_lem_10535 o) (aux_lem_26233 o)
theorem aux_lem_22913 (o : AuxNs372) : aux_sym_6671.G.auxDef_3761 :=
  aux_sym_6671.G.AuxNs3346.rel (aux_lem_28377 o) (aux_lem_9656 o) (aux_lem_24715 o) (aux_lem_27751 o) (aux_lem_25444 o)
theorem aux_lem_3873 (o : AuxNs372) : aux_sym_6671.G.auxDef_11478 :=
  aux_lem_3119 o (aux_lem_9431 o) (aux_lem_27324 o) (aux_lem_10710 o) (aux_lem_16575 o) (aux_lem_645 o) (aux_lem_14567 o) (aux_lem_22913 o) (aux_lem_18790 o) (aux_lem_13477 o) (aux_lem_25444 o) (aux_lem_24715 o) (aux_lem_29894 o)
theorem aux_lem_6607 (o : AuxNs372) : aux_sym_6671.aux_decl_398 :=
  aux_lem_18581 o (aux_lem_27751 o) (aux_lem_13477 o) (aux_lem_25444 o) (aux_lem_25270 o) (aux_lem_14567 o) (aux_lem_18790 o) (aux_lem_3873 o)
theorem aux_lem_11545 (o : AuxNs372) : aux_sym_6671.aux_sym_220 :=
  (aux_lem_16419 o (aux_lem_18369 o) (aux_lem_7713 o) (aux_lem_13765 o) (aux_lem_29956 o) (aux_lem_28573 o) (aux_lem_24715 o) (aux_lem_5194 o) (aux_lem_29894 o) (aux_lem_25444 o) (aux_lem_25270 o) (aux_lem_14610 o) (aux_lem_16239 o) (aux_lem_20745 o) (aux_lem_24004 o) (aux_lem_20886 o)).2
theorem aux_lem_27947 (o : AuxNs372) : aux_sym_6671.F.AuxNs5361 :=
  aux_sym_6671.L.aux_lem_23536 (aux_lem_9878 o) (aux_lem_6423 o) (aux_lem_5194 o)
theorem aux_lem_26857 (o : AuxNs372) : aux_sym_6671.auxDef_2420 :=
  aux_sym_6671.aux_sym_10665.B.aux_sym_807 (aux_lem_22210 o)
theorem aux_lem_15207 (_o : AuxNs372) : aux_sym_6671.N.aux_decl_763 :=
  aux_sym_6671.N.AuxNs1064.aux_decl_297
theorem aux_lem_19576 (_o : AuxNs372) : aux_sym_9078.AuxNs20.mvpolyComplexAnalyticDef_3 :=
  aux_sym_9078.AuxNs20.aux_lem_24814
theorem aux_lem_25907 (_o : AuxNs372) : aux_sym_6671.N.auxDef_4643 :=
  aux_sym_6671.N.MatrixTraceNs9.slice
theorem aux_lem_14719 (o : AuxNs372) : aux_sym_6671.N.complexDef_172 :=
  aux_lem_25907 o (aux_lem_28377 o) (aux_lem_10535 o) (aux_lem_26233 o)
theorem aux_lem_11364 (_o : AuxNs372) : aux_sym_6671.N.aux_sym_10117 :=
  aux_sym_6671.N.MatrixComplexNs4.aux_sym_2926
theorem aux_lem_25946 (_o : AuxNs372) : aux_sym_6671.N.auxDef_4130 :=
  aux_sym_6671.N.MatrixComplexNs4.aux_sym_5452
theorem aux_lem_6157 (o : AuxNs372) : aux_sym_6671.auxDef_12337 :=
  aux_lem_15207 o (aux_lem_19576 o) (aux_lem_29956 o) (aux_lem_10535 o) (aux_lem_26233 o) (aux_lem_14719 o) (aux_lem_11364 o) (aux_lem_25946 o)
theorem aux_lem_20645 (o : AuxNs372) : aux_sym_6671.F.auxDef_4846 :=
  aux_sym_6671.aux_sym_122.aux_sym_4850 (aux_lem_24715 o) (aux_lem_5194 o) (aux_lem_7468 o) (aux_lem_29894 o) (aux_lem_25444 o)
theorem aux_lem_11753 (_o : AuxNs372) : aux_sym_9078.auxDef_6107 :=
  aux_sym_9078.AuxNs2023.aux_lem_2770
theorem aux_lem_1030 (o : AuxNs372) : aux_sym_9078.aux_sym_5722 :=
  aux_sym_9078.AuxNs2023.aux_lem_13085 (aux_lem_11753 o) (aux_lem_23241 o)
theorem aux_lem_1500 (o : AuxNs372) : aux_sym_6671.F.AuxNs475 :=
  aux_sym_6671.aux_sym_8411.aux_decl_162 (aux_lem_1030 o) (aux_lem_5194 o) (aux_lem_7468 o) (aux_lem_28377 o) (aux_lem_10535 o)
theorem aux_lem_1166 (o : AuxNs372) : aux_sym_6671.F.aux_sym_1183 :=
  aux_sym_6671.aux_sym_8411.aux_decl_177 (aux_lem_5194 o) (aux_lem_27947 o) (aux_lem_28377 o) (aux_lem_10535 o) (aux_lem_25444 o) (aux_lem_13477 o) (aux_lem_23700 o) (aux_lem_30160 o) (aux_lem_29956 o) (aux_lem_18369 o) (aux_lem_20645 o) (aux_lem_1500 o)
theorem aux_lem_4377 (o : AuxNs372) : aux_sym_6671.auxDef_13518 :=
  aux_sym_6671.aux_sym_8411.aux_lem_11945 (aux_lem_5194 o) (aux_lem_7468 o) (aux_lem_27947 o) (aux_lem_25444 o) (aux_lem_21001 o) (aux_lem_26857 o) (aux_lem_1895 o) (aux_lem_6157 o) (aux_lem_20645 o) (aux_lem_1166 o)
theorem aux_lem_3921 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_8082 :=
  aux_sym_6671.aux_sym_298.aux_lem_8056
theorem aux_lem_32170 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_2747 :=
  aux_sym_6671.aux_sym_298.aux_lem_8750
theorem aux_lem_23532 (o : AuxNs372) : aux_sym_6671.aux_sym_298.mvpolySubgroupComplexDef_6 :=
  aux_lem_32170 o (aux_lem_18126 o)
theorem aux_lem_24187 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_9882 :=
  aux_sym_6671.aux_sym_298.aux_lem_19376
theorem aux_lem_18965 (_o : AuxNs372) : aux_sym_6671.aux_sym_298.auxDef_7386 :=
  aux_sym_6671.aux_sym_298.aux_lem_31080
theorem aux_lem_28395 (o : AuxNs372) : aux_sym_6671.aux_sym_298.aux_sym_4995 :=
  aux_lem_18965 o (aux_lem_26296 o) (aux_lem_21131 o)
theorem aux_lem_20490 (o : AuxNs372) : aux_sym_6671.aux_sym_298.mvpolyIdealSubgroupDef :=
  aux_lem_24187 o (aux_lem_14035 o) (aux_lem_19653 o) (aux_lem_16144 o) (aux_lem_8810 o) (aux_lem_18126 o) (aux_lem_23802 o) (aux_lem_7431 o) (aux_lem_28395 o)
theorem aux_lem_31575 (o : AuxNs372) : aux_sym_6671.aux_sym_122 :=
  aux_lem_3921 o (aux_lem_27324 o) (aux_lem_20021 o) (aux_lem_3841 o) (aux_lem_23532 o) (aux_lem_20490 o) (aux_lem_22389 o) (aux_lem_7797 o)
theorem aux_lem_26982 (o : AuxNs372) : AuxNs6549.AuxNs4553 :=
  ⟨(aux_lem_6607 o), (aux_lem_11545 o), (aux_lem_4377 o), (aux_lem_25444 o), (aux_lem_27751 o), (aux_lem_13477 o), (aux_lem_31575 o), (aux_lem_6157 o)⟩

theorem aux_lem_11809 : aux_sym_6671.aux_decl_398 := (aux_lem_26982 ⟨⟩).1
theorem both : AuxNs6549.AuxNs4553 := aux_lem_26982 ⟨⟩

end AuxNs5283
