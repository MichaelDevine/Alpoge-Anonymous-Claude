import Proofs.Matrix.MatrixTraceFilter
import Proofs.MvPolynomial.MvpolyComplex8
import Proofs.Matrix.MatrixSubmoduleLinearMap66
import Proofs.Matrix.MatrixDetTrace34
import Proofs.Matrix.MatrixTraceSubmoduleEq15
import Proofs.Matrix.MatrixTraceSubmoduleEqZero4
import Proofs.Matrix.MatrixTraceSubmodule6
import Proofs.MvPolynomial.MvpolyMatrixFinrankEqZero4
import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero17
import Proofs.Matrix.MatrixComplexEventuallyMem
import Proofs.Matrix.MatrixDetTrace30
import Proofs.Matrix.MatrixSubmoduleSubgroupExists
import Proofs.Matrix.MatrixDetLinearMapIff
import Proofs.Matrix.MatrixSubgroupComplexEq6
import Proofs.Matrix.MatrixSubgroupComplexLe2
import Proofs.Matrix.MatrixComplexAnalytic15
import Proofs.LinearMap.LinearMapRingHomSubringEq
import Proofs.MvPolynomial.MvpolyMatrixDetEqZero12
import Proofs.MvPolynomial.MvpolyMatrixDet229
import Proofs.MvPolynomial.MvpolyMatrixRingHomExists2
import Proofs.Matrix.MatrixTraceSubmodule33
import Proofs.MvPolynomial.MvpolyRingHomSubringEq
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLe11
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleIff6
import Proofs.MvPolynomial.MvpolyPolyMatrix221
import Proofs.MvPolynomial.MvpolyPolyMatrixEq97
import Proofs.MvPolynomial.MvpolyMatrixDet196
import Proofs.MvPolynomial.MvpolyMatrixDetEq66
import Proofs.MvPolynomial.MvpolyPolyMatrix207
import Proofs.Matrix.MatrixLinearMapRingHomEq13
import Proofs.Matrix.MatrixDetTraceEqZero7
import Proofs.MvPolynomial.MvpolyLinearMapComplexLe3
import Proofs.Polynomial.PolyMatrixIdeal3
import Proofs.MvPolynomial.MvpolyPolyRingHom84
import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleEq8
import Proofs.Matrix.MatrixDetTrace57
import Proofs.Matrix.MatrixDetRingHom50
set_option autoImplicit false
namespace aux_sym_6671.aux_sym_2962

theorem aux_lem_22366 (_ : aux_sym_9078.F.auxDef_11238) (_ : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (_ : aux_sym_9078.F.aux_sym_918) (_ : aux_sym_9078.F.AuxNs249) (_ : aux_sym_9078.AuxNs238) (_ : aux_sym_9078.aux_sym_9301) (_ : aux_sym_9078.aux_sym_7618) (_ : Lie.aux_sym_8163) (_ : Lie.AuxNs2224)
    (_ : N.aux_sym_8136) (_ : N.auxDef_11238) (_ : N.auxDef_13518) (_ : F.aux_sym_3085) (_ : F.aux_sym_3740) (_ : F.AuxNs5713) (_ : F.auxDef_6035) (_ : F.aux_sym_2246) (_ : F.compactDef_3) (_ : aux_sym_10665.auxDef_10560) (_ : aux_sym_10665.subalgebraComplexDef_3)
    (_ : aux_sym_10665.complexDef_430) (_ : aux_sym_10665.AuxNs317.mvpolyLinIndepComplexDef_2) (_ : aux_sym_298.auxDef_11976) (_ : aux_sym_298.auxDef_229) (_ : AuxStruct23.auxDef_13616) (_ : AuxStruct23.auxDef_11677) (_ : AuxStruct23.auxDef_13554) (_ : auxDef_12687) (_ : auxDef_369) (_ : aux_sym_122)
    (_ : auxDef_9491) : auxDef_8715 ∧ auxDef_10698 := by
  have : auxDef_12860 := by apply aux_sym_6671.aux_sym_2962.AuxNs5166.pow <;> assumption
  have : auxDef_6945 := by apply aux_sym_6671.aux_sym_2962.MvpolyPolyNs12.aux_sym_3679 <;> assumption
  have : aux_sym_2288 := by apply aux_sym_6671.aux_sym_2962.MvpolyComplexNs13.aux_sym_151 <;> assumption
  have : subringComplexAnalyticDef := by apply aux_sym_6671.aux_sym_2962.LinearMapRingHomNs2.aux_lem_3332 <;> assumption
  have : auxDef_8225 := by apply aux_sym_6671.aux_sym_2962.aux_sym_8064.aux_sym_6532 <;> assumption
  have : auxDef_8715 := by apply aux_sym_6671.aux_sym_2962.Ab.aux_lem_16464 <;> assumption
  have : auxDef_4442 := by apply aux_sym_6671.aux_sym_2962.Ab.aux_sym_10829 <;> assumption
  have : complexDef_624 := by apply aux_sym_6671.aux_sym_2962.AuxNs2466.aux_sym_4658 <;> assumption
  have : aux_sym_7375 := by apply aux_sym_6671.aux_sym_2962.AuxNs2466.aux_sym_822 <;> assumption
  have : mvpolyTraceRingHomDef := by apply aux_sym_6671.aux_sym_2962.AuxNs2466.aux_lem_23632 <;> assumption
  have : aux_sym_6966 := by apply aux_sym_6671.aux_sym_2962.AuxNs4467.aux_sym_2 <;> assumption
  have : complexEventuallyNhdsDef_17 := by apply aux_sym_6671.aux_sym_2962.AuxNs4467.aux_sym_8116 <;> assumption
  have : auxDef_10392 := by apply aux_sym_6671.aux_sym_2962.AuxNs5499.aux_sym_35 <;> assumption
  have : AuxNs317 := by apply aux_sym_6671.aux_sym_2962.MatrixSubmoduleNs4.aux_lem_433 <;> assumption
  have : nhdsNormExpDef := by apply aux_sym_6671.aux_sym_2962.AuxNs5446.aux_lem_16455 <;> assumption
  have : matrixNhdsIUnionDef := by apply aux_sym_6671.aux_sym_2962.AuxNs2770.aux_lem_20918 <;> assumption
  have : matrixCompactNormDef := by apply aux_sym_6671.aux_sym_2962.AuxNs2770.aux_lem_21429 <;> assumption
  have : MatrixSubmoduleNs20.aux_sym_10117 := by apply aux_sym_6671.aux_sym_2962.MatrixSubmoduleNs20.aux_sym_2926 <;> assumption
  have : auxDef_4475 := by apply aux_sym_6671.aux_sym_2962.MatrixSubmoduleNs20.aux_lem_290 <;> assumption
  have : mvpolyPolyComplexDef_8 := by apply aux_sym_6671.aux_sym_2962.K.aux_sym_5442 <;> assumption
  have : auxDef_11178 := by apply aux_sym_6671.aux_sym_2962.S.aux_sym_376 <;> assumption
  have : aux_sym_7729 := by apply aux_sym_6671.aux_sym_2962.S.aux_lem_27366 <;> assumption
  have : auxDef_11151 := by apply aux_sym_6671.aux_sym_2962.aux_sym_8064.aux_lem_1013 <;> assumption
  have : aux_sym_10213 := by apply aux_sym_6671.aux_sym_2962.MatrixDetNs2.aux_sym_304 <;> assumption
  have : auxDef_11956 := by apply aux_sym_6671.aux_sym_2962.S.aux_sym_1704 <;> assumption
  have : auxDef_8522 := by apply aux_sym_6671.aux_sym_2962.S.aux_sym_36 <;> assumption
  have : auxDef_10752 := by apply aux_sym_6671.aux_sym_2962.Ab.aux_lem_16277 <;> assumption
  have : auxDef_10205 := by apply aux_sym_6671.aux_sym_2962.Ab.aux_lem_13823 <;> assumption
  have : auxDef_1899 := by apply aux_sym_6671.aux_sym_2962.S.lam <;> assumption
  have : complexEventuallyNhdsDef_30 := by apply aux_sym_6671.aux_sym_2962.MvpolyLinearMapNs2.aux_lem_32113 <;> assumption
  have : mvpolyFinrankComplexDef := by apply aux_sym_6671.aux_sym_2962.MvpolyLinearMapNs2.aux_decl_68 <;> assumption
  have : auxDef_9921 := by apply aux_sym_6671.aux_sym_2962.MatrixTraceNs.aux_sym_1587 <;> assumption
  have : algHomDef_153 := by apply aux_sym_6671.aux_sym_2962.AuxNs1657.aux_sym_3907 <;> assumption
  have : complexTendstoEventuallyDef := by apply aux_sym_6671.aux_sym_2962.MatrixTraceNs8.arg <;> assumption
  have : auxDef_6380 := by apply aux_sym_6671.aux_sym_2962.MvpolyPolyNs25.aux_sym_8424 <;> assumption
  have : eventuallyNhdsDef_8 := by apply aux_sym_6671.aux_sym_2962.MatrixRingHomNs6.aux_sym_6944 <;> assumption
  have : matrixIUnionDef := by apply aux_sym_6671.aux_sym_2962.AuxNs5424.aux_sym_8751 <;> assumption
  have : eventuallyDef_22 := by apply aux_sym_6671.aux_sym_2962.AuxNs5424.aux_sym_1440 <;> assumption
  have : AuxNs6120 := by apply aux_sym_6671.aux_sym_2962.K.aux_sym_2804 <;> assumption
  have : auxDef_8347 := by apply aux_sym_6671.aux_sym_2962.MvpolyMatrixNs20.aux_sym_4533 <;> assumption
  have : auxDef_14198 := by apply aux_sym_6671.aux_sym_2962.IntermediateFieldMvpolyNs60.aux_sym_175 <;> assumption
  have : ringHomComplexDef_53 := by apply aux_sym_6671.aux_sym_2962.MvpolyMatrixNs20.aux_sym_2903 <;> assumption
  have : auxDef_9343 := by apply aux_sym_6671.aux_sym_2962.AuxStruct292.aux_sym_7911 <;> assumption
  have : auxDef_11297 := by apply aux_sym_6671.aux_sym_2962.AuxStruct292.aux_sym_969 <;> assumption
  have : aux_sym_2206 := by apply aux_sym_6671.aux_sym_2962.AuxNs3862.aux_lem_23520 <;> assumption
  exact ⟨‹_›, by apply AuxNs5054.aux_lem_32441 <;> assumption⟩

theorem aux_lem_23974 (h : auxDef_8715 ∧ auxDef_10698) : auxDef_12067 ∧ Nonempty aux_sym_10109 :=
  ⟨AuxNs5054.aux_decl_273 h.1 h.2, ⟨⟨fun D => (AuxNs5054.aux_decl_273 h.1 h.2 D).some⟩⟩⟩

end aux_sym_6671.aux_sym_2962
