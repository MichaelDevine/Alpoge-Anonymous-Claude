import Proofs.General.AuxLemmas1641
import Proofs.General.AuxLemmas1451
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixMem3
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationLe17
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLt4
import Proofs.Matrix.MatrixDetFinrankDefs4
import Proofs.Matrix.MatrixTraceSubmodule28
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleNeZero4
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEq7
import Proofs.MvPolynomial.MvpolyRingHomSubfield3
import Proofs.General.AuxLemmas1619
import Proofs.Matrix.MatrixSubmoduleComplexMem
import Proofs.MvPolynomial.MvpolyMatrixFinrankIff4
import Proofs.MvPolynomial.MvpolyMatrixFinrank36
import Proofs.Finrank.FinrankComplexIUnionEq
import Proofs.MvPolynomial.MvpolyMatrixRingHomEq23
import Proofs.MvPolynomial.MvpolyMatrixFinrankSubset
import Proofs.Matrix.MatrixFinrankSubmoduleEq8
import Proofs.Matrix.MatrixLinearMapFilterMem
import Proofs.MvPolynomial.MvpolyMatrixDet248
import Proofs.MvPolynomial.MvpolySubfieldComplexIff
import Proofs.MvPolynomial.MvpolySubringSubfieldIff
import Proofs.MvPolynomial.MvpolyMatrixDetNeZero14
import Proofs.MvPolynomial.MvpolyMatrixSubfield7
import Proofs.Matrix.MatrixDetSubmodule69
import Proofs.MvPolynomial.MvpolyMatrixFinrankLe5
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq23
import Proofs.Matrix.MatrixSubmoduleLinearMapEq27
import Proofs.Matrix.MatrixSubgroupContinuousEq
import Proofs.Matrix.MatrixSubmoduleComplexLe2
import Proofs.MvPolynomial.MvpolyMatrixLinearMap27
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation43
import Proofs.MvPolynomial.MvpolyMatrixSubmodule66
import Proofs.NumberField.NumberFieldMvpolyPolyLt4
import Proofs.MvPolynomial.MvpolyMatrixFinrank34
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix21
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe22
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly148
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe65
import Proofs.Matrix.MatrixDetTraceEqZero10
import Proofs.Matrix.MatrixDetLinearMap24
import Proofs.Matrix.MatrixFinrankSubmoduleEqZero7
import Proofs.Matrix.MatrixSubmoduleComplexEqZero3
import Proofs.Matrix.MatrixDetSubmodule68
import Proofs.Matrix.MatrixDetFinrankEq24
import Proofs.General.AuxLemmas1528
import Proofs.General.AuxLemmas1610
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleNeZero8
import Proofs.Matrix.MatrixSubmoduleSubgroupMem2
import Proofs.Matrix.MatrixSubmoduleFinset5
import Proofs.MvPolynomial.MvpolyMatrixSubmodule52
import Proofs.Polynomial.PolyMatrixFinrankEq4
import Proofs.MvPolynomial.MvpolyMatrixFilter3

set_option autoImplicit false
set_option linter.unusedVariables false
namespace AuxNs1671.aux_sym_10509
open aux_sym_6671
structure aux_decl_1001 : Prop where
theorem aux_lem_3083 (n : aux_decl_1001) : auxDef_537 :=
  AuxNs1671.AuxStruct23.aux_lem_22570 aux_lem_4410
theorem aux_lem_24665 (n : aux_decl_1001) : auxDef_4049 :=
  AuxNs1671.D.aux_sym_3798 aux_lem_4410
theorem aux_lem_26218 (n : aux_decl_1001) : auxDef_6380 :=
  AuxNs1671.D.aux_sym_8424 aux_lem_4410 aux_lem_6225 aux_sym_6483 (aux_lem_24665 n)
theorem aux_lem_7589 (n : aux_decl_1001) : finrankDef_40 :=
  AuxNs1671.L.aux_sym_10099 aux_lem_4410 aux_lem_6225 (aux_lem_24665 n)
theorem aux_lem_6815 (n : aux_decl_1001) : auxDef_4306 :=
  AuxNs1671.M.aux_lem_8352 aux_lem_4410
theorem aux_lem_13683 (n : aux_decl_1001) : aux_decl_490 :=
  AuxNs1671.AuxNs2628.aux_lem_11204 aux_lem_4410 aux_lem_6225 (aux_lem_6815 n)
theorem aux_lem_7006 (n : aux_decl_1001) : convexMvpolyDetDef :=
  AuxNs1671.aux_sym_1764.aux_lem_26774 aux_lem_4410 aux_lem_6225 (aux_lem_24665 n)
theorem aux_lem_6032 (n : aux_decl_1001) : finrankSubfieldComplexDef :=
  AuxNs1671.M.aux_sym_7999 aux_lem_4410 aux_lem_6225
theorem aux_lem_7315 (n : aux_decl_1001) : compactDef_2 :=
  AuxNs1671.aux_sym_1764.aux_sym_5013 aux_lem_4410 aux_lem_6225 (aux_lem_26218 n)
theorem aux_lem_29223 (n : aux_decl_1001) : auxDef_7684 :=
  AuxNs1671.AuxNs693.aux_sym_6127 aux_lem_4410 aux_lem_6225 aux_sym_6483 (AuxNs3166.aux_lem_15575 ⟨⟩) (AuxNs3166.aux_lem_5190 ⟨⟩) (AuxNs3166.aux_lem_20992 ⟨⟩) (aux_sym_2281.AuxNs3645.aux_sym_7649 AuxNs4002.aux_sym_8060 AuxNs4002.aux_sym_1139)
theorem aux_lem_10894 (n : aux_decl_1001) : auxDef_9456 :=
  aux_sym_2832.aux_sym_9815.aux_lem_5752 aux_lem_4410
theorem aux_lem_2375 (n : aux_decl_1001) : subfieldComplexDef_13 :=
  AuxNs1671.AuxNs2628.aux_lem_31783 aux_lem_4410 aux_lem_6225 (aux_lem_24665 n) (aux_lem_7589 n) (aux_lem_7006 n) (aux_lem_6032 n) (aux_lem_29223 n) (aux_lem_10894 n)
theorem aux_lem_13943 (n : aux_decl_1001) : auxDef_11638 :=
  (aux_lem_13683 n) (aux_lem_26218 n) (aux_lem_7589 n) (aux_lem_7006 n) (aux_lem_6032 n) (aux_lem_7315 n) (aux_lem_2375 n)
theorem aux_lem_25373 (n : aux_decl_1001) : iUnionDef_5 :=
  AuxNs1671.AuxNs2628.aux_lem_24581 aux_lem_4410 aux_lem_6225 (aux_lem_26218 n) (aux_lem_7589 n) (aux_lem_6815 n) (aux_lem_13943 n)
theorem aux_lem_11215 (n : aux_decl_1001) : auxDef_6233 :=
  AuxNs1671.S.aux_lem_9840 aux_lem_4410 aux_sym_6483
theorem aux_lem_25454 (n : aux_decl_1001) : AuxNs3028 :=
  AuxNs1671.MatrixDetNs37.aux_lem_32795 aux_lem_4410 aux_lem_6225 (aux_lem_7589 n)
theorem aux_lem_14139 (n : aux_decl_1001) : auxDef_11238 :=
  AuxNs1671.S.aux_decl_416 
theorem aux_lem_18296 (n : aux_decl_1001) : auxDef_6503 :=
  AuxNs1671.S.AuxNs6655.aux_sym_3015 
theorem aux_lem_7151 (n : aux_decl_1001) : auxDef_8653 :=
  AuxNs1671.AuxNs30.aux_lem_17009 (AuxNs813.aux_lem_9656 ⟨⟩) (aux_lem_18296 n) (aux_lem_14139 n)
theorem aux_lem_1332 (n : aux_decl_1001) : auxDef_14198 :=
  AuxNs1671.aux_sym_7646.aux_sym_175 aux_lem_4410 aux_lem_6225
theorem aux_lem_1081 (n : aux_decl_1001) : auxDef_8021 :=
  AuxNs1671.aux_sym_2591.aux_sym_1796 (aux_lem_14139 n) aux_lem_4410 aux_lem_6225
theorem aux_lem_22045 (n : aux_decl_1001) : auxDef_4243 :=
  AuxNs1671.AuxNs5249.den aux_lem_4410 aux_lem_6225 (aux_lem_14139 n)
theorem aux_lem_11940 (n : aux_decl_1001) : auxDef_13417 :=
  AuxNs1671.AuxNs5249.aux_lem_16291 aux_lem_4410 aux_lem_6225 (aux_lem_14139 n)
theorem aux_lem_32099 (n : aux_decl_1001) : linearMapComplexNormDef :=
  AuxNs1671.AuxNs5249.aux_lem_32327 aux_lem_4410 (aux_lem_14139 n)
theorem aux_lem_28071 (n : aux_decl_1001) : auxDef_11117 :=
  AuxNs1671.aux_sym_1764.aux_lem_29871 aux_lem_4410 aux_lem_6225 (aux_lem_24665 n) (aux_lem_26218 n) (aux_lem_7315 n) (aux_lem_6815 n) (aux_lem_6032 n) (aux_lem_13943 n) (aux_lem_25454 n) (aux_lem_14139 n) (aux_lem_7151 n) (aux_lem_22045 n) (aux_lem_11940 n) (aux_lem_32099 n)
theorem aux_lem_19035 (n : aux_decl_1001) : auxDef_14252 :=
  AuxNs1671.Sc.aux_lem_27839 aux_lem_4410 aux_lem_6225 (aux_sym_1764.aux_sym_10669 aux_lem_4410) (aux_lem_24665 n) (aux_lem_26218 n) (aux_lem_7315 n) (aux_lem_6032 n) (aux_lem_13943 n) (aux_lem_14139 n) (aux_lem_1332 n) (aux_lem_22045 n) (aux_lem_11940 n) (aux_lem_32099 n) (aux_lem_7151 n) (aux_lem_11215 n) (aux_lem_25454 n)
theorem aux_lem_14243 (n : aux_decl_1001) : auxDef_14132 :=
  AuxNs1671.AuxNs6376.aux_lem_19881 aux_lem_4410 aux_lem_6225
theorem aux_lem_25669 (n : aux_decl_1001) : auxDef_3978 :=
  AuxNs1671.D.aux_sym_5138 aux_lem_4410 aux_lem_6225 aux_sym_6483
theorem aux_lem_5294 (n : aux_decl_1001) : complexEventuallyNhdsDef_6 :=
  AuxNs1671.aux_sym_1764.aux_lem_30089 aux_lem_4410 aux_lem_6225 (aux_lem_24665 n)
theorem aux_lem_24753 (n : aux_decl_1001) : auxDef_13348 :=
  AuxNs1671.L.aux_lem_13414 aux_lem_4410 aux_lem_6225
theorem aux_lem_21276 (n : aux_decl_1001) : auxDef_12661 :=
  AuxNs1671.AuxNs2628.aux_lem_11787 aux_lem_4410 aux_lem_6225 (aux_lem_24665 n)
theorem aux_lem_3631 (n : aux_decl_1001) : auxDef_11857 :=
  AuxNs1671.AuxNs6376.aux_sym_7193 aux_lem_4410 aux_lem_6225 aux_sym_6483
theorem aux_lem_30462 (n : aux_decl_1001) : ∀ S, ringHomComplexDef_7 S :=
  fun S => AuxNs1671.AuxNs6376.aux_lem_15235 aux_lem_4410 aux_sym_6483 S
theorem aux_lem_10959 (n : aux_decl_1001) : ∀ S, schemeDef_63 S :=
  fun S => (aux_lem_14243 n) aux_sym_6483.conj (aux_lem_26218 n) (aux_lem_25669 n) (aux_lem_7589 n) (aux_lem_7006 n) (aux_lem_5294 n) (aux_lem_24753 n) (aux_lem_6815 n) (aux_lem_6032 n) (aux_lem_13943 n) (aux_lem_21276 n) (aux_lem_3631 n) S ((aux_lem_30462 n) S)
theorem aux_lem_19112 (n : aux_decl_1001) : auxDef_4615 :=
  (aux_lem_3083 n) aux_lem_6225.base (aux_lem_26218 n) (aux_lem_7589 n) (aux_lem_25373 n) (aux_lem_11215 n) (aux_lem_25454 n) (aux_lem_14139 n) (aux_lem_7151 n) (aux_lem_1332 n) (aux_lem_1081 n) (aux_lem_28071 n) (aux_lem_19035 n) (aux_lem_10959 n)
theorem aux_lem_9897 (n : aux_decl_1001) : auxDef_7889 :=
  AuxNs1671.aux_lem_17013 
theorem aux_lem_22156 (n : aux_decl_1001) : auxDef_11668 :=
  AuxNs1671.aux_sym_216 aux_lem_4410.G aux_lem_4410.k
theorem aux_lem_1713 (n : aux_decl_1001) : auxDef_2580 :=
  AuxNs1671.aux_sym_3374 aux_lem_4410.G aux_lem_4410.k
theorem aux_lem_25280 (n : aux_decl_1001) : auxDef_7260 :=
  AuxNs1671.aux_lem_4642 aux_lem_4410 (AuxNs813.aux_lem_24715 ⟨⟩)
theorem aux_lem_21762 (n : aux_decl_1001) : finrankDef_73 :=
  AuxNs1671.L.aux_lem_1214 aux_lem_4410 aux_lem_6225 (aux_lem_24665 n)
theorem aux_lem_14120 (n : aux_decl_1001) : auxDef_11621 :=
  AuxNs1671.aux_lem_8878 aux_lem_4410 aux_lem_6225 (aux_lem_24665 n) (aux_lem_7006 n) (aux_lem_6815 n)
theorem aux_lem_13503 (n : aux_decl_1001) : aux_sym_7009 :=
  AuxNs1671.T.aux_sym_105 aux_lem_4410 aux_lem_6225 aux_sym_6483 (aux_lem_7589 n)
theorem aux_lem_21686 (n : aux_decl_1001) : subfieldComplexDef_15 :=
  AuxNs1671.T.aux_lem_21623 aux_lem_4410 aux_lem_6225 aux_sym_6483 (aux_lem_7589 n) (aux_lem_6032 n) (aux_lem_13943 n) (aux_lem_21276 n) (aux_lem_13503 n)
theorem aux_lem_5413 (n : aux_decl_1001) : auxDef_4440 :=
  AuxNs1671.L.aux_lem_28209 aux_lem_4410 (aux_lem_24665 n)
theorem aux_lem_28401 (n : aux_decl_1001) : complexDistDef_27 :=
  AuxNs1671.A.aux_lem_6153 aux_lem_4410 aux_lem_6225 o.atlas o.en (aux_lem_7589 n) (aux_lem_5294 n) (aux_lem_5413 n)
theorem aux_lem_14122 (n : aux_decl_1001) : auxDef_12761 :=
  AuxNs1671.G.aux_lem_27734 aux_lem_4410 aux_lem_6225 aux_sym_6483 (A.aux_sym_6384 aux_lem_6225) (aux_lem_24665 n) o.atlas o.aux_sym_11031 (aux_lem_26218 n) (aux_lem_7589 n) (aux_lem_7006 n) (aux_lem_5294 n) (aux_lem_6032 n) (aux_lem_13943 n) (aux_lem_25373 n) (aux_lem_21686 n) (aux_lem_28401 n)
theorem aux_lem_7221 (n : aux_decl_1001) : auxDef_2317 :=
  (aux_lem_14120 n) (aux_lem_26218 n) (aux_lem_7589 n) (aux_lem_5294 n) (aux_lem_6032 n) (aux_lem_13943 n) (aux_lem_25373 n) (aux_lem_14122 n)
theorem aux_lem_8087 (n : aux_decl_1001) : complexDef_334 :=
  AuxNs1671.M.aux_sym_2838 
theorem aux_lem_7270 (n : aux_decl_1001) : finrankDef_24 :=
  AuxNs1671.aux_lem_32898 aux_lem_4410 aux_lem_6225 aux_sym_6483 (aux_lem_24665 n) (aux_lem_26218 n) (aux_lem_7589 n) (aux_lem_21762 n) (aux_lem_8087 n) (aux_lem_6815 n) (aux_lem_3631 n) (aux_lem_21686 n) (aux_lem_25373 n) (aux_lem_13943 n)
theorem aux_lem_13948 (n : aux_decl_1001) : auxDef_5187 :=
  (aux_lem_25280 n) (aux_lem_26218 n) (aux_lem_7589 n) (aux_lem_21762 n) (aux_lem_13943 n) (aux_lem_25373 n) (aux_lem_7221 n) (aux_lem_7270 n)
theorem aux_lem_21846 (n : aux_decl_1001) : auxDef_11978 :=
  AuxNs1671.aux_lem_26564 aux_lem_4410 aux_lem_6225 (AuxNs813.aux_lem_16371 ⟨⟩) (AuxNs813.aux_lem_31779 ⟨⟩)
theorem aux_lem_29179 (n : aux_decl_1001) : auxDef_11123 :=
  (aux_lem_21846 n) aux_sym_6483.conj (aux_lem_26218 n) (aux_lem_25669 n) (aux_lem_7589 n) (aux_lem_24753 n) (aux_lem_21762 n) (aux_lem_13943 n) (aux_lem_30462 n) (aux_lem_7270 n)
theorem aux_lem_17716 (n : aux_decl_1001) : auxDef_8187 :=
  AuxNs1671.AuxNs6376.aux_lem_28567 aux_lem_4410 aux_lem_6225 aux_sym_6483
theorem aux_lem_21784 (n : aux_decl_1001) : auxDef_9849 :=
  (aux_lem_17716 n) (aux_lem_7589 n) (aux_lem_8087 n) (aux_lem_6032 n) (aux_lem_13943 n)
theorem aux_lem_26059 (n : aux_decl_1001) : auxDef_6761 :=
  (aux_lem_9897 n) (aux_lem_22156 n) (aux_lem_1713 n) (aux_lem_13948 n) (aux_lem_29179 n) (aux_lem_21784 n)
theorem aux_lem_21505 (n : aux_decl_1001) : auxDef_11374 :=
  AuxNs1671.D.aux_sym_1306 aux_lem_4410 aux_lem_6225 aux_sym_6483
theorem aux_lem_22319 (n : aux_decl_1001) : auxDef_5763 :=
  AuxNs1671.D.aux_sym_976 aux_lem_4410 aux_sym_6483
theorem aux_lem_4462 (n : aux_decl_1001) : auxDef_8844 :=
  AuxNs1671.J.aux_lem_11409 aux_lem_4410 aux_lem_6225 aux_sym_6483 (aux_lem_7006 n) (aux_lem_21505 n) (aux_lem_22319 n)
theorem aux_lem_15462 (n : aux_decl_1001) : auxDef_7238 :=
  AuxNs1671.D.aux_sym_7690 aux_sym_6483
theorem aux_lem_22461 (n : aux_decl_1001) : complexDistDef_17 :=
  AuxNs1671.J.aux_lem_19165 aux_lem_4410 aux_lem_6225 (aux_lem_26218 n) (aux_lem_7589 n) (aux_lem_7006 n) (aux_lem_5294 n) (aux_lem_6815 n) (aux_lem_28401 n) (aux_lem_13943 n)
theorem aux_lem_14181 (n : aux_decl_1001) : mvpolyComplexDistDef_6 :=
  AuxNs1671.N.aux_lem_7010 aux_lem_4410 aux_lem_6225 (aux_lem_7589 n) (aux_lem_7006 n)
theorem aux_lem_1846 (n : aux_decl_1001) : auxDef_1095 :=
  ((aux_lem_4462 n) (aux_lem_15462 n) (aux_lem_26218 n) (aux_lem_25669 n) (aux_lem_7589 n) (aux_lem_5294 n) (aux_lem_6815 n) (aux_lem_6032 n) (aux_lem_13943 n) (aux_lem_13503 n) (aux_lem_22461 n) (aux_lem_14181 n)).2
theorem aux_lem_23933 (n : aux_decl_1001) : numberFieldMvpolyFinrankDef_86 :=
  AuxNs1671.aux_sym_6599.aux_sym_6233 aux_lem_4410 (AuxNs3166.aux_lem_14330 ⟨⟩) (by first | with_reducible exact AuxNs813.aux_lem_1747 ⟨⟩ | with_reducible exact AuxNs3166.aux_lem_15805 ⟨⟩) (AuxNs813.aux_lem_5774 ⟨⟩) (AuxNs3166.aux_lem_15492 ⟨⟩) (AuxNs3166.aux_lem_30914 ⟨⟩) (AuxNs3166.aux_lem_23335 ⟨⟩) (by first | with_reducible exact AuxNs813.aux_lem_21676 ⟨⟩ | with_reducible exact AuxNs3166.aux_lem_18401 ⟨⟩) (AuxNs3166.aux_lem_24927 ⟨⟩) (AuxNs3166.aux_lem_14169 ⟨⟩)
theorem aux_lem_14698 (n : aux_decl_1001) : complexDef_158 :=
  AuxNs1671.aux_sym_6599.aux_sym_806 aux_lem_4410 aux_lem_6225 o.aux_sym_5807 o.aux_sym_2410
theorem aux_lem_2504 (n : aux_decl_1001) : auxDef_13669 :=
  AuxNs1671.aux_lem_11340 aux_lem_4410 aux_lem_6225 (aux_lem_24665 n) (aux_lem_26218 n) (aux_lem_7589 n) (aux_lem_5413 n) (aux_lem_6032 n) (aux_lem_6815 n) (aux_lem_13943 n)
theorem aux_lem_22680 (n : aux_decl_1001) : finsetCardDef_58 :=
  ((aux_lem_4462 n) (aux_lem_15462 n) (aux_lem_26218 n) (aux_lem_25669 n) (aux_lem_7589 n) (aux_lem_5294 n) (aux_lem_6815 n) (aux_lem_6032 n) (aux_lem_13943 n) (aux_lem_13503 n) (aux_lem_22461 n) (aux_lem_14181 n)).1
theorem aux_lem_19893 (n : aux_decl_1001) : R.auxDef_11616 :=
  AuxNs1671.R.C.aux_lem_28658 
theorem aux_lem_22529 (n : aux_decl_1001) : R.auxDef_12563 :=
  AuxNs1671.R.C.aux_lem_26005 (AuxNs813.aux_lem_25585 ⟨⟩) (AuxNs813.aux_lem_8278 ⟨⟩) (AuxNs813.aux_lem_31188 ⟨⟩) (AuxNs813.aux_lem_18497 ⟨⟩) (AuxNs813.aux_lem_11308 ⟨⟩) (AuxNs813.aux_lem_23798 ⟨⟩) (AuxNs813.aux_lem_21067 ⟨⟩) (AuxNs813.aux_lem_15542 ⟨⟩) (AuxNs813.aux_lem_5194 ⟨⟩)
theorem aux_lem_10004 (n : aux_decl_1001) : auxDef_12089 :=
  AuxNs1671.AuxNs5971.aux_lem_21920 (AuxNs813.aux_lem_30656 ⟨⟩) (AuxNs813.aux_lem_3614 ⟨⟩) (AuxNs813.aux_lem_21337 ⟨⟩)
theorem aux_lem_4259 (n : aux_decl_1001) : R.auxDef_11581 :=
  AuxNs1671.R.aux_lem_22754 (AuxNs813.aux_lem_25348 ⟨⟩) (AuxNs813.aux_lem_32098 ⟨⟩) (AuxNs813.aux_lem_15542 ⟨⟩) (by first | with_reducible exact AuxNs813.aux_lem_20886 ⟨⟩ | with_reducible exact AuxNs813.aux_lem_7648 ⟨⟩) (AuxNs813.aux_lem_28006 ⟨⟩) (by first | with_reducible exact AuxNs813.aux_lem_29903 ⟨⟩ | with_reducible exact AuxNs813.aux_lem_14210 ⟨⟩) (AuxNs813.aux_lem_32411 ⟨⟩) (AuxNs813.aux_lem_18496 ⟨⟩) (AuxNs813.aux_lem_27624 ⟨⟩) (AuxNs813.aux_lem_21162 ⟨⟩) (AuxNs813.aux_lem_4069 ⟨⟩) (AuxNs813.aux_lem_20218 ⟨⟩) (AuxNs813.aux_lem_12903 ⟨⟩)
theorem aux_lem_32536 (n : aux_decl_1001) : R.auxDef_11621 :=
  AuxNs1671.R.aux_lem_8878 (AuxNs813.aux_lem_24715 ⟨⟩) (AuxNs813.aux_lem_7468 ⟨⟩) (AuxNs813.aux_lem_31280 ⟨⟩) (AuxNs813.aux_lem_17966 ⟨⟩) (AuxNs813.aux_lem_12903 ⟨⟩) (AuxNs813.aux_lem_17314 ⟨⟩) (AuxNs813.aux_lem_12923 ⟨⟩) (AuxNs813.aux_lem_28463 ⟨⟩) (AuxNs813.aux_lem_5292 ⟨⟩) (AuxNs813.aux_lem_14313 ⟨⟩) (by first | with_reducible exact AuxNs813.aux_lem_11700 ⟨⟩ | with_reducible exact AuxNs3166.aux_lem_17681 ⟨⟩) (AuxNs813.aux_lem_24623 ⟨⟩) (by first | with_reducible exact AuxNs813.aux_lem_27729 ⟨⟩ | with_reducible exact AuxNs3166.aux_lem_6166 ⟨⟩) (AuxNs813.aux_lem_15750 ⟨⟩) (AuxNs813.aux_lem_10077 ⟨⟩) (by first | with_reducible exact AuxNs813.aux_lem_25188 ⟨⟩ | with_reducible exact AuxNs3166.aux_lem_20079 ⟨⟩) (by first | with_reducible exact AuxNs813.aux_lem_28377 ⟨⟩ | with_reducible exact AuxNs813.aux_lem_1426 ⟨⟩ | with_reducible exact AuxNs3166.aux_lem_25497 ⟨⟩) (AuxNs813.aux_lem_16273 ⟨⟩)
theorem aux_lem_18858 (n : aux_decl_1001) : primeDef_188 :=
  AuxNs1671.AuxNs5971.aux_lem_951 (AuxNs813.aux_lem_5194 ⟨⟩)
theorem aux_lem_13655 (n : aux_decl_1001) : R.auxDef_11478 :=
  (aux_lem_32536 n) (aux_lem_18858 n)
theorem aux_lem_26038 (n : aux_decl_1001) : R.aux_sym_3085 :=
  (aux_lem_4259 n) (aux_lem_13655 n)
theorem aux_lem_19515 (n : aux_decl_1001) : R.auxDef_6581 :=
  (aux_lem_22529 n) aux_lem_4410.wt o.aux_sym_2269 (aux_lem_10004 n) (aux_lem_26038 n)
theorem aux_lem_6737 (n : aux_decl_1001) : R.AuxNs2056 true :=
  AuxNs1671.R.aux_sym_1116 (AuxNs3166.aux_lem_20124 ⟨⟩) (AuxNs813.aux_lem_28594 ⟨⟩) (AuxNs813.aux_lem_27875 ⟨⟩) (AuxNs813.aux_lem_26291 ⟨⟩) (AuxNs813.aux_lem_33491 ⟨⟩)
theorem aux_lem_22384 (n : aux_decl_1001) : R.auxDef_12165 :=
  AuxNs1671.R.aux_sym_8575 (AuxNs813.aux_lem_14371 ⟨⟩) (AuxNs813.aux_lem_22928 ⟨⟩) (AuxNs813.aux_lem_9212 ⟨⟩)
theorem aux_lem_26196 (n : aux_decl_1001) : R.AuxNs488 :=
  AuxNs1671.R.aux_sym_10752 (AuxNs813.aux_lem_27875 ⟨⟩) (AuxNs813.aux_lem_23898 ⟨⟩) (AuxNs813.aux_lem_26291 ⟨⟩) (AuxNs813.aux_lem_13216 ⟨⟩) (AuxNs813.aux_lem_27495 ⟨⟩) (AuxNs813.aux_lem_13663 ⟨⟩)
theorem aux_lem_20464 (n : aux_decl_1001) : R.AuxNs2056 false :=
  (aux_lem_22384 n) aux_lem_4410.wt aux_lem_4410.h0 (aux_lem_26196 n)
theorem aux_lem_27240 (n : aux_decl_1001) : ∀ S, auxDef_37 S → numberFieldDef_88 S :=
  fun S e => (aux_lem_19893 n) aux_lem_4410.wt (aux_lem_19515 n) (aux_lem_6737 n) (aux_lem_20464 n) S (o.aux_sym_1814 S) (o.aux_sym_8712 S) e
theorem aux_lem_20830 (n : aux_decl_1001) : auxDef_5338 :=
  AuxNs1671.R.aux_sym_8053.aux_sym_10231 aux_lem_4410 (AuxNs813.aux_lem_23234 ⟨⟩) (AuxNs813.aux_lem_32349 ⟨⟩) o.aux_lem_2220
theorem aux_lem_8214 (n : aux_decl_1001) : intermediateFieldNumberFieldFinrankDef_61 :=
  AuxNs1671.AuxNs236.aux_lem_10 aux_lem_4410
theorem aux_lem_17729 (n : aux_decl_1001) : ∀ S, numberFieldFinrankDef_115 S :=
  fun S => (aux_lem_20830 n) o.aux_sym_5449 o.plus o.aux_sym_5807 o.aux_sym_7594 o.aux_sym_2410 (aux_lem_8214 n) S
theorem aux_lem_4398 (n : aux_decl_1001) : auxDef_13664 :=
  AuxNs1671.AuxNs236.aux_sym_3105 aux_lem_4410 aux_lem_6225 aux_sym_6483 (AuxNs813.aux_lem_32349 ⟨⟩)
theorem aux_lem_31720 (n : aux_decl_1001) : ∀ S, auxDef_37 S → numberFieldFinrankDef_58 S :=
  fun S e => (aux_lem_4398 n) aux_lem_6225.red aux_lem_6225.aux_sym_1650 aux_sym_6483.conj aux_sym_6483.m0 aux_sym_6483.k aux_sym_6483.aux_sym_4985 aux_sym_6483.t1 o.t2 o.aux_sym_9222 o.aux_sym_8421 o.aux_sym_9739 aux_sym_6483.aux_sym_10448 aux_sym_6483.aux_sym_8975 (aux_lem_8214 n) S ((aux_lem_27240 n) S e) ((aux_lem_17729 n) S)
theorem aux_lem_10914 (n : aux_decl_1001) : ∀ S, auxDef_37 S → ringHomSubfieldComplexDef_4 S :=
  fun S e => AuxNs1671.aux_sym_6599.aux_lem_26329 aux_lem_4410 aux_lem_6225 o.aux_lem_3049 o.aux_lem_3419 (aux_lem_23933 n) (aux_lem_14698 n) (aux_lem_6815 n) (aux_lem_2504 n) (aux_lem_22680 n) S ((aux_lem_30462 n) S) ((aux_lem_10959 n) S) ((aux_lem_27240 n) S e) ((aux_lem_17729 n) S) ((aux_lem_31720 n) S e) (o.aux_sym_822 S e)
theorem aux_lem_33410 (n : aux_decl_1001) : ∀ S, auxDef_37 S → auxDef_3173 S :=
  fun S e => (aux_lem_26059 n) (aux_lem_6815 n) (aux_lem_13943 n) (aux_lem_7221 n) (aux_lem_1846 n) S ((aux_lem_10959 n) S) ((aux_lem_10914 n) S e)
theorem aux_lem_15250 (n : aux_decl_1001) : auxDef_3637 :=
  fun h => h.elim fun S e => (aux_lem_19112 n) (aux_lem_6815 n) (aux_lem_13943 n) ⟨S, (aux_lem_33410 n) S e⟩
theorem aux_lem_4564 (n : aux_decl_1001) : auxDef_7457 :=
  AuxNs1671.C.aux_lem_25166 
theorem aux_lem_12318 : auxDef_3637 := aux_lem_15250 ⟨⟩
theorem aux_lem_14395 (h : ∀ S, auxDef_37 S) : auxDef_11364 := (AuxNs813.aux_lem_9421 ⟨⟩).elim fun S => aux_lem_12318 ⟨S, h S⟩
end AuxNs1671.aux_sym_10509
