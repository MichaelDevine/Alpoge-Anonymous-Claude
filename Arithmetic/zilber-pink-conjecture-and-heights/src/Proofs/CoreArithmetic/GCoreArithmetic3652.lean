import Proofs.MatrixLinear.GCoreArithmeticLe
import Proofs.MatrixLinear.GConvexMeasure422
import Proofs.MatrixLinear.GSubmoduleAbsSubmodule
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.G
open Matrix Complex MatrixLinearNs2372 Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746 ConvexMeasureNs1988 complexAnalyticDef_70 complexAnalyticDef_68 submoduleDef_244 submoduleDef_294 complexAnalyticDef_62 complexAnalyticDef_72 matrix_linear_eq_lem_120 ArtinGaloisClosureNs ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G hiding subsetEqualIndicator matrix_linear_prop_of_matrix_lem
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem core_arithmetic_prop_lem_3652 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_1308 : ArtinGaloisNs1838) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_3436 : MatrixLinearNs2856) (red : IsArtinGaloisExistsPred504) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138)
    (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74) (val_fld_3294 : IsMatrixLinearIffPred28) (val_fld_146 : IsMatrixLinearIffPred48) (matrix_linear_eq_lem_11546 : SubmoduleAbsSumStruct) (ms : IsSubmoduleAbsExistsPred44) (matrix_linear_eq_lem_3648 : IsSubmoduleAbsIffPred) (supp_coeff_eq_lem_2 : PolynomialRingsNs1434) :
    AbelianHeightsStruct196 ∧ IsFinrankLePred58 ∧ IsSubmoduleExistsPred52 ∧ IsAbelianHeightsExistsPred166 ∧ IsAbelianHeightsEqPred392 ∧ IsAbelianHeightsExistsPred290 ∧ MatrixLinearNs1698.IsSubmoduleAbsExistsPred76 ∧ MatrixLinearNs1840.IsMatrixLinearMemPred68 :=
  have F : MatrixLinearNs718 := ⟨l1, sqrtNormIntegralDef, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106, val_fld_2816, val_fld_3294, val_fld_146⟩
  ⟨artin_galois_exists_lem_268 F, abelian_heights_lt_lem_46 F, matrix_linear_eq_lem_6262 F supp_coeff_eq_lem_2, matrix_linear_eq_lem_1314 F core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 val_fld_3436 red val_fld_4138 ms matrix_linear_eq_lem_3648 matrix_linear_eq_lem_11546, matrix_linear_eq_lem_11550 F core_arithmetic_le_lem_1308, matrix_linear_eq_lem_3182 F core_arithmetic_le_lem_2090 val_fld_4138, artin_galois_eq_lem_4548 F core_arithmetic_le_lem_2090, matrix_linear_eq_lem_2898 F⟩

end OptimalSubvarieties.MatrixLinearNs1842.G
