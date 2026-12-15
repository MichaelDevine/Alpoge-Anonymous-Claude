import Proofs.WittSubspace.HCoreArithmeticEq
import Proofs.MatrixLinear.HTotDegNe
import Proofs.CoreArithmetic.HCoreArithmeticNs3762
import Proofs.MatrixLinear.HMatrixLinearLin

set_option autoImplicit false
namespace PureShimura.MatrixLinearNs1846
open CoreArithmeticNs3740 MatrixLinearNs1676
theorem core_arithmetic_prop_lem_3582 (lv : MatrixLinearNs2372.IsMatrixLinearExistsPred50) (a2 : MatrixLinearNs2372.MatrixLinearNs2) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (h_step_hyp_5834 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (mu : IsArtinGaloisIffPred26) (up : IsMatrixLinearExistsPred414) (norm_iff_lem_82 : MvpolyPolyTotDegStruct32)
    (matrix_linear_le_lem_1054 : U.IsPolynomialRingsLtPred152) (matrixDetMatrixDef_20 : IsCardExistsPred108) (matrix_linear_eq_zero_lem_412 : IsMatrixLinearExistsPred346) (s1 : IsMatrixLinearEqZeroPred4) (core_arithmetic_eq_lem_9302 : IsExpNormExistsPred6) (IsNormAbsLtPred : MatrixLinearNs2118.IsAbsExistsPred366) (convexMeasureDef_662 : MatrixLinearNs1676.IsMeasurableAbsEqZeroPred) (fg : IsNormExistsPred60) (matrix_linear_eq_lem_7214 : IsMatrixLinearExistsPred356) (matrix_linear_mem_of_tendsto_lem_2 : IsNormIffPred2)
    (matrix_linear_eq_lem_5338 : IsMatrixLinearSubsetPred) (sum_eq_lem_2258 : MatrixLinearNs1676.IsCoprimeMemPred4) (core_arithmetic_prop_lem_3660 : IsMatrixLinearExistsPred402) (abs_eq_lem_212 : IsAnalyticEqPred) (core_arithmetic_eq_lem_20566 : IsDetNormExistsPred2) (mvpolyPolyDef_720 : MatrixLinearNs1846.IsDetExistsPred2) (core_arithmetic_eq_lem_20200 : MatrixLinearNs1846.IsMatrixLinearExistsPred276) (matrix_linear_eq_lem_6678 : MatrixLinearNs1846.IsDetAbsExistsPred2) : MatrixLinearNs1846.IsLinIndepExistsPred22 :=
  have artin_galois_eq_lem_6500 := MatrixLinearNs2118.H.artin_galois_eq_lem_6500 cn matrix_linear_le_lem_368 core_arithmetic_le_lem_6338 IsNormAbsLtPred matrixDetMatrixDef_20 core_arithmetic_eq_lem_9302 convexMeasureDef_662
  MatrixLinearNs2118.H.submodulePrimeAbsDef (Ab.H.core_arithmetic_prop_lem_3956 matrix_linear_eq_lem_7214 matrix_linear_mem_of_tendsto_lem_2 matrix_linear_eq_lem_5338 cn mu sum_eq_lem_2258 core_arithmetic_prop_lem_3660 abs_eq_lem_212 core_arithmetic_eq_lem_20566 core_arithmetic_eq_lem_20200 matrix_linear_eq_lem_6678 (MatrixLinearNs2322.H.convexMeasureDef_26 lv a2 core_arithmetic_le_lem_6338 cn h_step_hyp_5834 mu mvpolyPolyDef_720 up norm_iff_lem_82 matrix_linear_le_lem_1054 matrixDetMatrixDef_20 matrix_linear_eq_zero_lem_412 s1)
    (MatrixLinearNs2118.H.tot_deg_ne_zero_lem_2 sqrtNormIntegralDef core_arithmetic_le_lem_6338 mu up norm_iff_lem_82 fg matrixDetMatrixDef_20 core_arithmetic_eq_lem_9302 artin_galois_eq_lem_6500 W.PolynomialRingsNs1122.H.rel)) artin_galois_eq_lem_6500
theorem CoreArithmeticNs86.core_arithmetic_eq_lem_15082 {κ : Type} {B : ℝ} {x : κ → ℂ} (h : CoreArithmeticNs86 B x) : W.CoreArithmeticNs86 B x := ⟨h.1, h.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).core_arithmetic_eq_lem_15082⟩⟩
theorem CoreArithmeticNs86.polynomial_rings_exists_lem_10 {κ : Type} {B : ℝ} {x : κ → ℂ} (h : CoreArithmeticNs86 B x) {n : ℕ} (l : B ≤ n) :
    x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, PureShimuraBounds.PolynomialRingsNs410 (PureShimuraBounds.A 1 n) (s * x i) := ⟨h.1, h.2.imp fun _ a => ⟨a.1, fun i => P.polynomial_rings_exists_lem_10 (a.2 i) l⟩⟩
end PureShimura.MatrixLinearNs1846
