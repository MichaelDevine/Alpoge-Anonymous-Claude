import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.ArtinGalois.ArtinGaloisNs1416FinrankSubmoduleExists
set_option autoImplicit false

namespace UniformPoints2.ArtinGaloisNs1416.W
open UniformBounds UniformPoints2.W Submodule
theorem artin_galois_prop_lem_924 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (sumDef_528 : UniformBounds.IsSumIffPred26) (core_arithmetic_eq_lem_25148 : UniformBounds.IsFinrankSubmoduleFrequentlyPred) (matrix_linear_eq_lem_13264 : UniformBounds.ArtinDedekindLSeries) (ord : UniformBounds.IsContNormAbsExistsPred) (abelian_heights_eq_lem_3072 : UniformBounds.IsArtinGaloisExistsPred130) (matrix_linear_eq_lem_3946 : UniformBounds.MatrixZmodStruct14) (cn : UniformBounds.IsIdealNcardEventuallyPred) (sub : UniformBounds.IsMatrixLinearEqPred912) (matrix_linear_mem_lem_244 : UniformBounds.IsSumExistsPred40) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8)
    (tow : UniformBounds.IsSurjExistsPred2) : UniformPoints2.W.IsFinrankComputableExistsPred2 := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, ∀ n, a n = 1 + 2 * (2 ^ n * (3 * n * (2 * ArtinGaloisNs2750.matrixLinearDef_800 n))) := ⟨_, fun _ => rfl⟩
  refine ⟨fun n m => (2 * a n + 2 + ((2 * a n + 2) * m * n + 1 + a n)) ^ (n + 1), fun n m => ?_, ?_⟩
  · have k : AbelianHeightsNs314 7 10 (n + m) (n.factorial * (2 * 3 ^ n) * (2 * 2 ^ n * 3 + 1) ^ n) :=
      .mul (.mul (.computable_abs_exists_lem .coreArithmeticDef_56) (.mul .abelian_heights_le_lem_14 (.pow .abelian_heights_le_lem_14 .coreArithmeticDef_56))) (.pow (.computable_eq_lem_30 (.mul (.mul .abelian_heights_le_lem_14 (.pow .abelian_heights_le_lem_14 .coreArithmeticDef_56)) .abelian_heights_le_lem_14)) .coreArithmeticDef_56)
    have b : AbelianHeightsNs314 7 20 (n + m) (a n) := by
      rw [ha, ArtinGaloisNs2750.matrixLinearDef_800]
      exact .add .abelian_heights_le_lem_14 (.mul .abelian_heights_le_lem_14 (.mul (.pow .abelian_heights_le_lem_14 .coreArithmeticDef_56) (.mul (.mul .abelian_heights_le_lem_14 .coreArithmeticDef_56) (.mul .abelian_heights_le_lem_14 k.mono))))
    exact AbelianHeightsNs314.mono (j := 30) (.pow (.add (.computable_eq_lem_30 (.mul .abelian_heights_le_lem_14 b.mono)) (.add (.computable_eq_lem_30 (.mul (.mul (.computable_eq_lem_30 (.mul .abelian_heights_le_lem_14 b.mono)) .coreArithmeticDef_56) .coreArithmeticDef_56)) b.mono)) (.computable_eq_lem_30 .coreArithmeticDef_56))
  intro n m m0 h k K _ _ _ _ fg σ _ _ z D f _ core_arithmetic_eq_lem_20068 g gt cd μ core_arithmetic_ne_zero_lem_264 w b matrix_linear_eq_lem_4104 l r
  obtain ⟨i, i0, ne, -⟩ := (matrix_linear_eq_lem_10882 k K fg σ z D f 0).2.2.2.2.2 gt
  exact convex_measure_eq_of_norm_lem_8 sub matrix_linear_mem_lem_244 matrix_linear_eq_lem_10882 tow (artin_galois_eq_lem_2998 matrixLinearDef_1116 sumDef_528 core_arithmetic_eq_lem_25148 matrix_linear_eq_lem_13264 ord abelian_heights_eq_lem_3072 matrix_linear_eq_lem_3946 cn n) (ha n) m0 h (n + 1) k k K σ z D core_arithmetic_eq_lem_20068 f g gt g n n.lt_succ_self le_rfl
    (f.tb.cardinalMk_eq_trdeg.symm.trans ((Cardinal.mk_fintype σ).trans (congrArg _ cd))) μ core_arithmetic_ne_zero_lem_264 ⟨i, i0, i, i0, Nat.le_mul_of_pos_left _ core_arithmetic_ne_zero_lem_264, (matrix_linear_mem_lem_244 k k K _ i).1 ne⟩
    ⟨w, b, matrix_linear_eq_lem_4104, l, by rwa [artinGaloisDef_56, span_eq]⟩
end UniformPoints2.ArtinGaloisNs1416.W
