module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbelianHeights2
public import Proofs.CoreArithmetic.FieldMatrixMatrixLt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumLe920
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

namespace ArtinGaloisNs2684

theorem log_prime_le_lem (H PolynomialRingsNs1248 : ℕ) (hH : 1 ≤ H) :
    Real.log 2 ≤ Real.log (2 * H * ((PolynomialRingsNs1248 : ℝ) + 1)) := by
  have h_le_hyp_1782 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h_step_hyp_53190 : (0 : ℝ) ≤ PolynomialRingsNs1248 := Nat.cast_nonneg _
  exact Real.log_le_log (by norm_num) (by nlinarith)

theorem log_le_lem_348 (H PolynomialRingsNs1248 : ℕ) (hH : 1 ≤ H) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ x / Real.log 2 * Real.log (2 * H * ((PolynomialRingsNs1248 : ℝ) + 1)) := by
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 := log_prime_le_lem H PolynomialRingsNs1248 hH
  calc x = x / Real.log 2 * Real.log 2 := by rw [div_mul_cancel₀ _ polynomial_rings_mem_of_mvpoly_poly_lem_170.ne']
    _ ≤ x / Real.log 2 * Real.log (2 * H * ((PolynomialRingsNs1248 : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hx polynomial_rings_mem_of_mvpoly_poly_lem_170.le)

theorem log_le_lem_1084 (H PolynomialRingsNs1248 e : ℕ) (hH : 1 ≤ H) (he : e - 1 ≤ 2 * PolynomialRingsNs1248) {artinGaloisDef_1328 : ℝ} (prop_fld_2202 : 1 ≤ artinGaloisDef_1328) :
    ((2 * PolynomialRingsNs1248 : ℕ) : ℝ) * Real.log (artinGaloisDef_1328 * (2 * (H : ℝ)) ^ (e - 1)) ≤
      2 * (Real.log artinGaloisDef_1328 / Real.log 2) * (((PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * Real.log (2 * H * ((PolynomialRingsNs1248 : ℝ) + 1))) +
        4 * (((PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * Real.log (2 * H * ((PolynomialRingsNs1248 : ℝ) + 1))) := by
  have h_le_hyp_1782 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h_step_hyp_53190 : (0 : ℝ) ≤ PolynomialRingsNs1248 := Nat.cast_nonneg _
  set ℓ := Real.log (2 * H * ((PolynomialRingsNs1248 : ℝ) + 1)) with hℓ
  have h_step_hyp_7750 : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) (log_prime_le_lem H PolynomialRingsNs1248 hH)
  have h_ne_zero_hyp_500 : 0 ≤ Real.log artinGaloisDef_1328 := Real.log_nonneg prop_fld_2202
  have h_eq_hyp_4130 := log_le_lem_348 H PolynomialRingsNs1248 hH h_ne_zero_hyp_500
  rw [← hℓ] at h_eq_hyp_4130
  have h_log_le_hyp_632 : Real.log (artinGaloisDef_1328 * (2 * (H : ℝ)) ^ (e - 1)) =
      Real.log artinGaloisDef_1328 + ((e - 1 : ℕ) : ℝ) * Real.log (2 * (H : ℝ)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have he1 : ((e - 1 : ℕ) : ℝ) ≤ 2 * PolynomialRingsNs1248 := by exact_mod_cast he
  have h_log_le_hyp_790 : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by linarith)
  have h_log_le_hyp_620 : Real.log (2 * (H : ℝ)) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
  have core_arithmetic_exists_lem_182 : ((e - 1 : ℕ) : ℝ) * Real.log (2 * (H : ℝ)) ≤ (2 * PolynomialRingsNs1248) * ℓ :=
    mul_le_mul he1 h_log_le_hyp_620 h_log_le_hyp_790 (by positivity)
  have matrix_linear_ne_zero_lem_334 := mul_le_mul_of_nonneg_left core_arithmetic_exists_lem_182 (by positivity : (0 : ℝ) ≤ 2 * PolynomialRingsNs1248)
  have witt_subspace_eq_lem_336 := mul_le_mul_of_nonneg_left h_eq_hyp_4130 (by positivity : (0 : ℝ) ≤ 2 * PolynomialRingsNs1248)
  have h_ne_zero_hyp_1368 : 0 ≤ Real.log artinGaloisDef_1328 / Real.log 2 := div_nonneg h_ne_zero_hyp_500 (Real.log_pos (by norm_num)).le
  have core_arithmetic_exists_lem_1208 : (PolynomialRingsNs1248 : ℝ) * (Real.log artinGaloisDef_1328 / Real.log 2 * ℓ) ≤ ((PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * (Real.log artinGaloisDef_1328 / Real.log 2 * ℓ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have polynomial_rings_eq_lem_2634 : (PolynomialRingsNs1248 : ℝ) * PolynomialRingsNs1248 * ℓ ≤ ((PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * ℓ :=
    mul_le_mul_of_nonneg_right (by nlinarith) h_step_hyp_7750
  rw [h_log_le_hyp_632]; push_cast
  linarith only [witt_subspace_eq_lem_336, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634]

theorem log_abs_le_lem_158 (H PolynomialRingsNs1248 e : ℕ) (hH : 1 ≤ H) (he1 : 1 ≤ e) (matrix_linear_eq_lem_6442 : e ≤ 2 * PolynomialRingsNs1248) :
    3 * coreArithmeticDef_2634 (e + 2 * (2 * PolynomialRingsNs1248)) ≤ 72 * (((PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * Real.log (2 * H * ((PolynomialRingsNs1248 : ℝ) + 1))) := by
  have h_le_hyp_1782 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h_step_hyp_53190 : (0 : ℝ) ≤ PolynomialRingsNs1248 := Nat.cast_nonneg _
  have h_eq_hyp_2780 := log_prime_le_lem H PolynomialRingsNs1248 hH
  set ℓ := Real.log (2 * H * ((PolynomialRingsNs1248 : ℝ) + 1)) with hℓ
  have h_step_hyp_7750 : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) h_eq_hyp_2780
  have hm1 : (1 : ℝ) ≤ (e : ℝ) + 2 * (2 * PolynomialRingsNs1248) := by
    have : (1 : ℝ) ≤ e := by exact_mod_cast he1
    linarith
  have h_le_hyp_12986 : (e : ℝ) + 2 * (2 * PolynomialRingsNs1248) ≤ 6 * ((PolynomialRingsNs1248 : ℝ) + 1) := by
    have : (e : ℝ) ≤ 2 * PolynomialRingsNs1248 := by exact_mod_cast matrix_linear_eq_lem_6442
    linarith
  have h_dvd_hyp_98 : Real.log (8 * (2 * H * ((PolynomialRingsNs1248 : ℝ) + 1))) = 3 * Real.log 2 + ℓ := by
    rw [Real.log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  have hle : Real.log (2 * ((e : ℝ) + 2 * (2 * PolynomialRingsNs1248))) ≤ Real.log (8 * (2 * H * ((PolynomialRingsNs1248 : ℝ) + 1))) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have diff_on_diff_exists_lem_8 : Real.log (2 * ((e : ℝ) + 2 * (2 * PolynomialRingsNs1248))) ≤ 4 * ℓ := by linarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * ((e : ℝ) + 2 * (2 * PolynomialRingsNs1248))) := Real.log_nonneg (by linarith)
  have hmul : ((e : ℝ) + 2 * (2 * PolynomialRingsNs1248)) * Real.log (2 * ((e : ℝ) + 2 * (2 * PolynomialRingsNs1248))) ≤
      (6 * ((PolynomialRingsNs1248 : ℝ) + 1)) * (4 * ℓ) := mul_le_mul h_le_hyp_12986 diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by linarith)
  have hnl : ((PolynomialRingsNs1248 : ℝ) + 1) * ℓ ≤ ((PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * ℓ :=
    mul_le_mul_of_nonneg_right (by nlinarith) h_step_hyp_7750
  simp only [coreArithmeticDef_2634]; push_cast
  linarith only [hmul, hnl]

theorem log_le_lem_124 (H PolynomialRingsNs1248 e : ℕ) (hH : 1 ≤ H) (matrix_linear_eq_lem_6442 : e ≤ 2 * PolynomialRingsNs1248) {x : ℝ} (hx : 0 ≤ x) :
    3 * ((e : ℝ) + 2 * (2 * PolynomialRingsNs1248)) * x ≤
      18 * (x / Real.log 2) * (((PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * Real.log (2 * H * ((PolynomialRingsNs1248 : ℝ) + 1))) := by
  have h_step_hyp_53190 : (0 : ℝ) ≤ PolynomialRingsNs1248 := Nat.cast_nonneg _
  have hxB := log_le_lem_348 H PolynomialRingsNs1248 hH hx
  set ℓ := Real.log (2 * H * ((PolynomialRingsNs1248 : ℝ) + 1)) with hℓ
  have h_step_hyp_7750 : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) (log_prime_le_lem H PolynomialRingsNs1248 hH)
  have hB0 : 0 ≤ x / Real.log 2 := div_nonneg hx (Real.log_pos (by norm_num)).le
  have h_le_hyp_12986 : (e : ℝ) + 2 * (2 * PolynomialRingsNs1248) ≤ 6 * ((PolynomialRingsNs1248 : ℝ) + 1) := by
    have : (e : ℝ) ≤ 2 * PolynomialRingsNs1248 := by exact_mod_cast matrix_linear_eq_lem_6442
    linarith
  have r1 : ((e : ℝ) + 2 * (2 * PolynomialRingsNs1248)) * x ≤ (6 * ((PolynomialRingsNs1248 : ℝ) + 1)) * (x / Real.log 2 * ℓ) :=
    mul_le_mul h_le_hyp_12986 hxB hx (by linarith)
  have r2 : ((PolynomialRingsNs1248 : ℝ) + 1) * (x / Real.log 2 * ℓ) ≤ ((PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * (x / Real.log 2 * ℓ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  linarith only [r1, r2]

end ArtinGaloisNs2684

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem artin_galois_le_lem_2966 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ArtinGaloisNs1830 k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.PolynomialRingsNs1248 →
    -h.sumDef_304 (E.polynomialRingsDef_1168 e) ≤ IsLogSumLePred2 h c E := by
  obtain ⟨artinGaloisDef_1328, prop_fld_2202, hnorm⟩ := ArtinGaloisNs850.matrix_le_lem_20 h
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_le_hyp_11648 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have h_ne_zero_hyp_500 : 0 ≤ Real.log artinGaloisDef_1328 := Real.log_nonneg prop_fld_2202
  have h_ne_zero_hyp_1368 : 0 ≤ Real.log artinGaloisDef_1328 / Real.log 2 := div_nonneg h_ne_zero_hyp_500 polynomial_rings_mem_of_mvpoly_poly_lem_170.le
  have hB0 : 0 ≤ Real.log (Fintype.card h.D) / Real.log 2 := div_nonneg h_le_hyp_11648 polynomial_rings_mem_of_mvpoly_poly_lem_170.le
  refine ⟨2 * (Real.log artinGaloisDef_1328 / Real.log 2) + 76 + 18 * (Real.log (Fintype.card h.D) / Real.log 2),
    by positivity, ?_⟩
  intro k E e he1 matrix_linear_eq_lem_6442
  obtain ⟨hw, val_fld_4140⟩ := ArtinGaloisNs2636.sum_le_lem_920 h E
  have h_step_hyp_45180 : E.polynomialRingsDef_1168 e =
      (CoreArithmeticFieldNs48.lam E.z E.R).tensorLiouvilleDef_10 ((IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E.R e).map (algebraMap (𝓞 L) L)) :=
    core_arithmetic_eq_of_matrix_det_lem_38 (algebraMap (𝓞 L) L) E.toData2 E.submoduleZmodDef_2 E.cast E.one e
  have h_le_hyp_1782 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have deriv_coeff_nat_deg_le_lem_6 : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (e - 1) := one_le_pow₀ (by linarith)
  have hN : (1 : ℝ) ≤ artinGaloisDef_1328 * (2 * (E.H : ℝ)) ^ (e - 1) := one_le_mul_of_one_le_of_one_le prop_fld_2202 deriv_coeff_nat_deg_le_lem_6
  have hnt : IsAbsMatrixLePred (matrixDef_8 h.b (toF (IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E.R e))) (artinGaloisDef_1328 * (2 * (E.H : ℝ)) ^ (e - 1)) :=
    hnorm _ _ (fun i j => core_arithmetic_le_of_matrix_lem_70 E.submoduleZmodDef_2 E.bound E.R e i j)
  have key := Ext.log_card_le_of_matrix_lem_2 h.toExt _ hw (IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E.R e) hN hnt
  have hG : h.sumDef_304 ((CoreArithmeticFieldNs48.lam E.z E.R).tensorLiouvilleDef_10 (toF (IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E.R e))) = h.sumDef_304 (E.polynomialRingsDef_1168 e) := by
    rw [h_step_hyp_45180]
  have h_le_hyp_200 : Fintype.card (CoreArithmeticFieldNs48.ConvexMeasureNs1754 E.R) = 2 * E.PolynomialRingsNs1248 := CoreArithmeticFieldNs48.matrix_card_sum_eq_lem E.R
  rw [hG, h_le_hyp_200, Fintype.card_fin] at key
  have l1 := ArtinGaloisNs2684.log_le_lem_1084 E.H E.PolynomialRingsNs1248 e E.one_le (by omega) prop_fld_2202
  have sqrtNormIntegralDef := ArtinGaloisNs2684.log_abs_le_lem_158 E.H E.PolynomialRingsNs1248 e E.one_le he1 matrix_linear_eq_lem_6442
  have core_arithmetic_le_lem_1308 := ArtinGaloisNs2684.log_le_lem_124 E.H E.PolynomialRingsNs1248 e E.one_le matrix_linear_eq_lem_6442 h_le_hyp_11648
  unfold IsLogSumLePred2
  push_cast at key l1
  linarith only [key, val_fld_4140, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308]

end AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436
