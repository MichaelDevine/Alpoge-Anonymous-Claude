module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

private theorem log_le_lem_248 (c' : ℕ) {T Θ IsMatrixLinearNePred4 : ℝ} (hΘ : 100 ≤ Θ)
    (deriv_coeff_nat_deg_le_lem_6 : Θ ^ (4000 * (c' + 1)) ≤ T) (hR : 1 ≤ IsMatrixLinearNePred4) (diff_on_diff_exists_lem_8 : Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2) :
    ∃ Q : ℕ, 1 ≤ Q ∧ IsMatrixLinearNePred4 * T ^ c' ≤ Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ T ^ (1 / 1000 : ℝ) / 2 := by
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have val_fld_5822 : 1 ≤ T := le_trans (one_le_pow₀ h_le_hyp_10286) deriv_coeff_nat_deg_le_lem_6
  have val_fld_2864 : 0 < T := by linarith
  set s := T ^ (1 / 2000 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos val_fld_2864 _
  have h_step_hyp_55768 : Θ ^ (2 * (c' + 1)) ≤ s := by
    have h1 : (Θ ^ (2 * (c' + 1))) ^ (2000 : ℕ) ≤ T := by
      rw [← pow_mul]; convert deriv_coeff_nat_deg_le_lem_6 using 2; ring
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ((2000 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
    rw [hs]; convert h2 using 2; norm_num
  have matrix_linear_exists_of_surj_lem : (4000 : ℝ) * (c' + 1) ≤ s := by
    have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 9999) (c' + 1)
    have h_le_hyp_11280 : (10000 : ℝ) ^ (c' + 1) ≤ Θ ^ (2 * (c' + 1)) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith) _
    norm_num at hb
    have hc : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
    nlinarith
  have h_le_hyp_2356 : Θ ^ 2 ≤ s := le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by omega)) h_step_hyp_55768
  have h_step_hyp_59286 : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos hs0]
  have h_log_height_hyp_12 : Real.log T = 2000 * Real.log s := by
    rw [hs, Real.log_rpow val_fld_2864]; ring
  have hc : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
  set B := s * (1 + 2000 * c') with hB
  set X := max (IsMatrixLinearNePred4 * T ^ c') (Real.exp s) with hX
  have hX1 : 1 ≤ X := le_max_of_le_right (Real.one_le_exp hs0.le)
  have hXB : X ≤ Real.exp B := by
    refine max_le ?_ (Real.exp_le_exp.mpr (by nlinarith))
    have h_step_hyp_14068 : 0 < IsMatrixLinearNePred4 := by linarith
    have e1 : IsMatrixLinearNePred4 * T ^ c' = Real.exp (Real.log IsMatrixLinearNePred4 + c' * Real.log T) := by
      rw [Real.exp_add, Real.exp_log h_step_hyp_14068, Real.exp_nat_mul, Real.exp_log val_fld_2864]
    rw [e1, Real.exp_le_exp, h_log_height_hyp_12]
    nlinarith
  have h_le_hyp_3318 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have h_le_hyp_5894 : (⌈X⌉₊ : ℝ) ≤ 2 * X := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ X); linarith
  have h_lt_hyp_742 : (0 : ℝ) < ⌈X⌉₊ := by linarith
  refine ⟨⌈X⌉₊, ?_, le_trans (le_max_left _ _) h_le_hyp_3318, ?_, ?_⟩
  · exact_mod_cast (le_trans hX1 h_le_hyp_3318)
  · rw [← Real.log_exp s]
    exact Real.log_le_log (Real.exp_pos s) (le_trans (le_max_right _ _) h_le_hyp_3318)
  · have det_eq_lem_132 : T ^ (1 / 1000 : ℝ) = s ^ 2 := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
    have hl : Real.log (⌈X⌉₊ : ℝ) ≤ Real.log 2 + B := by
      calc Real.log (⌈X⌉₊ : ℝ) ≤ Real.log (2 * Real.exp B) :=
            Real.log_le_log h_lt_hyp_742 (by linarith)
        _ = Real.log 2 + B := by rw [Real.log_mul (by norm_num) (Real.exp_pos B).ne', Real.log_exp]
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [det_eq_lem_132]
    have hm := mul_le_mul_of_nonneg_left matrix_linear_exists_of_surj_lem hs0.le
    nlinarith

theorem log_exists_lem_66 (hH : IsExpGaloisExistsPred) (c' : ℕ) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422),
    ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    (∀ (α : MatrixLinearNs1586 κ m) (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q →
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.ConvexMeasureNs1206 sc Q (IsSumZmodLePred g i₀ kl val_fld_1420 α))) →
    ∀ IsMatrixLinearNePred4 : ℝ, 1 ≤ IsMatrixLinearNePred4 → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∃ (Q : ℕ) (_ : NeZero Q), IsMatrixLinearNePred4 * sc.T ^ c' ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 ∧
      Nonempty (∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc Q (IsSumZmodLePred g i₀ kl val_fld_1420 α)) := by
  refine ⟨0, 4000 * (c' + 1), ?_⟩
  intro w sc g _ ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS h_step_hyp_23306 IsMatrixLinearNePred4 hR diff_on_diff_exists_lem_8
  obtain ⟨Q, h_step_hyp_9322, hQR, h_step_hyp_20778, h_log_le_hyp_132⟩ := log_le_lem_248 c' hS.core_arithmetic_le_lem_686 hS.prop_fld_538 hR diff_on_diff_exists_lem_8
  have : NeZero Q := ⟨by omega⟩
  have h_lt_hyp_1728 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith [sc.artin_galois_le_lem_1846]) _
  have h_log_hyp_216 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  exact ⟨Q, inferInstance, hQR, h_log_le_hyp_132, ⟨fun α => (h_step_hyp_23306 α Q h_step_hyp_20778 h_log_hyp_216).some⟩⟩

end ArtinDedekindLSeries.Filter
