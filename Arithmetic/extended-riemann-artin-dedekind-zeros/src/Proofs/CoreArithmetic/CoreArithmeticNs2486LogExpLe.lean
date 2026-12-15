module
public import Proofs.CoreArithmetic.BaseLogIff2
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred36

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs3710.CoreArithmeticNs2486

open AnalyticZeroFree

theorem log_exp_le_lem_122 (A : ℝ) (hA : 0 ≤ A) : ∃ Q : ℕ, 0 < Q ∧ A ≤ Real.log Q ∧ Real.log Q ≤ A + 1 := by
  have he : 1 ≤ Real.exp A := Real.one_le_exp hA
  refine ⟨⌈Real.exp A⌉₊, Nat.ceil_pos.2 (by linarith), ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le (by have := Nat.le_ceil (Real.exp A); linarith)]
    exact Nat.le_ceil _
  · have h1 : (⌈Real.exp A⌉₊ : ℝ) ≤ Real.exp A * Real.exp 1 := by
      have h2 := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Real.exp A)).le
      have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    rw [Real.log_le_iff_le_exp (by have := Nat.le_ceil (Real.exp A); linarith), Real.exp_add]
    exact h1

theorem core_arithmetic_le_lem_5586 {T Λ S s : ℝ} (hT : 1 ≤ T) (hx : 100 ≤ T ^ (1 / 1000 : ℝ)) (hs0 : 0 ≤ s)
    (hs : s ≤ T ^ (1 / 1000 : ℝ)) (hΛ : Λ ≤ T ^ (1 / 100 : ℝ)) (hS : S ≤ T ^ (1 / 1000 : ℝ)) :
    5 * (Λ * artinGaloisDef_72 ((T ^ 9)⁻¹) S) + 5 * T ^ (-((1 / 3 : ℝ) ^ 3)) + 10 * (T ^ (-((1 / 3 : ℝ) ^ 3)) * s) +
      2 * ((1 + 5) * T ^ (-((1 / 3 : ℝ) ^ 2)) * s) + 2 * (2 / T * s) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
  have val_fld_2864 : 0 < T := by linarith
  have matrix_linear_eq_lem_9940 : T ^ (-((1 / 3 : ℝ) ^ 3)) = T ^ (-(1 / 27 : ℝ)) := by norm_num
  have e2 : T ^ (-((1 / 3 : ℝ) ^ 2)) = T ^ (-(1 / 9 : ℝ)) := by norm_num
  have core_arithmetic_eq_lem_2660 : T ^ (-((1 / 3 : ℝ) ^ 9)) = T ^ (-(1 / 19683 : ℝ)) := by norm_num
  rw [matrix_linear_eq_lem_9940, e2, core_arithmetic_eq_lem_2660]
  have hx0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
  have val_fld_2138 : 0 ≤ T ^ (-(1 / 27 : ℝ)) := Real.rpow_nonneg val_fld_2864.le _
  have val_fld_1674 : T ^ (-(1 / 9 : ℝ)) ≤ T ^ (-(1 / 27 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hinv : 2 / T ≤ 2 * T ^ (-(1 / 27 : ℝ)) := by
    have : T ^ (-1 : ℝ) ≤ T ^ (-(1 / 27 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    rw [Real.rpow_neg_one] at this
    rw [div_eq_mul_inv]
    linarith
  have h_le_hyp_1528 : (T ^ 9)⁻¹ = T ^ (-9 : ℝ) := by
    rw [Real.rpow_neg val_fld_2864.le]
    norm_num
  have hk : artinGaloisDef_72 ((T ^ 9)⁻¹) S ≤ 2 * T ^ (-3 : ℝ) := by
    unfold artinGaloisDef_72
    rw [h_le_hyp_1528]
    have ha : (T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) ≤ T ^ (-6 : ℝ) := by
      rw [← Real.rpow_mul val_fld_2864.le]
      exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    have hb : T ^ (-9 : ℝ) * S ≤ T ^ (-6 : ℝ) := by
      calc T ^ (-9 : ℝ) * S ≤ T ^ (-9 : ℝ) * T ^ (1 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg val_fld_2864.le _)
        _ = T ^ ((-9 : ℝ) + 1 / 1000) := (Real.rpow_add val_fld_2864 _ _).symm
        _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    have hsq : (2 * T ^ (-3 : ℝ)) ^ 2 = 4 * T ^ (-6 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (T ^ (-3 : ℝ)) 2, ← Real.rpow_mul val_fld_2864.le]
      norm_num
    have h2n : 0 ≤ 2 * T ^ (-3 : ℝ) := mul_nonneg (by norm_num) (Real.rpow_nonneg val_fld_2864.le _)
    calc Real.sqrt (3 * (T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-9 : ℝ) * S)
        ≤ Real.sqrt ((2 * T ^ (-3 : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by rw [hsq]; linarith)
      _ = 2 * T ^ (-3 : ℝ) := Real.sqrt_sq h2n
  have core_arithmetic_exists_lem_758 : 0 ≤ artinGaloisDef_72 ((T ^ 9)⁻¹) S := Real.sqrt_nonneg _
  have t1 : Λ * artinGaloisDef_72 ((T ^ 9)⁻¹) S ≤ T ^ (1 / 100 : ℝ) * (2 * T ^ (-3 : ℝ)) :=
    mul_le_mul hΛ hk core_arithmetic_exists_lem_758 (Real.rpow_nonneg val_fld_2864.le _)
  have h_eq_hyp_3670 : 20 * (T ^ (1 / 100 : ℝ) * (2 * T ^ (-3 : ℝ))) ≤ T ^ (-(1 / 19683 : ℝ)) := by
    have hp : T ^ (1 / 100 : ℝ) * T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ) = T ^ ((1 / 100 : ℝ) + -3 + 1 / 1000) := by
      rw [Real.rpow_add val_fld_2864, Real.rpow_add val_fld_2864]
    have hq : T ^ ((1 / 100 : ℝ) + -3 + 1 / 1000) ≤ T ^ (-(1 / 19683 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    have hpos : 0 ≤ T ^ (1 / 100 : ℝ) * T ^ (-3 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg val_fld_2864.le _) (Real.rpow_nonneg val_fld_2864.le _)
    nlinarith
  have matrix_linear_prop_lem_1706 : 62 * (T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ)) ≤ T ^ (-(1 / 19683 : ℝ)) := by
    have hp : T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ) =
        T ^ (-(1 / 27 : ℝ) + 1 / 1000 + 1 / 1000) := by
      rw [Real.rpow_add val_fld_2864, Real.rpow_add val_fld_2864]
    have hq : T ^ (-(1 / 27 : ℝ) + 1 / 1000 + 1 / 1000) ≤ T ^ (-(1 / 19683 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    have hpos : 0 ≤ T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ) := mul_nonneg val_fld_2138 hx0
    nlinarith
  have t2 : T ^ (-(1 / 27 : ℝ)) * s ≤ T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hs val_fld_2138
  have matrix_linear_le_lem_2088 : (1 + 5) * T ^ (-(1 / 9 : ℝ)) * s ≤ 6 * (T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ)) := by
    have := mul_le_mul val_fld_1674 hs hs0 val_fld_2138
    nlinarith
  have matrix_linear_lt_lem_352 : 2 / T * s ≤ 2 * (T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ)) := by
    have := mul_le_mul hinv hs hs0 (mul_nonneg (by norm_num) val_fld_2138)
    nlinarith
  have matrix_linear_eq_lem_12402 : T ^ (-(1 / 27 : ℝ)) ≤ T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ) := by
    nlinarith
  linarith

end ArtinDedekindLSeries.Base.CoreArithmeticNs3710.CoreArithmeticNs2486

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs3710.CoreArithmeticNs2486

open AnalyticZeroFree PlacedTensorLiouville CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.Base

theorem convex_measure_le_lem_1492 {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) {N : ℕ} (hN : N ≠ 0) (h : a ^ N ≤ T) :
    a ≤ T ^ (1 / (N : ℝ)) := by
  rw [← pow_le_pow_iff_left₀ ha (Real.rpow_nonneg hT _) hN, ← Real.rpow_natCast (T ^ (1 / (N : ℝ))),
    ← Real.rpow_mul hT, one_div_mul_cancel (Nat.cast_ne_zero.2 hN), Real.rpow_one]
  exact h

theorem core_arithmetic_eq_lem_19204 (s : ℝ≥0) : 5 * min s (1 / 5) = min 1 (5 * s) := by
  have h5 : (5 : ℝ≥0) * (1 / 5) = 1 := mul_one_div_cancel (by norm_num)
  rcases le_total s (1 / 5) with hs | hs
  · have : 5 * s ≤ 1 := by
      calc 5 * s ≤ 5 * (1 / 5) := by gcongr
        _ = 1 := h5
    rw [min_eq_left hs, min_eq_right this]
  · have : 1 ≤ 5 * s := by
      calc (1 : ℝ≥0) = 5 * (1 / 5) := h5.symm
        _ ≤ 5 * s := by gcongr
    rw [min_eq_right hs, h5, min_eq_left this]

theorem abs_eq_zero_lem_94 (kl val_fld_1420 m i : ℕ) : (IsCoreArithmeticLePred66 kl val_fld_1420 m i).ConvexMeasureSitesNs2 m (-(kl : ℤ)) val_fld_1420 := by
  refine ⟨fun k j j' h_step_hyp_38906 => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · unfold IsCoreArithmeticLePred66
    dsimp only
    split_ifs <;> first | exact le_rfl | exact zero_le | omega | gcongr
  · unfold IsCoreArithmeticLePred66
    split_ifs
    · exact div_le_one_of_le₀ (by exact_mod_cast (show m - i - j ≤ 5 * m by omega)) zero_le
    · exact le_rfl
    · exact zero_le
    · exact zero_le
  · have h0 : m - i - j = 0 := by omega
    have h1 : ¬ j < m := by omega
    simp [IsCoreArithmeticLePred66, h0, h1]
  · unfold IsCoreArithmeticLePred66 at coeff_ne_zero_of_val_lem
    split_ifs at coeff_ne_zero_of_val_lem
    all_goals first | omega | exact absurd rfl coeff_ne_zero_of_val_lem

end ArtinDedekindLSeries.Base.CoreArithmeticNs3710.CoreArithmeticNs2486
