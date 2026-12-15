module

public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmetic1774
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogExpIff

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.ConvexMeasureNs1596

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem matrixLinearDef_604 : ∀ c' : ℕ, ∃ h_step_hyp_17068 C₀ : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_hyp_47426 Θ : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ}
    {M : ℕ} {z : ℝ} (hh : 0 < h) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50), 1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η M →
    100 ≤ z → z ≤ h_step_hyp_47426 → sc.n * Real.log sc.Y ≤ z → ArtinDedekindLSeries.CoreArithmeticNs2922 c' sc (ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (TensorLiouvilleNs168.logDef_38 η)) Θ z := by
  intro c'
  refine ⟨c', 3, fun ce hce => ⟨c' + 1, ?_⟩⟩
  intro B x h_step_hyp_47426 Θ sc h η M z hh hη val_fld_128 hx st hz h_step_hyp_57702 hnz
  have hcc : c' ≤ c' + 1 := by omega
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) st.step.ge
  have prop_fld_1586 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_le_hyp_10286 (by omega)) st.step.pow_le
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans st.prime_val_lt_lem_2.prop_fld_1688
  have h_mem_hyp_2814 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  set g := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (TensorLiouvilleNs168.logDef_38 η) with hg
  have hβ : g.β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have h_log_le_hyp_496 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have h_log_le_hyp_30 : Real.log 1.8 ≤ 0.8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8)
    linarith
  have h_ne_zero_hyp_62 : (0 : ℤ) ≤ TensorLiouvilleNs168.logDef_38 η - 0 := by
    rw [sub_zero]
    exact Int.ceil_nonneg (div_nonneg h_log_le_hyp_496.le hη.le)
  have h_ne_hyp_420 : ((g.K : ℕ) : ℤ) = TensorLiouvilleNs168.logDef_38 η := by
    show (((TensorLiouvilleNs168.logDef_38 η - 0).toNat : ℕ) : ℤ) = _
    rw [Int.toNat_of_nonneg h_ne_zero_hyp_62, sub_zero]
  have h_le_hyp_3118 : (g.K : ℝ) = ((TensorLiouvilleNs168.logDef_38 η : ℤ) : ℝ) := by
    have h2 : ((g.K : ℕ) : ℝ) = (((g.K : ℕ) : ℤ) : ℝ) := by norm_cast
    rw [h2, h_ne_hyp_420]
  have hK1 : (g.K : ℝ) ≤ Real.log 1.8 / η + 1 := by
    rw [h_le_hyp_3118]
    exact (Int.ceil_lt_add_one _).le
  have h_le_hyp_7728 : (g.K : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right hK1 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    exact this
  have h_le_hyp_9086 : (g.K : ℝ) ≤ Θ := by
    have hinv : η⁻¹ ≤ Θ := st.step.eta
    have h1 : Real.log 1.8 / η = Real.log 1.8 * η⁻¹ := div_eq_mul_inv _ _
    have h2 := mul_le_mul h_log_le_hyp_30 hinv (inv_nonneg.2 hη.le) (by norm_num)
    have h3 : (100 : ℝ) ≤ Θ := st.step.ge
    linarith
  have h_exp_hyp_64 : Real.exp (1 / 50) ≤ 10 / 9 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1 / 50) (by rw [abs_of_pos (by norm_num)]; norm_num)
    linarith [(abs_le.1 h1).2]
  have h_log_le_hyp_678 : Real.exp (g.K * g.η) ≤ 2 := by
    show Real.exp ((g.K : ℝ) * η) ≤ 2
    have h1 : Real.exp ((g.K : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.2 h_le_hyp_7728
    rw [Real.exp_add, Real.exp_log (by norm_num)] at h1
    have h2 : Real.exp η ≤ Real.exp (1 / 50) := Real.exp_le_exp.2 val_fld_128
    linarith
  have h_cont_hyp_236 : (sc.T ^ (c' + 1))⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hcc)
  have h_card_lt_hyp : ConvexMeasureNs326 c' sc g := by
    show (_ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨⟨?_, ?_⟩, h_le_hyp_9086.trans prop_fld_1586, h_log_le_hyp_678.trans (by linarith [sc.artin_galois_le_lem_1846]), ?_, ?_, ?_, st.prime_val_lt_lem_2.prop_fld_1294,
      fun P hP => ⟨(st.prime_val_lt_lem_2.thin P hP).1, (st.prime_val_lt_lem_2.thin P hP).2.trans ?_⟩, st.prime_val_lt_lem_2.artin_galois_le_lem_1012⟩
    · rw [st.prime_val_lt_lem_2.polynomial_rings_iff_lem_178]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hce)
    · rw [hβ]
      exact st.prime_val_lt_lem_2.prop_fld_1580
    · rw [hβ]
      exact (pow_le_pow_right₀ val_fld_5822 hcc).trans st.prime_val_lt_lem_2.prop_fld_1688
    · rw [hβ]
      exact (pow_le_pow_right₀ h_mem_hyp_2814 hcc).trans st.prime_val_lt_lem_2.convex_measure_le_lem_1784
    · rw [hβ]
      exact (pow_le_pow_right₀ h_mem_hyp_2814 hcc).trans st.prime_val_lt_lem_2.prop_fld_1558
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hn : (sc.n : ℝ) ≤ z := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra coeff_ne_zero_of_val_lem
      rw [Finset.not_nonempty_iff_eq_empty] at coeff_ne_zero_of_val_lem
      have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
      rw [coeff_ne_zero_of_val_lem, Finset.sum_empty] at h1
      norm_num at h1
    have h7 : (7 : ℝ) ≤ sc.Y := by
      have h1 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prop_fld_2172 P hP
      exact le_trans h1 (sc.computable_exists_lem_38 P hP).2
    have h_eq_hyp_1590 : Real.exp 1 ≤ 3 := by
      have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1) (by norm_num)
      linarith [(abs_le.1 h1).2]
    have h_log_hyp_74 : 1 ≤ Real.log sc.Y := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log sc.Y := Real.log_le_log (Real.exp_pos 1) (by linarith)
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith
  refine ⟨h_card_lt_hyp, hz, h_step_hyp_57702.trans st.prop_fld_430, (pow_le_pow_right₀ h_le_hyp_10286 hcc).trans st.step.pow_le, hn, hnz, h_le_hyp_9086, h_log_le_hyp_678,
    ?_, ?_⟩
  · show η ≤ (z ^ 3)⁻¹
    have h_step_hyp_21172 : (0 : ℝ) < z := by linarith
    have h1 : h_step_hyp_47426 ^ (-((3 : ℕ) : ℝ)) = (h_step_hyp_47426 ^ 3)⁻¹ := by
      rw [Real.rpow_neg (by linarith [st.prop_fld_1494]), Real.rpow_natCast]
    have h2 := st.prop_fld_1322
    rw [h1] at h2
    exact h2.trans (inv_anti₀ (pow_pos h_step_hyp_21172 3) (pow_le_pow_left₀ h_step_hyp_21172.le h_step_hyp_57702 3))
  · rw [hβ]
    exact (pow_le_pow_right₀ h_mem_hyp_2814 hcc).trans st.prime_val_lt_lem_2.prop_fld_2206

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.ConvexMeasureNs1596
