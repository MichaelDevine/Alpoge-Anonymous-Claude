module

public import Proofs.General.LogNnrealLe3
public import Proofs.General.ExpLogSqrt9
public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasurableMeasureExp13

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs4988

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

theorem aux_sym_4228 : ∀ c' : ℕ, ∃ h_step_15061 C₀ : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_41925 Θ : ℝ} {sc : AuxStruct286} {h η : ℝ}
    {M : ℕ} {z : ℝ} (hh : 0 < h) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50), 1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η M →
    100 ≤ z → z ≤ h_step_41925 → sc.n * Real.log sc.Y ≤ z → aux_sym_10207.aux_sym_7899 c' sc (aux_sym_10207.aux_sym_5838.AuxNs5409.expDef_68 hh hη aux_sym_600 0 (AuxNs5455.logDef_54 η)) Θ z := by
  intro c'
  refine ⟨c', 3, fun ce hce => ⟨c' + 1, ?_⟩⟩
  intro B x h_step_41925 Θ sc h η M z hh hη aux_sym_600 hx st hz h_step_51072 hnz
  have hcc : c' ≤ c' + 1 := by omega
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) st.step.ge
  have aux_sym_7601 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_step_36657 (by omega)) st.step.pow_le
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans st.aux_sym_4392.fld_2143
  have h_step_36435 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  set g := aux_sym_10207.aux_sym_5838.AuxNs5409.expDef_68 hh hη aux_sym_600 0 (AuxNs5455.logDef_54 η) with hg
  have hβ : g.β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have h_step_25110 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have h_step_1865 : Real.log 1.8 ≤ 0.8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8)
    linarith
  have h_step_1751 : (0 : ℤ) ≤ AuxNs5455.logDef_54 η - 0 := by
    rw [sub_zero]
    exact Int.ceil_nonneg (div_nonneg h_step_25110.le hη.le)
  have h_step_51392 : ((g.K : ℕ) : ℤ) = AuxNs5455.logDef_54 η := by
    show (((AuxNs5455.logDef_54 η - 0).toNat : ℕ) : ℤ) = _
    rw [Int.toNat_of_nonneg h_step_1751, sub_zero]
  have h_step_11496 : (g.K : ℝ) = ((AuxNs5455.logDef_54 η : ℤ) : ℝ) := by
    have h2 : ((g.K : ℕ) : ℝ) = (((g.K : ℕ) : ℤ) : ℝ) := by norm_cast
    rw [h2, h_step_51392]
  have hK1 : (g.K : ℝ) ≤ Real.log 1.8 / η + 1 := by
    rw [h_step_11496]
    exact (Int.ceil_lt_add_one _).le
  have h_step_27655 : (g.K : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right hK1 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    exact this
  have h_step_32399 : (g.K : ℝ) ≤ Θ := by
    have hinv : η⁻¹ ≤ Θ := st.step.eta
    have h1 : Real.log 1.8 / η = Real.log 1.8 * η⁻¹ := div_eq_mul_inv _ _
    have h2 := mul_le_mul h_step_1865 hinv (inv_nonneg.2 hη.le) (by norm_num)
    have h3 : (100 : ℝ) ≤ Θ := st.step.ge
    linarith
  have h_step_19736 : Real.exp (1 / 50) ≤ 10 / 9 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1 / 50) (by rw [abs_of_pos (by norm_num)]; norm_num)
    linarith [(abs_le.1 h1).2]
  have h_step_34463 : Real.exp (g.K * g.η) ≤ 2 := by
    show Real.exp ((g.K : ℝ) * η) ≤ 2
    have h1 : Real.exp ((g.K : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.2 h_step_27655
    rw [Real.exp_add, Real.exp_log (by norm_num)] at h1
    have h2 : Real.exp η ≤ Real.exp (1 / 50) := Real.exp_le_exp.2 aux_sym_600
    linarith
  have h_step_46863 : (sc.T ^ (c' + 1))⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hcc)
  have h_step_4520 : AuxNs1240 c' sc g := by
    show (_ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨⟨?_, ?_⟩, h_step_32399.trans aux_sym_7601, h_step_34463.trans (by linarith [sc.aux_sym_5686]), ?_, ?_, ?_, st.aux_sym_4392.fld_1650,
      fun P hP => ⟨(st.aux_sym_4392.thin P hP).1, (st.aux_sym_4392.thin P hP).2.trans ?_⟩, st.aux_sym_4392.aux_sym_3345⟩
    · rw [st.aux_sym_4392.aux_sym_3761]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hce)
    · rw [hβ]
      exact st.aux_sym_4392.fld_2017
    · rw [hβ]
      exact (pow_le_pow_right₀ aux_sym_9572 hcc).trans st.aux_sym_4392.fld_2143
    · rw [hβ]
      exact (pow_le_pow_right₀ h_step_36435 hcc).trans st.aux_sym_4392.aux_sym_4805
    · rw [hβ]
      exact (pow_le_pow_right₀ h_step_36435 hcc).trans st.aux_sym_4392.fld_1990
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hn : (sc.n : ℝ) ≤ z := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra aux_sym_8036
      rw [Finset.not_nonempty_iff_eq_empty] at aux_sym_8036
      have h1 := sc.ω.aux_sym_7409
      rw [aux_sym_8036, Finset.sum_empty] at h1
      norm_num at h1
    have h7 : (7 : ℝ) ≤ sc.Y := by
      have h1 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.aux_sym_9979 P hP
      exact le_trans h1 (sc.aux_sym_7862 P hP).2
    have h_step_9279 : Real.exp 1 ≤ 3 := by
      have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1) (by norm_num)
      linarith [(abs_le.1 h1).2]
    have h_step_8188 : 1 ≤ Real.log sc.Y := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log sc.Y := Real.log_le_log (Real.exp_pos 1) (by linarith)
    have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith
  refine ⟨h_step_4520, hz, h_step_51072.trans st.fld_583, (pow_le_pow_right₀ h_step_36657 hcc).trans st.step.pow_le, hn, hnz, h_step_32399, h_step_34463,
    ?_, ?_⟩
  · show η ≤ (z ^ 3)⁻¹
    have h_step_18726 : (0 : ℝ) < z := by linarith
    have h1 : h_step_41925 ^ (-((3 : ℕ) : ℝ)) = (h_step_41925 ^ 3)⁻¹ := by
      rw [Real.rpow_neg (by linarith [st.fld_1884]), Real.rpow_natCast]
    have h2 := st.fld_1681
    rw [h1] at h2
    exact h2.trans (inv_anti₀ (pow_pos h_step_18726 3) (pow_le_pow_left₀ h_step_18726.le h_step_51072 3))
  · rw [hβ]
    exact (pow_le_pow_right₀ h_step_36435 hcc).trans st.aux_sym_4392.fld_2759

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs4988
