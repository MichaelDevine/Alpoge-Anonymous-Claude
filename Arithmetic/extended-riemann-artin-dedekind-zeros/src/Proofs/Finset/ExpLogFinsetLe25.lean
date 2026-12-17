module

public import Proofs.Measure.MeasureZmodExp8
public import Proofs.Measure.MeasureZmodPrimeLe35

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_5838.ExpLogNs18

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem aux_le_lem_6989 {Pl : Type} [Fintype Pl] {c : ℕ} (hc : c ≤ 2) (Y : aux_sym_1797 → Pl → Fin (c + 1)) (hY : Loc Y)
    {J : ℝ} (aux_sym_5952 : 4 ≤ J) (hs : ∀ π, aux_sym_297 (fun o => Y o π ≠ 0) ≤ 2 / J) :
    H Y ≤ Fintype.card Pl * (10 * Real.log J / J) := by
  classical
  have hloc : ∀ π, Loc fun ω => Y ω π := fun π => Loc.comp hY (fun f => f π)
  have h_step_35628 : 0 < J := by linarith
  have aux_sym_4200 : Real.exp 1 ≤ J := by linarith [Real.exp_one_lt_d9]
  have h_step_365 : 1 ≤ Real.log J := (Real.le_log_iff_exp_le h_step_35628).2 aux_sym_4200
  have h_step_40667 : ∀ π, H (fun ω => Y ω π) ≤ 10 * Real.log J / J := by
    intro π
    have hF := log_card_le_lem_33 (hloc π) (0 : Fin (c + 1))
    have hp0 : 0 ≤ aux_sym_297 (fun ω => Y ω π ≠ 0) := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9130 _
    have hp : aux_sym_297 (fun ω => Y ω π ≠ 0) ≤ 2 / J := hs π
    have ht : 2 / J ≤ 2⁻¹ := by rw [← one_div, div_le_div_iff₀ h_step_35628 (by norm_num)]; linarith
    have aux_sym_9449 : 0 < 2 / J := by positivity
    have hmono : Real.binEntropy (aux_sym_297 fun ω => Y ω π ≠ 0) ≤ Real.binEntropy (2 / J) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨aux_sym_9449.le, ht⟩ hp
    have hcard0 : 0 ≤ Real.log (Fintype.card (Fin (c + 1)) : ℝ) := by
      rw [Fintype.card_fin]; exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos c)
    have hcard : Real.log (Fintype.card (Fin (c + 1)) : ℝ) ≤ Real.log J := by
      rw [Fintype.card_fin]
      have hc' : (c : ℝ) ≤ 2 := by exact_mod_cast hc
      exact Real.log_le_log (by positivity) (by push_cast; linarith)
    have aux_sym_8200 : aux_sym_297 (fun ω => Y ω π ≠ 0) * Real.log (Fintype.card (Fin (c + 1)) : ℝ) ≤
        2 / J * Real.log J :=
      mul_le_mul hp hcard hcard0 aux_sym_9449.le
    have h1t : 0 < 1 - 2 / J := by linarith
    have aux_sym_2961 : 1 - (1 - 2 / J)⁻¹ ≤ Real.log (1 - 2 / J) := Real.one_sub_inv_le_log_of_pos h1t
    have aux_sym_7560 : -(2 / J) ≤ (1 - 2 / J) * Real.log (1 - 2 / J) := by
      have := mul_le_mul_of_nonneg_left aux_sym_2961 h1t.le
      rw [mul_sub, mul_one, mul_inv_cancel₀ h1t.ne'] at this
      linarith
    have hlt : Real.log (2 / J) = Real.log 2 - Real.log J := Real.log_div (by norm_num) h_step_35628.ne'
    have h_step_11388 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h_step_24100 : Real.binEntropy (2 / J) ≤ 2 / J * Real.log J + 2 / J := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
      simp only [hlt]
      nlinarith [mul_nonneg aux_sym_9449.le h_step_11388]
    have hfin : 2 / J * Real.log J + 2 / J + 2 / J * Real.log J ≤ 10 * Real.log J / J := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h_step_35628]
      field_simp
      nlinarith
    linarith
  calc H Y ≤ ∑ π, H (fun ω => Y ω π) := aux_sym_9833.aux_le_lem_6989 Y hloc
    _ ≤ ∑ h_step_23829 : Pl, 10 * Real.log J / J := Finset.sum_le_sum fun π _ => h_step_40667 π
    _ = Fintype.card Pl * (10 * Real.log J / J) := by simp [Finset.sum_const, nsmul_eq_mul]

end aux_sym_10207.aux_sym_5838.ExpLogNs18
