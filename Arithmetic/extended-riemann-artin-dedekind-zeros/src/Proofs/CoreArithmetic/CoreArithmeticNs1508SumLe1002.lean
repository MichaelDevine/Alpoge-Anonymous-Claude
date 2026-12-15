module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumLe1002

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs1508

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem sum_le_lem_1002 {Pl : Type} [Fintype Pl] {c : ℕ} (hc : c ≤ 2) (Y : towerBound → Pl → Fin (c + 1)) (hY : Loc Y)
    {J : ℝ} (matrix_eq_zero_lem_168 : 4 ≤ J) (hs : ∀ π, card_abs_prod_le_lem (fun o => Y o π ≠ 0) ≤ 2 / J) :
    H Y ≤ Fintype.card Pl * (10 * Real.log J / J) := by
  classical
  have hloc : ∀ π, Loc fun ω => Y ω π := fun π => Loc.comp hY (fun f => f π)
  have h_lt_hyp_1466 : 0 < J := by linarith
  have matrix_linear_eq_lem_5150 : Real.exp 1 ≤ J := by linarith [Real.exp_one_lt_d9]
  have h_log_le_hyp_8 : 1 ≤ Real.log J := (Real.le_log_iff_exp_le h_lt_hyp_1466).2 matrix_linear_eq_lem_5150
  have h_step_hyp_46074 : ∀ π, H (fun ω => Y ω π) ≤ 10 * Real.log J / J := by
    intro π
    have hF := log_card_ne_lem_2 (hloc π) (0 : Fin (c + 1))
    have hp0 : 0 ≤ card_abs_prod_le_lem (fun ω => Y ω π ≠ 0) := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_le_lem_3616 _
    have hp : card_abs_prod_le_lem (fun ω => Y ω π ≠ 0) ≤ 2 / J := hs π
    have ht : 2 / J ≤ 2⁻¹ := by rw [← one_div, div_le_div_iff₀ h_lt_hyp_1466 (by norm_num)]; linarith
    have matrix_linear_exists_lem_1318 : 0 < 2 / J := by positivity
    have hmono : Real.binEntropy (card_abs_prod_le_lem fun ω => Y ω π ≠ 0) ≤ Real.binEntropy (2 / J) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨matrix_linear_exists_lem_1318.le, ht⟩ hp
    have hcard0 : 0 ≤ Real.log (Fintype.card (Fin (c + 1)) : ℝ) := by
      rw [Fintype.card_fin]; exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos c)
    have hcard : Real.log (Fintype.card (Fin (c + 1)) : ℝ) ≤ Real.log J := by
      rw [Fintype.card_fin]
      have hc' : (c : ℝ) ≤ 2 := by exact_mod_cast hc
      exact Real.log_le_log (by positivity) (by push_cast; linarith)
    have mvpoly_poly_tot_deg_le_lem_206 : card_abs_prod_le_lem (fun ω => Y ω π ≠ 0) * Real.log (Fintype.card (Fin (c + 1)) : ℝ) ≤
        2 / J * Real.log J :=
      mul_le_mul hp hcard hcard0 matrix_linear_exists_lem_1318.le
    have h1t : 0 < 1 - 2 / J := by linarith
    have val_fld_1682 : 1 - (1 - 2 / J)⁻¹ ≤ Real.log (1 - 2 / J) := Real.one_sub_inv_le_log_of_pos h1t
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : -(2 / J) ≤ (1 - 2 / J) * Real.log (1 - 2 / J) := by
      have := mul_le_mul_of_nonneg_left val_fld_1682 h1t.le
      rw [mul_sub, mul_one, mul_inv_cancel₀ h1t.ne'] at this
      linarith
    have hlt : Real.log (2 / J) = Real.log 2 - Real.log J := Real.log_div (by norm_num) h_lt_hyp_1466.ne'
    have h_log_eq_hyp_6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h_step_hyp_27254 : Real.binEntropy (2 / J) ≤ 2 / J * Real.log J + 2 / J := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
      simp only [hlt]
      nlinarith [mul_nonneg matrix_linear_exists_lem_1318.le h_log_eq_hyp_6]
    have hfin : 2 / J * Real.log J + 2 / J + 2 / J * Real.log J ≤ 10 * Real.log J / J := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h_lt_hyp_1466]
      field_simp
      nlinarith
    linarith
  calc H Y ≤ ∑ π, H (fun ω => Y ω π) := AnalyticZeroFree.sum_le_lem_1002 Y hloc
    _ ≤ ∑ h_step_hyp_26946 : Pl, 10 * Real.log J / J := Finset.sum_le_sum fun π _ => h_step_hyp_46074 π
    _ = Fintype.card Pl * (10 * Real.log J / J) := by simp [Finset.sum_const, nsmul_eq_mul]

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs1508
