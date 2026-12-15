module
public import Proofs.AbelianHeights.CoreArithmeticNs3564FinrankMatrixPrime
public import Proofs.ComplexAnalytic.CoreArithmeticNs690ComplexAnalyticEq
public import Proofs.AbelianHeights.AbelianHeightsNs562DerivEq598

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564

theorem abelian_heights_eq_lem_356 : IsExpNormAbsNeZeroPred := by
  intro Λ
  have ha : Λ.ω₂ / 2 ∉ Λ.lattice := Λ.ω₂_div_two_notMem_lattice
  have h_step_hyp_34306 : 2 * (Λ.ω₂ / 2) ∈ Λ.lattice := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact Λ.ω₂_mem_lattice
  have zmodDef_48 : 6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2 = 6 * Λ.sumInvPow (Λ.ω₂ / 2) 4 := by
    rw [← CoreArithmeticNs690.deriv_eq_lem_160 Λ _ ha,
      AbelianHeightsNs562.deriv_eq_lem_598 Λ _ ha]
  refine ⟨CoreArithmeticNs690.complex_analytic_ne_zero_lem_40 Λ ha h_step_hyp_34306, fun ht => ?_⟩
  have hb := AbelianHeightsNs562.exp_norm_abs_le_lem_40 Λ ht
  set t := |(Λ.ω₂ / Λ.ω₁).im| with h_step_hyp_45322
  rw [zmodDef_48, norm_mul, neg_mul]
  set A := (‖Λ.ω₁‖ ^ 4)⁻¹ with hA
  set X := Real.exp (-(Real.pi * t)) with hX
  set E := Real.exp (-(2 * Real.pi * t)) with hE
  have h_ne_zero_hyp_1368 : 0 ≤ A := by positivity
  have h_step_hyp_61424 : 0 ≤ X := (Real.exp_pos _).le
  have h_le_hyp_8260 : E ≤ 1 / 20 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) AbelianHeightsNs562.exp_le_lem_164
    nlinarith [Real.pi_pos]
  have hY : (1 - E)⁻¹ ≤ 20 / 19 := by
    have hpos : 0 < 1 - E := by linarith
    have h1 : (1 - E)⁻¹ * (1 - E) = 1 := inv_mul_cancel₀ hpos.ne'
    have h0 : 0 ≤ (1 - E)⁻¹ := inv_nonneg.mpr hpos.le
    nlinarith
  have h_mem_hyp_2608 : 0 ≤ (1 - E)⁻¹ := inv_nonneg.mpr (by linarith)
  have hP : Real.pi ^ 4 ≤ 99 := by
    have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 4
    norm_num at this
    linarith
  have hP0 : 0 ≤ Real.pi ^ 4 := by positivity
  have key : 160 / 3 * Real.pi ^ 4 * (1 - E)⁻¹ ≤ 10 ^ 4 := by
    have := mul_le_mul hP hY h_mem_hyp_2608 (by norm_num)
    nlinarith
  have hnorm : ‖(6 : ℂ)‖ = 6 := by norm_num
  rw [hnorm]
  calc 6 * ‖Λ.sumInvPow (Λ.ω₂ / 2) 4‖ ≤ 6 * (A * (40 / 9 * Real.pi ^ 4) * (2 * (X * (1 - E)⁻¹))) := by
        linarith
    _ = A * X * (160 / 3 * Real.pi ^ 4 * (1 - E)⁻¹) := by ring
    _ ≤ A * X * 10 ^ 4 := mul_le_mul_of_nonneg_left key (mul_nonneg h_ne_zero_hyp_1368 h_step_hyp_61424)
    _ = 10 ^ 4 / ‖Λ.ω₁‖ ^ 4 * X := by rw [hA, div_eq_mul_inv]; ring

end Corollaries.CoreArithmeticNs3564
