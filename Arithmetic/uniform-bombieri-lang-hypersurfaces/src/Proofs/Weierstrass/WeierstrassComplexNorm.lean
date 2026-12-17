module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField6
public import Proofs.Weierstrass.WeierstrassComplexAnalytic3
public import Proofs.Weierstrass.WeierstrassLinearMapComplexEq

@[expose] public section

namespace AuxNs3019.AuxNs6114

theorem aux_lem_3927 : weierstrassNormExpDef := by
  intro Λ
  have ha : Λ.ω₂ / 2 ∉ Λ.lattice := Λ.ω₂_div_two_notMem_lattice
  have h_step_30231 : 2 * (Λ.ω₂ / 2) ∈ Λ.lattice := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact Λ.ω₂_mem_lattice
  have aux_sym_1515 : 6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2 = 6 * Λ.sumInvPow (Λ.ω₂ / 2) 4 := by
    rw [← AuxNs1311.weierstrass_deriv_eq_of_complex_lem_4 Λ _ ha,
      WeierstrassLinearMapNs.deriv_eq_of_complex_lem_22 Λ _ ha]
  refine ⟨AuxNs1311.weierstrass_ne_zero_of_complex_lem Λ ha h_step_30231, fun ht => ?_⟩
  have hb := WeierstrassLinearMapNs.norm_exp_le_lem_41 Λ ht
  set t := |(Λ.ω₂ / Λ.ω₁).im| with h_step_40009
  rw [aux_sym_1515, norm_mul, neg_mul]
  set A := (‖Λ.ω₁‖ ^ 4)⁻¹ with hA
  set X := Real.exp (-(Real.pi * t)) with hX
  set E := Real.exp (-(2 * Real.pi * t)) with hE
  have h_step_37854 : 0 ≤ A := by positivity
  have h_step_54353 : 0 ≤ X := (Real.exp_pos _).le
  have h_step_29637 : E ≤ 1 / 20 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) WeierstrassLinearMapNs.aux_le_lem_2760
    nlinarith [Real.pi_pos]
  have hY : (1 - E)⁻¹ ≤ 20 / 19 := by
    have hpos : 0 < 1 - E := by linarith
    have h1 : (1 - E)⁻¹ * (1 - E) = 1 := inv_mul_cancel₀ hpos.ne'
    have h0 : 0 ≤ (1 - E)⁻¹ := inv_nonneg.mpr hpos.le
    nlinarith
  have h_step_33655 : 0 ≤ (1 - E)⁻¹ := inv_nonneg.mpr (by linarith)
  have hP : Real.pi ^ 4 ≤ 99 := by
    have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 4
    norm_num at this
    linarith
  have hP0 : 0 ≤ Real.pi ^ 4 := by positivity
  have key : 160 / 3 * Real.pi ^ 4 * (1 - E)⁻¹ ≤ 10 ^ 4 := by
    have := mul_le_mul hP hY h_step_33655 (by norm_num)
    nlinarith
  have hnorm : ‖(6 : ℂ)‖ = 6 := by norm_num
  rw [hnorm]
  calc 6 * ‖Λ.sumInvPow (Λ.ω₂ / 2) 4‖ ≤ 6 * (A * (40 / 9 * Real.pi ^ 4) * (2 * (X * (1 - E)⁻¹))) := by
        linarith
    _ = A * X * (160 / 3 * Real.pi ^ 4 * (1 - E)⁻¹) := by ring
    _ ≤ A * X * 10 ^ 4 := mul_le_mul_of_nonneg_left key (mul_nonneg h_step_37854 h_step_54353)
    _ = 10 ^ 4 / ‖Λ.ω₁‖ ^ 4 * X := by rw [hA, div_eq_mul_inv]; ring

end AuxNs3019.AuxNs6114
