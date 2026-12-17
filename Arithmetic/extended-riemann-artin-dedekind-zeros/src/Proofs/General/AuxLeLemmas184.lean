module
public import Proofs.Measure.MeasureZmodLog14

@[expose] public section

noncomputable section

namespace aux_sym_10207.Base.AuxNs1762

open aux_sym_9833 aux_sym_10207.aux_sym_7357

theorem aux_le_lem_3163 (sc : AuxStruct286) (aux_sym_9897 : auxDef_12108 sc) (ϖ : ℝ) (hϖ : sc.T ≤ ϖ) :
    3 * (4 * aux_decl_302 sc 5 + 20 * aux_decl_302 sc 5 + 100 / ϖ) ≤ aux_decl_302 sc 6 := by
  have aux_sym_4786 : (10 : ℝ) ^ 5000 ≤ sc.T := aux_sym_9897.1
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by positivity) aux_sym_4786
  set u : ℝ := sc.T ^ (1 / 729 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos h_step_41466 _
  have aux_sym_5406 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 729) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_step_41466.le]
    congr 1
    ring
  have h_step_18935 : aux_decl_302 sc 5 = (u ^ 3)⁻¹ := by
    rw [← aux_sym_5406, ← Real.rpow_neg h_step_41466.le]
    unfold aux_decl_302
    norm_num
  have h_step_24773 : aux_decl_302 sc 6 = (u ^ 1)⁻¹ := by
    rw [← aux_sym_5406, ← Real.rpow_neg h_step_41466.le]
    unfold aux_decl_302
    norm_num
  have h_step_73 : sc.T = u ^ 729 := by
    rw [← aux_sym_5406]
    norm_num
  have h_step_45897 : (20 : ℝ) ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h1 : u ^ 729 < 20 ^ 729 := pow_lt_pow_left₀ hlt hu0.le (by norm_num)
    have h2 : (20 : ℝ) ^ 729 ≤ (10 ^ 2) ^ 729 := pow_le_pow_left₀ (by norm_num) (by norm_num) 729
    have h3 : ((10 : ℝ) ^ 2) ^ 729 < 10 ^ 5000 := by
      rw [← pow_mul]
      exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
    have h_step_23329 : sc.T < sc.T :=
      calc sc.T = u ^ 729 := h_step_73
        _ < 20 ^ 729 := h1
        _ ≤ (10 ^ 2) ^ 729 := h2
        _ < 10 ^ 5000 := h3
        _ ≤ sc.T := aux_sym_4786
    exact lt_irrefl _ h_step_23329
  have hu3 : u ^ 3 ≤ ϖ := by
    refine le_trans ?_ hϖ
    rw [h_step_73]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_3275 : 0 < u ^ 3 := by positivity
  have h_step_40367 : 100 / ϖ ≤ 100 * (u ^ 3)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ h_step_3275 hu3) (by norm_num)
  have hu2 : (400 : ℝ) ≤ u ^ 2 := by nlinarith
  have h_step_32498 : (u ^ 2)⁻¹ ≤ (400 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hu2
  have hx : 372 * (u ^ 3)⁻¹ ≤ (u ^ 1)⁻¹ := by
    have e1 : 372 * (u ^ 3)⁻¹ = (372 * (u ^ 2)⁻¹) * (u ^ 1)⁻¹ := by
      rw [show u ^ 3 = u ^ 2 * u ^ 1 by ring, mul_inv]
      ring
    rw [e1]
    have h_step_1689 : 372 * (u ^ 2)⁻¹ ≤ 1 := by
      have : (372 : ℝ) * (400 : ℝ)⁻¹ ≤ 1 := by norm_num
      nlinarith
    calc (372 * (u ^ 2)⁻¹) * (u ^ 1)⁻¹ ≤ 1 * (u ^ 1)⁻¹ :=
          mul_le_mul_of_nonneg_right h_step_1689 (by positivity)
      _ = (u ^ 1)⁻¹ := one_mul _
  rw [h_step_18935, h_step_24773]
  linarith

end aux_sym_10207.Base.AuxNs1762
