module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Polynomial.PolyMatrixDet56

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem aux_le_lem_6355 (ε : ℝ) (κ m : ℕ) (hε : 0 < ε) (h_step_13647 : ε ≤ 1 / 10) (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊) (hm : 1 ≤ m) :
    25 ≤ 5 * κ * (aux_sym_7106 m : ℝ) * ε / 2 := by
  have hκ' : ε⁻¹ ^ 2 ≤ (κ : ℝ) := hκ ▸ Nat.le_ceil _
  have hN : (1 : ℝ) ≤ (aux_sym_7106 m : ℝ) := by
    have h : 1 ≤ aux_sym_7106 m := by
      unfold aux_sym_7106
      exact Nat.choose_pos (by omega)
    exact_mod_cast h
  have aux_sym_8999 : 0 < ε⁻¹ := inv_pos.mpr hε
  have h1 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have hinv : 10 ≤ ε⁻¹ := by nlinarith
  have h_step_44190 : 10 ≤ (κ : ℝ) * ε := by
    have h2 : ε⁻¹ ^ 2 * ε = ε⁻¹ := by
      rw [pow_two, mul_assoc, inv_mul_cancel₀ hε.ne', mul_one]
    have h3 : ε⁻¹ ^ 2 * ε ≤ (κ : ℝ) * ε := mul_le_mul_of_nonneg_right hκ' hε.le
    linarith
  have h4 : 10 * 1 ≤ ((κ : ℝ) * ε) * (aux_sym_7106 m : ℝ) :=
    mul_le_mul h_step_44190 hN (by norm_num) (by linarith)
  have h5 : 5 * (κ : ℝ) * (aux_sym_7106 m : ℝ) * ε / 2 = 5 / 2 * (((κ : ℝ) * ε) * (aux_sym_7106 m : ℝ)) := by ring
  rw [h5]
  linarith

theorem aux_le_lem_389 (a b : ℕ) : ∃ c : ℕ, ∀ (sc : AuxStruct286) (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    aux_sym_7357.aux_decl_302 sc 5 * (1 + Θ ^ a + 2 * Θ ^ b) ≤ 1 := by
  refine ⟨243 * (a + b + 2), fun sc Θ hΘ hT => ?_⟩
  have aux_sym_4786 : 0 < sc.T := by linarith [sc.aux_sym_5686]
  have h_step_23845 : 0 < Θ := by linarith
  have h_step_36657 : 1 ≤ Θ := by linarith
  have hX : 1 + Θ ^ a + 2 * Θ ^ b ≤ Θ ^ (a + b + 2) := by
    have ha : Θ ^ a ≤ Θ ^ (a + b) := pow_le_pow_right₀ h_step_36657 (by omega)
    have hb : Θ ^ b ≤ Θ ^ (a + b) := pow_le_pow_right₀ h_step_36657 (by omega)
    have h1 : 1 ≤ Θ ^ (a + b) := one_le_pow₀ h_step_36657
    have hsq : (4 : ℝ) ≤ Θ ^ 2 := by nlinarith
    have h2 : Θ ^ (a + b + 2) = Θ ^ (a + b) * Θ ^ 2 := pow_add _ _ _
    have h3 : Θ ^ (a + b) * 4 ≤ Θ ^ (a + b) * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by linarith)
    linarith
  have aux_sym_5102 : Θ ^ (a + b + 2) ≤ sc.T ^ ((1 : ℝ) / 243) := by
    have h : Θ ^ (a + b + 2) = (Θ ^ (243 * (a + b + 2))) ^ ((1 : ℝ) / 243) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h_step_23845.le]
      congr 1
      push_cast
      ring
    rw [h]
    exact Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have hpos : 0 < sc.T ^ ((1 : ℝ) / 243) := Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_1806 : aux_sym_7357.aux_decl_302 sc 5 = (sc.T ^ ((1 : ℝ) / 243))⁻¹ := by
    unfold aux_sym_7357.aux_decl_302
    rw [show ((1 : ℝ) / 3) ^ 5 = 1 / 243 by norm_num, Real.rpow_neg aux_sym_4786.le]
  rw [h_step_1806, inv_mul_le_iff₀ hpos, mul_one]
  linarith

end aux_sym_10207.Filter
