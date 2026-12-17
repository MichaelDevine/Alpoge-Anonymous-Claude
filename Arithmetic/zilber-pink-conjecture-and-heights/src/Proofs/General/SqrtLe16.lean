module
public import Proofs.Measure.MeasureZmodDist67

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs305.SqrtNs4
open aux_sym_9833

theorem aux_le_lem_4754 {S τ' h : ℝ} (hS : 100 ≤ S) (h_step_13602 : 0 ≤ τ') (hτ : τ' ≤ 5 * S * aux_sym_358 S)
    (hh₀ : 0 ≤ h) (hh : h ≤ S) : 4 * S * S * aux_sym_406 τ' h ≤ S⁻¹ ^ 4 := by
  have hSp : 0 < S := by linarith
  set u := S⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hSp
  have hu1 : u ≤ 1 / 100 := by rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hS)
  have h_step_13458 : S = u⁻¹ := by rw [hu, inv_inv]
  have h_step_11749 : τ' ≤ u ^ 16 * (5 * u ^ 3) := by
    have : 5 * S * aux_sym_358 S = u ^ 16 * (5 * u ^ 3) := by
      rw [aux_sym_358, ← hu, h_step_13458]; field_simp
    linarith
  have hc0 : 0 < 5 * u ^ 3 := by positivity
  have hc1 : 5 * u ^ 3 ≤ 1 / 160000 := by
    calc 5 * u ^ 3 ≤ 5 * (1 / 100) ^ 3 := by gcongr
      _ ≤ 1 / 160000 := by norm_num
  have h_step_36781 : (5 * u ^ 3) ^ ((3 : ℝ) / 4) ≤ 1 / 400 := by
    calc (5 * u ^ 3) ^ ((3 : ℝ) / 4) ≤ (5 * u ^ 3) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge hc0 (by linarith) (by norm_num)
      _ = Real.sqrt (5 * u ^ 3) := by rw [Real.sqrt_eq_rpow]
      _ ≤ 1 / 400 := by
          rw [Real.sqrt_le_left (by norm_num)]
          calc 5 * u ^ 3 ≤ 1 / 160000 := hc1
            _ = (1 / 400) ^ 2 := by norm_num
  have hr : τ' ^ ((3 : ℝ) / 4) ≤ u ^ 12 * (1 / 400) := by
    calc τ' ^ ((3 : ℝ) / 4) ≤ (u ^ 16 * (5 * u ^ 3)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_step_13602 h_step_11749 (by norm_num)
      _ = u ^ 12 * (5 * u ^ 3) ^ ((3 : ℝ) / 4) := by
          rw [Real.mul_rpow (by positivity) hc0.le, ← Real.rpow_natCast u 16, ← Real.rpow_mul hu0.le]
          norm_num
      _ ≤ u ^ 12 * (1 / 400) := by gcongr
  have h_step_7003 : τ' * h ≤ 5 * u ^ 18 := by
    calc τ' * h ≤ u ^ 16 * (5 * u ^ 3) * S := mul_le_mul h_step_11749 hh hh₀ (by positivity)
      _ = 5 * u ^ 18 := by rw [h_step_13458]; field_simp
  have h_step_51393 : u ^ 18 ≤ u ^ 12 / 1000 := by
    have : u ^ 6 ≤ 1 / 1000 := by
      calc u ^ 6 ≤ (1 / 100) ^ 6 := by gcongr
        _ ≤ 1 / 1000 := by norm_num
    have h12 : 0 < u ^ 12 := by positivity
    calc u ^ 18 = u ^ 12 * u ^ 6 := by ring
      _ ≤ u ^ 12 * (1 / 1000) := by gcongr
      _ = u ^ 12 / 1000 := by ring
  have hx : 3 * τ' ^ ((3 : ℝ) / 4) + τ' * h ≤ (u ^ 6 / 4) ^ 2 := by nlinarith [pow_pos hu0 12]
  have hk : aux_sym_406 τ' h ≤ u ^ 6 / 4 := by
    rw [aux_sym_406, Real.sqrt_le_left (by positivity)]
    exact hx
  calc 4 * S * S * aux_sym_406 τ' h ≤ 4 * S * S * (u ^ 6 / 4) := by gcongr
    _ = u ^ 4 := by rw [h_step_13458]; field_simp

end aux_sym_9833.Field.AuxNs305.SqrtNs4
