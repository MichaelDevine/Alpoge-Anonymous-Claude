import Proofs.NumberField.NumberFieldPolyComplexLe4
import Proofs.NumberField.NumberFieldPolyComplexEqZero
import Proofs.NumberField.NumberFieldPolyComplexEq

noncomputable section

open NumberField Module Polynomial

namespace aux_sym_5167.aux_sym_7962.aux_sym_6479
open aux_sym_279

open AuxNs3844 in
theorem aux_lem_19157 : AuxNs3844 := by
  intro e he
  have hn : 0 < 2 * e := by omega
  obtain ⟨B, hB, hB'⟩ := complex_norm_le_lem_34 hn
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 4 ^ (2 * (2 * e) + 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (2 ^ (2 * e + 1)) ^ (2 * e + 1) := ⟨_, rfl⟩
  have aux_sym_4153 : 1 ≤ a := ha ▸ one_le_pow₀ (by norm_num)
  have hb1 : 1 ≤ b := hb ▸ one_le_pow₀ (one_le_pow₀ one_le_two)
  have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le aux_sym_4153 hb1
  have hle : B ≤ a * b * B := le_mul_of_one_le_left (by linarith) hab
  refine ⟨a * b * B, hB.trans hle, fun t ht => ?_⟩
  have aux_sym_9449 : 0 < t := by linarith
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast aux_sym_9449.ne'
  obtain ⟨z, hz⟩ := complex_prod_eq_lem_8 hn (t : ℂ)
  obtain ⟨h1, h2⟩ := hB' t (hle.trans ht) z hz
  have h3 := norm_finset_mem_lem hn (even_two_mul e) htc hz
  rw [Complex.norm_real, Real.norm_of_nonneg aux_sym_9449.le, ← ha, ← hb] at h3
  have hP : 0 ≤ ∏ i, ∏ j ∈ Finset.Ioi i, ‖complexDef_223 (z i) - complexDef_223 (z j)‖ ^ 2 := by positivity
  have hQ : 0 ≤ ∏ i, ‖((2 * e : ℕ) : ℂ) + 2 * z i - (2 * e : ℕ) * z i ^ 2‖ := by positivity
  have aux_sym_8976 : t ≤ a * b * B * ∏ i, ∏ j ∈ Finset.Ioi i, ‖complexDef_223 (z i) - complexDef_223 (z j)‖ ^ 2 := by
    generalize ∏ i, ∏ j ∈ Finset.Ioi i, ‖complexDef_223 (z i) - complexDef_223 (z j)‖ ^ 2 = P at *
    generalize ∏ i, ‖((2 * e : ℕ) : ℂ) + 2 * z i - (2 * e : ℕ) * z i ^ 2‖ = Q at *
    refine le_of_mul_le_mul_left ?_ aux_sym_9449
    calc t * t = t ^ 2 := (sq t).symm
      _ ≤ B * Q := h1
      _ ≤ B * (b * Q) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hQ hb1) (by linarith)
      _ = t * (a * B * P) := by rw [← h3]; ring
      _ ≤ t * (a * b * B * P) := by gcongr; exact le_mul_of_one_le_right (by linarith) hb1
  refine ⟨fun i => complexDef_223 (z i), prod_eq_of_complex_lem htc hz fun i j hij => ?_, aux_sym_8976, ?_⟩
  · by_contra aux_sym_8036
    have h0 : ‖complexDef_223 (z i) - complexDef_223 (z j)‖ = 0 := norm_eq_zero.2 (sub_eq_zero.2 hij)
    rw [norm_finset_eq_of_complex_lem_3 fun i => complexDef_223 (z i), Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm aux_sym_8036, Finset.mem_univ j⟩) h0)] at aux_sym_8976
    linarith
  · generalize ∏ i, ∏ j ∈ Finset.Ioi i, ‖complexDef_223 (z i) - complexDef_223 (z j)‖ ^ 2 = P at *
    generalize ∏ i, ‖((2 * e : ℕ) : ℂ) + 2 * z i - (2 * e : ℕ) * z i ^ 2‖ = Q at *
    refine le_of_mul_le_mul_left ?_ aux_sym_9449
    calc t * P ≤ t * a * P := by gcongr; exact le_mul_of_one_le_right aux_sym_9449.le aux_sym_4153
      _ = b * Q := h3
      _ ≤ b * (B * t ^ 2) := by gcongr
      _ ≤ a * (b * (B * t ^ 2)) := le_mul_of_one_le_left (by positivity) aux_sym_4153
      _ = t * (a * b * B * t) := by ring

end aux_sym_5167.aux_sym_7962.aux_sym_6479
