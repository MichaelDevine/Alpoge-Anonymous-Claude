import Proofs.CoreArithmetic.MatrixLinearNs1664NormLe142
import Proofs.CombinatoricsGraph.MatrixLinearNs1664CombinatoricsGraphEq
import Proofs.CombinatoricsGraph.MatrixLinearNs1664NormEq110

noncomputable section

open NumberField Module Polynomial

namespace Arithmetic2.MilnorWood.MatrixLinearNs1664
open MatrixLinearNs110

open CoreArithmeticNs2246 in
theorem core_arithmetic_lt_lem_516 : CoreArithmeticNs2246 := by
  intro e he
  have hn : 0 < 2 * e := by omega
  obtain ⟨B, hB, hB'⟩ := norm_prod_le_lem_6 hn
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 4 ^ (2 * (2 * e) + 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (2 ^ (2 * e + 1)) ^ (2 * e + 1) := ⟨_, rfl⟩
  have polynomial_rings_lt_lem_106 : 1 ≤ a := ha ▸ one_le_pow₀ (by norm_num)
  have hb1 : 1 ≤ b := hb ▸ one_le_pow₀ (one_le_pow₀ one_le_two)
  have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le polynomial_rings_lt_lem_106 hb1
  have hle : B ≤ a * b * B := le_mul_of_one_le_left (by linarith) hab
  refine ⟨a * b * B, hB.trans hle, fun t ht => ?_⟩
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast matrix_linear_exists_lem_1318.ne'
  obtain ⟨z, hz⟩ := prod_eq_lem_422 hn (t : ℂ)
  obtain ⟨h1, h2⟩ := hB' t (hle.trans ht) z hz
  have h3 := norm_prod_mem_lem_8 hn (even_two_mul e) htc hz
  rw [Complex.norm_real, Real.norm_of_nonneg matrix_linear_exists_lem_1318.le, ← ha, ← hb] at h3
  have hP : 0 ≤ ∏ i, ∏ j ∈ Finset.Ioi i, ‖IsProdExistsPred2 (z i) - IsProdExistsPred2 (z j)‖ ^ 2 := by positivity
  have hQ : 0 ≤ ∏ i, ‖((2 * e : ℕ) : ℂ) + 2 * z i - (2 * e : ℕ) * z i ^ 2‖ := by positivity
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : t ≤ a * b * B * ∏ i, ∏ j ∈ Finset.Ioi i, ‖IsProdExistsPred2 (z i) - IsProdExistsPred2 (z j)‖ ^ 2 := by
    generalize ∏ i, ∏ j ∈ Finset.Ioi i, ‖IsProdExistsPred2 (z i) - IsProdExistsPred2 (z j)‖ ^ 2 = P at *
    generalize ∏ i, ‖((2 * e : ℕ) : ℂ) + 2 * z i - (2 * e : ℕ) * z i ^ 2‖ = Q at *
    refine le_of_mul_le_mul_left ?_ matrix_linear_exists_lem_1318
    calc t * t = t ^ 2 := (sq t).symm
      _ ≤ B * Q := h1
      _ ≤ B * (b * Q) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hQ hb1) (by linarith)
      _ = t * (a * B * P) := by rw [← h3]; ring
      _ ≤ t * (a * b * B * P) := by gcongr; exact le_mul_of_one_le_right (by linarith) hb1
  refine ⟨fun i => IsProdExistsPred2 (z i), prod_eq_of_inj_lem_4 htc hz fun i j hij => ?_, polynomial_rings_le_of_mvpoly_poly_lem_152, ?_⟩
  · by_contra coeff_ne_zero_of_val_lem
    have h0 : ‖IsProdExistsPred2 (z i) - IsProdExistsPred2 (z j)‖ = 0 := norm_eq_zero.2 (sub_eq_zero.2 hij)
    rw [norm_prod_mem_lem_10 fun i => IsProdExistsPred2 (z i), Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm coeff_ne_zero_of_val_lem, Finset.mem_univ j⟩) h0)] at polynomial_rings_le_of_mvpoly_poly_lem_152
    linarith
  · generalize ∏ i, ∏ j ∈ Finset.Ioi i, ‖IsProdExistsPred2 (z i) - IsProdExistsPred2 (z j)‖ ^ 2 = P at *
    generalize ∏ i, ‖((2 * e : ℕ) : ℂ) + 2 * z i - (2 * e : ℕ) * z i ^ 2‖ = Q at *
    refine le_of_mul_le_mul_left ?_ matrix_linear_exists_lem_1318
    calc t * P ≤ t * a * P := by gcongr; exact le_mul_of_one_le_right matrix_linear_exists_lem_1318.le polynomial_rings_lt_lem_106
      _ = b * Q := h3
      _ ≤ b * (B * t ^ 2) := by gcongr
      _ ≤ a * (b * (B * t ^ 2)) := le_mul_of_one_le_left (by positivity) polynomial_rings_lt_lem_106
      _ = t * (a * b * B * t) := by ring

end Arithmetic2.MilnorWood.MatrixLinearNs1664
