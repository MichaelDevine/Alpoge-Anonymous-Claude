module
public import Mathlib
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogAbsLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

namespace AnalyticZeroFree.CombinatoricsGraphNs230

theorem combinatorics_graph_le_lem_1380 {T : ℝ} (hT : 100 ≤ T) :
    3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
      ((T ^ 20)⁻¹ + 2 * coreArithmeticDef_620 (2 * (T ^ 40)⁻¹) (2 * T)) ≤ 1 / (4 * T) := by
  have val_fld_2864 : 0 < T := by linarith
  set t := T⁻¹ with ht
  have matrix_linear_exists_lem_1318 : 0 < t := inv_pos.mpr val_fld_2864
  have h_tendsto_hyp_58 : T * t = 1 := mul_inv_cancel₀ val_fld_2864.ne'
  have core_arithmetic_eq_lem_1284 : t ≤ 1 / 100 := by
    rw [ht, one_div]; exact inv_anti₀ (by norm_num) hT
  have h_val_eq_hyp_8 : t ≤ 1 := by linarith
  have artin_galois_ne_zero_lem_586 : (T ^ 20)⁻¹ = t ^ 20 := (inv_pow T 20).symm
  have h_eq_hyp_9720 : (T ^ 40)⁻¹ = t ^ 40 := (inv_pow T 40).symm
  have hf : coreArithmeticDef_620 (2 * (T ^ 40)⁻¹) (2 * T) ≤ 3 * t ^ 10 := by
    rw [h_eq_hyp_9720]
    have h_eq_hyp_5498 : t ^ 40 ≤ t := by
      simpa using pow_le_pow_of_le_one matrix_linear_exists_lem_1318.le h_val_eq_hyp_8 (by norm_num : 1 ≤ 40)
    have h_eq_hyp_1574 : t ^ 19 ≤ t := by
      simpa using pow_le_pow_of_le_one matrix_linear_exists_lem_1318.le h_val_eq_hyp_8 (by norm_num : 1 ≤ 19)
    apply core_arithmetic_le_lem_862 (by positivity) (by positivity) (by linarith)
    · rw [← pow_mul]
    · have hs : t ^ 20 ≤ √(2 * t ^ 40) := by
        rw [show t ^ 40 = (t ^ 20) ^ 2 by ring]
        calc t ^ 20 = √((t ^ 20) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ √(2 * (t ^ 20) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [pow_pos matrix_linear_exists_lem_1318 20])
      have e : 2 * t ^ 40 * (2 * T) = 4 * t ^ 19 * t ^ 20 * (T * t) := by ring
      rw [e, h_tendsto_hyp_58]
      have : 4 * t ^ 19 ≤ 1 := by linarith
      have h_le_hyp_11598 : 0 ≤ t ^ 20 := by positivity
      nlinarith
  have core_arithmetic_eq_zero_lem_46 : 0 ≤ coreArithmeticDef_620 (2 * (T ^ 40)⁻¹) (2 * T) := Real.sqrt_nonneg _
  have hc1 : T ^ 3 ≤ (⌈T ^ 3⌉₊ : ℝ) := Nat.le_ceil _
  have norm_le_lem_26 : (⌈T ^ 3⌉₊ : ℝ) < T ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have val_fld_5644 : 1 ≤ T ^ 3 := one_le_pow₀ (by linarith)
  push_cast
  have h_le_hyp_6342 : 4 * (2 * T) / (2 * (⌈T ^ 3⌉₊ : ℝ)) ≤ 4 * t ^ 2 := by
    calc 4 * (2 * T) / (2 * (⌈T ^ 3⌉₊ : ℝ)) ≤ 4 * (2 * T) / (2 * T ^ 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = 4 * t ^ 2 := by rw [ht]; field_simp
  have h_step_hyp_36394 : 10 * (2 * (⌈T ^ 3⌉₊ : ℝ)) * (2 * T) * ((T ^ 20)⁻¹ + 2 * coreArithmeticDef_620 (2 * (T ^ 40)⁻¹) (2 * T)) ≤
      80 * t ^ 16 + 480 * t ^ 6 := by
    have hA : 10 * (2 * (⌈T ^ 3⌉₊ : ℝ)) * (2 * T) ≤ 80 * T ^ 4 := by nlinarith
    have hB : (T ^ 20)⁻¹ + 2 * coreArithmeticDef_620 (2 * (T ^ 40)⁻¹) (2 * T) ≤ t ^ 20 + 6 * t ^ 10 := by
      rw [artin_galois_ne_zero_lem_586]; linarith
    have hB0 : 0 ≤ (T ^ 20)⁻¹ + 2 * coreArithmeticDef_620 (2 * (T ^ 40)⁻¹) (2 * T) := by positivity
    calc 10 * (2 * (⌈T ^ 3⌉₊ : ℝ)) * (2 * T) * ((T ^ 20)⁻¹ + 2 * coreArithmeticDef_620 (2 * (T ^ 40)⁻¹) (2 * T))
        ≤ 80 * T ^ 4 * (t ^ 20 + 6 * t ^ 10) := mul_le_mul hA hB hB0 (by positivity)
      _ = 80 * t ^ 16 * (T * t) ^ 4 + 480 * t ^ 6 * (T * t) ^ 4 := by ring
      _ = 80 * t ^ 16 + 480 * t ^ 6 := by rw [h_tendsto_hyp_58]; ring
  have core_arithmetic_eq_lem_23628 : t ^ 6 ≤ t ^ 2 * (1 / 100) ^ 4 := by
    rw [show t ^ 6 = t ^ 2 * t ^ 4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ matrix_linear_exists_lem_1318.le core_arithmetic_eq_lem_1284 4) (by positivity)
  have h_norm_lt_hyp_22 : t ^ 16 ≤ t ^ 6 := pow_le_pow_of_le_one matrix_linear_exists_lem_1318.le h_val_eq_hyp_8 (by norm_num)
  have h_le_hyp_11598 : t ^ 20 ≤ t ^ 6 := pow_le_pow_of_le_one matrix_linear_exists_lem_1318.le h_val_eq_hyp_8 (by norm_num)
  have h2 : t ^ 2 ≤ t * (1 / 100) := by rw [sq]; exact mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_1284 matrix_linear_exists_lem_1318.le
  have hq : 1 / (4 * T) = t / 4 := by rw [ht]; field_simp
  rw [hq]
  linarith [artin_galois_ne_zero_lem_586]

theorem log_sum_le_of_prime_lem_50 {Ps : Finset Nat.Primes} {T : ℝ} (hT : 1 ≤ T) (hPs : ∀ P ∈ Ps, (P : ℝ) ≤ T) :
    ∑ P ∈ Ps, Real.log P ≤ 2 * T ^ 2 := by
  have hcard : (Ps.card : ℝ) ≤ T + 1 := by
    have h1 : Ps.card ≤ (Finset.range (⌊T⌋₊ + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ))
      · intro P hP
        simp only [Finset.coe_range, Set.mem_Iio]
        have := Nat.le_floor (hPs P hP)
        omega
      · intro a _ b _ h
        exact Subtype.ext h
    rw [Finset.card_range] at h1
    have h2 : ((⌊T⌋₊ + 1 : ℕ) : ℝ) ≤ T + 1 := by
      push_cast; linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ T)]
    exact le_trans (by exact_mod_cast h1) h2
  have hle : ∀ P ∈ Ps, Real.log P ≤ T := by
    intro P hP
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    calc Real.log P ≤ Real.log T := Real.log_le_log hP0 (hPs P hP)
      _ ≤ T - 1 := Real.log_le_sub_one_of_pos (by linarith)
      _ ≤ T := by linarith
  calc ∑ P ∈ Ps, Real.log P ≤ Ps.card • T := Finset.sum_le_card_nsmul _ _ _ hle
    _ = Ps.card * T := nsmul_eq_mul _ _
    _ ≤ (T + 1) * T := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ 2 * T ^ 2 := by nlinarith

end AnalyticZeroFree.CombinatoricsGraphNs230
