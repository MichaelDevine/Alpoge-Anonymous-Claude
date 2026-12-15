import Proofs.WittSubspace.WittSubspaceNs908InfPlaceFinrank

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open NumberField Module
open Arithmetic2.E.WittSubspaceNs908 (polynomialRingsDef_150 polynomialRingsDef_1130 polynomialRingsDef_600)

namespace CoreArithmeticNs3384

theorem log_le_lem_98 (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    Real.log y ≤ Real.log c + y / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hc)
  rw [Real.log_div hy.ne' hc.ne'] at h
  linarith

theorem log_le_lem_212 (a X : ℝ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) : a * Real.log X ≤ X - 2 * a := by
  have ha0 : 0 < a := by linarith
  have h_step_hyp_61424 : 0 < X := by nlinarith
  have h1 := log_le_lem_98 X (2 * a) h_step_hyp_61424 (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 * a by linarith)
  have h3 : a * (X / (2 * a)) = X / 2 := by field_simp
  calc a * Real.log X ≤ a * (Real.log (2 * a) + X / (2 * a) - 1) :=
        mul_le_mul_of_nonneg_left h1 ha0.le
    _ = a * Real.log (2 * a) + X / 2 - a := by rw [mul_sub, mul_add, h3, mul_one]
    _ ≤ a * (2 * a - 1) + X / 2 - a := by nlinarith [mul_le_mul_of_nonneg_left h2 ha0.le]
    _ ≤ X - 2 * a := by nlinarith

theorem log_le_of_prime_lem_2 (a X : ℝ) (q : ℕ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) (hq : q.Prime)
    (hqX : (q : ℝ) ≤ 2 * X ^ 10) : a / 10 * Real.log q ≤ X := by
  have h_step_hyp_61424 : 0 < X := by nlinarith
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hl : Real.log q ≤ Real.log 2 + 10 * Real.log X := by
    calc Real.log q ≤ Real.log (2 * X ^ 10) := Real.log_le_log polynomial_rings_eq_lem_1442 hqX
      _ = Real.log 2 + 10 * Real.log X := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hm := log_le_lem_212 a X ha hX
  calc a / 10 * Real.log q ≤ a / 10 * (1 + 10 * Real.log X) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ = a / 10 + a * Real.log X := by ring
    _ ≤ X := by linarith

theorem finrank_log_le_lem_18 (F : Type) [Field F] [NumberField F] (h0 : 0 ≤ discrFinrankLogDef_4 F) :
    Real.log (3 + finrankExpDef F) ≤ 4 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp h0
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) he
  have hpos : 0 < (finrank ℚ F : ℝ) := by linarith
  have hle : 3 + finrankExpDef F ≤ 5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F) := by
    unfold finrankExpDef
    nlinarith
  have h5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    linarith
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  calc Real.log (3 + finrankExpDef F)
        ≤ Real.log (5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F)) :=
        Real.log_le_log (by unfold finrankExpDef; positivity) hle
    _ = Real.log 5 + 2 * Real.log (finrank ℚ F) + discrFinrankLogDef_4 F := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_exp]
        push_cast
        ring
    _ ≤ 4 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) := by linarith

end CoreArithmeticNs3384

open CoreArithmeticNs3384 in
theorem LogPrimeStruct4 : IsLogPrimeLePred4 := by
  intro hT F _ _ k Q' q J hk matrix_eq_zero_lem_168 hq h_le_hyp_12064
  obtain ⟨h_le_hyp_4022, -, hB, hBc, -⟩ := hT F
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_hyp_2760 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ schemes_curves_mem_lem_272
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  set a : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with ha
  have h_step_hyp_42998 : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) = a ^ 2 := by rw [ha]; push_cast; ring
  have polynomial_rings_lt_lem_106 : 10 ^ 4 * (Q' + 1) ≤ a := by rw [ha]; nlinarith
  have h_eq_hyp_1068 : a ^ 2 ≤ J := h_step_hyp_42998 ▸ (hB _).trans matrix_eq_zero_lem_168
  have h_lt_hyp_1466 : 0 < J := by nlinarith
  have mvpoly_poly_supp_mem_lem_114 : ((polynomialRingsDef_1130 k : ℕ) : ℝ) = 4 * k := by simp [polynomialRingsDef_1130]
  have h_le_hyp_1824 : ((polynomialRingsDef_150 k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [polynomialRingsDef_150]
  have h_step_hyp_7792 : (polynomialRingsDef_1130 k : ℝ) * J = 4 * k * J := by rw [mvpoly_poly_supp_mem_lem_114]
  have h_le_hyp_6646 : J ≤ (polynomialRingsDef_1130 k : ℝ) * J := by rw [h_step_hyp_7792]; nlinarith
  have h_eq_hyp_2772 : 4 * a ^ 2 ≤ (polynomialRingsDef_1130 k : ℝ) * J := by rw [h_step_hyp_7792]; nlinarith
  have polynomial_rings_eq_lem_774 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have h_eq_hyp_1326 := log_le_of_prime_lem_2 a ((polynomialRingsDef_1130 k : ℝ) * J) q (by nlinarith) h_eq_hyp_2772 hq h_le_hyp_12064
  have h_eq_hyp_4450 : (polynomialRingsDef_150 k : ℝ) * (Q' + 1) = a / 10 := by rw [h_le_hyp_1824, ha]; ring
  refine ⟨h_lt_hyp_1466, polynomial_rings_eq_lem_774, by rw [h_eq_hyp_4450]; exact h_eq_hyp_1326, ?_, ?_, ?_⟩
  · have h1 : 1000 * (k : ℝ) ^ 8 * Real.log q ≤ 4 * k * J := by
      have hle : 1000 * (k : ℝ) ^ 8 ≤ a / 10 := by rw [ha]; nlinarith
      calc 1000 * (k : ℝ) ^ 8 * Real.log q ≤ a / 10 * Real.log q :=
            mul_le_mul_of_nonneg_right hle polynomial_rings_eq_lem_774.le
        _ ≤ (polynomialRingsDef_1130 k : ℝ) * J := h_eq_hyp_1326
        _ = 4 * k * J := h_step_hyp_7792
    have h2 : 4 * (k : ℝ) * J ≤ 25 * (k : ℝ) ^ 2 * J := by nlinarith
    have h3 : 40 * (k : ℝ) ^ 6 * Real.log q ≤ J := by
      have hpos : 0 < 25 * (k : ℝ) ^ 2 := by positivity
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul_of_pos_left hc hpos
      nlinarith
    rw [polynomialRingsDef_600, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · have hle : (Q' : ℝ) ≤ a / 10 := by rw [ha]; nlinarith
    calc (Q' : ℝ) * Real.log q ≤ a / 10 * Real.log q := mul_le_mul_of_nonneg_right hle polynomial_rings_eq_lem_774.le
      _ ≤ (polynomialRingsDef_1130 k : ℝ) * J := h_eq_hyp_1326
  · have hr := finrank_log_le_lem_18 F h_le_hyp_4022
    have hc := hBc ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) 1 (Nat.one_le_iff_ne_zero.mpr (by positivity))
    rw [h_step_hyp_42998, pow_one] at hc
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have mvpoly_poly_tot_deg_le_lem_206 : 1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F ≤
        (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) := by nlinarith
    have h_step_hyp_51052 : 4 * (Q' : ℝ) ≤ a ^ 2 := by nlinarith
    have hS : 0 ≤ 1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F := by linarith
    calc (Q' : ℝ) * Real.log (3 + finrankExpDef F)
          ≤ Q' * (4 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F)) :=
          mul_le_mul_of_nonneg_left hr h_ne_zero_hyp_604
      _ = 4 * Q' * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) := by ring
      _ ≤ a ^ 2 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) :=
          mul_le_mul h_step_hyp_51052 mvpoly_poly_tot_deg_le_lem_206 hS (by positivity)
      _ ≤ artinGaloisDef_10 ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F := hc
      _ ≤ J := matrix_eq_zero_lem_168
      _ ≤ (polynomialRingsDef_1130 k : ℝ) * J := h_le_hyp_6646

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
