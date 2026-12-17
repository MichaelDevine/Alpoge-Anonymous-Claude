import Proofs.NumberField.NumberFieldPlaceMvpoly8

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open NumberField Module
open aux_sym_5167.E.AuxNs5223 (aux_sym_1369 auxDef_12700 auxDef_6706)

namespace AuxNs5761

theorem log_le_lem_42 (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    Real.log y ≤ Real.log c + y / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hc)
  rw [Real.log_div hy.ne' hc.ne'] at h
  linarith

theorem log_le_lem_109 (a X : ℝ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) : a * Real.log X ≤ X - 2 * a := by
  have ha0 : 0 < a := by linarith
  have h_step_54353 : 0 < X := by nlinarith
  have h1 := log_le_lem_42 X (2 * a) h_step_54353 (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 * a by linarith)
  have h3 : a * (X / (2 * a)) = X / 2 := by field_simp
  calc a * Real.log X ≤ a * (Real.log (2 * a) + X / (2 * a) - 1) :=
        mul_le_mul_of_nonneg_left h1 ha0.le
    _ = a * Real.log (2 * a) + X / 2 - a := by rw [mul_sub, mul_add, h3, mul_one]
    _ ≤ a * (2 * a - 1) + X / 2 - a := by nlinarith [mul_le_mul_of_nonneg_left h2 ha0.le]
    _ ≤ X - 2 * a := by nlinarith

theorem log_le_of_prime_lem_3 (a X : ℝ) (q : ℕ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) (hq : q.Prime)
    (hqX : (q : ℝ) ≤ 2 * X ^ 10) : a / 10 * Real.log q ≤ X := by
  have h_step_54353 : 0 < X := by nlinarith
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hl : Real.log q ≤ Real.log 2 + 10 * Real.log X := by
    calc Real.log q ≤ Real.log (2 * X ^ 10) := Real.log_le_log aux_sym_2439 hqX
      _ = Real.log 2 + 10 * Real.log X := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hm := log_le_lem_109 a X ha hX
  calc a / 10 * Real.log q ≤ a / 10 * (1 + 10 * Real.log X) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ = a / 10 + a * Real.log X := by ring
    _ ≤ X := by linarith

theorem finrank_log_le_of_number_field_lem_12 (F : Type) [Field F] [NumberField F] (h0 : 0 ≤ numberFieldFinrankLogDef_102 F) :
    Real.log (3 + aux_sym_91 F) ≤ 4 * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp h0
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) he
  have hpos : 0 < (finrank ℚ F : ℝ) := by linarith
  have hle : 3 + aux_sym_91 F ≤ 5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F) := by
    unfold aux_sym_91
    nlinarith
  have h5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    linarith
  have aux_sym_5417 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  calc Real.log (3 + aux_sym_91 F)
        ≤ Real.log (5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F)) :=
        Real.log_le_log (by unfold aux_sym_91; positivity) hle
    _ = Real.log 5 + 2 * Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_exp]
        push_cast
        ring
    _ ≤ 4 * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) := by linarith

end AuxNs5761

open AuxNs5761 in
theorem aux_lem_27792 : numberFieldPrimeLogDef_5 := by
  intro hT F _ _ k Q' q J hk aux_sym_5952 hq h_step_43330
  obtain ⟨h_step_14704, -, hB, hBc, -⟩ := hT F
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_10197 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ aux_sym_6640
  have h_step_17208 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  set a : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with ha
  have h_step_37978 : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) = a ^ 2 := by rw [ha]; push_cast; ring
  have aux_sym_4153 : 10 ^ 4 * (Q' + 1) ≤ a := by rw [ha]; nlinarith
  have h_step_6214 : a ^ 2 ≤ J := h_step_37978 ▸ (hB _).trans aux_sym_5952
  have h_step_35628 : 0 < J := by nlinarith
  have aux_sym_9897 : ((auxDef_12700 k : ℕ) : ℝ) = 4 * k := by simp [auxDef_12700]
  have h_step_6777 : ((aux_sym_1369 k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [aux_sym_1369]
  have h_step_6856 : (auxDef_12700 k : ℝ) * J = 4 * k * J := by rw [aux_sym_9897]
  have h_step_23792 : J ≤ (auxDef_12700 k : ℝ) * J := by rw [h_step_6856]; nlinarith
  have h_step_15949 : 4 * a ^ 2 ≤ (auxDef_12700 k : ℝ) * J := by rw [h_step_6856]; nlinarith
  have aux_sym_1386 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have h_step_7688 := log_le_of_prime_lem_3 a ((auxDef_12700 k : ℝ) * J) q (by nlinarith) h_step_15949 hq h_step_43330
  have h_step_25545 : (aux_sym_1369 k : ℝ) * (Q' + 1) = a / 10 := by rw [h_step_6777, ha]; ring
  refine ⟨h_step_35628, aux_sym_1386, by rw [h_step_25545]; exact h_step_7688, ?_, ?_, ?_⟩
  · have h1 : 1000 * (k : ℝ) ^ 8 * Real.log q ≤ 4 * k * J := by
      have hle : 1000 * (k : ℝ) ^ 8 ≤ a / 10 := by rw [ha]; nlinarith
      calc 1000 * (k : ℝ) ^ 8 * Real.log q ≤ a / 10 * Real.log q :=
            mul_le_mul_of_nonneg_right hle aux_sym_1386.le
        _ ≤ (auxDef_12700 k : ℝ) * J := h_step_7688
        _ = 4 * k * J := h_step_6856
    have h2 : 4 * (k : ℝ) * J ≤ 25 * (k : ℝ) ^ 2 * J := by nlinarith
    have h3 : 40 * (k : ℝ) ^ 6 * Real.log q ≤ J := by
      have hpos : 0 < 25 * (k : ℝ) ^ 2 := by positivity
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul_of_pos_left hc hpos
      nlinarith
    rw [auxDef_6706, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · have hle : (Q' : ℝ) ≤ a / 10 := by rw [ha]; nlinarith
    calc (Q' : ℝ) * Real.log q ≤ a / 10 * Real.log q := mul_le_mul_of_nonneg_right hle aux_sym_1386.le
      _ ≤ (auxDef_12700 k : ℝ) * J := h_step_7688
  · have hr := finrank_log_le_of_number_field_lem_12 F h_step_14704
    have hc := hBc ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) 1 (Nat.one_le_iff_ne_zero.mpr (by positivity))
    rw [h_step_37978, pow_one] at hc
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have aux_sym_5417 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have aux_sym_8200 : 1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F ≤
        (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) := by nlinarith
    have h_step_45210 : 4 * (Q' : ℝ) ≤ a ^ 2 := by nlinarith
    have hS : 0 ≤ 1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F := by linarith
    calc (Q' : ℝ) * Real.log (3 + aux_sym_91 F)
          ≤ Q' * (4 * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F)) :=
          mul_le_mul_of_nonneg_left hr h_step_17208
      _ = 4 * Q' * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) := by ring
      _ ≤ a ^ 2 * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) :=
          mul_le_mul h_step_45210 aux_sym_8200 hS (by positivity)
      _ ≤ auxDef_26 ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F := hc
      _ ≤ J := aux_sym_5952
      _ ≤ (auxDef_12700 k : ℝ) * J := h_step_23792

end aux_sym_5167.aux_sym_10058.AuxNs5223
