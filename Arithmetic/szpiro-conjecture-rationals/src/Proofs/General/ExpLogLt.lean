import Proofs.General.ExpLogEnnreal

open Real

namespace aux_sym_5167.AuxNs2379

lemma log_lt_lem_3 (h : ℕ) : (h : ℝ) * log 2 + 1 / 2 < harmonic (2 ^ h) := by
  have hγ := eulerMascheroniConstant_lt_eulerMascheroniSeq' (2 ^ h)
  have h_step_6520 := one_half_lt_eulerMascheroniConstant
  simp only [eulerMascheroniSeq', pow_eq_zero_iff', OfNat.ofNat_ne_zero, ne_eq, false_and,
    ite_false] at hγ
  push_cast at hγ
  rw [Real.log_pow] at hγ
  linarith

lemma exp_log_eq_lem_4 (h : ℕ) : (2 : ℝ) ^ h * exp (-((h : ℝ) + 3) * log 2) = 1 / 8 := by
  have e2 : (2 : ℝ) ^ h = exp (h * log 2) := by rw [exp_nat_mul, exp_log two_pos]
  have aux_sym_8291 : (3 : ℝ) * log 2 = log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [e2, ← exp_add, show (h : ℝ) * log 2 + -((h : ℝ) + 3) * log 2 = -(3 * log 2) by ring, aux_sym_8291,
    exp_neg, exp_log (by norm_num)]
  norm_num

lemma exp_log_le_lem_77 : exp (-log 2 / 4) ≤ 0.8409 := by
  have hpos := exp_pos (-log 2 / 4)
  have h4 : exp (-log 2 / 4) ^ 4 = 1 / 2 := by
    rw [← exp_nat_mul, show ((4 : ℕ) : ℝ) * (-log 2 / 4) = -log 2 by push_cast; ring, exp_neg,
      exp_log two_pos]
    norm_num
  by_contra hlt
  replace hlt := not_le.mp hlt
  have : (0.8409 : ℝ) ^ 4 < exp (-log 2 / 4) ^ 4 := by gcongr
  rw [h4] at this
  norm_num at this

lemma log_le_lem_12 : -log (1 - exp (-log 2 / 4)) ≤ 3 * log 2 - 0.2143 := by
  have ha := exp_log_le_lem_77
  have hu : (0.1591 : ℝ) ≤ 1 - exp (-log 2 / 4) := by linarith
  have h_step_4220 : 0 < 1 - exp (-log 2 / 4) := by linarith
  have hinv : (8 * (1 - exp (-log 2 / 4)))⁻¹ ≤ (8 * (0.1591 : ℝ))⁻¹ := by gcongr
  have aux_sym_5417 := log_le_sub_one_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 8 * (1 - exp (-log 2 / 4))))
  rw [log_inv, log_mul (by norm_num) h_step_4220.ne', show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at aux_sym_5417
  norm_num at hinv aux_sym_5417 ⊢
  linarith

theorem aux_lem_19620 : logDef_83 := by
  intro h t ht
  have hl : 0 < log 2 := log_pos one_lt_two
  have h_step_41115 := log_two_lt_d9
  have aux_sym_9449 : (5 : ℝ) ≤ t := by exact_mod_cast ht
  set ℓ := log 2 with hℓ
  have hD : -((4 * t * (h + 3) : ℕ) : ℝ) / (4 * t / ℓ) = -((h : ℝ) + 3) * ℓ := by
    field_simp; push_cast; ring
  have hi : -((t : ℕ) : ℝ) / (4 * t / ℓ) = -ℓ / 4 := by field_simp
  have hTi : 4 * (t : ℝ) / ℓ / t = 4 / ℓ := by field_simp
  have hH := log_lt_lem_3 h
  have hx := log_le_lem_12
  set s := ℓ⁻¹ with hs
  have h_step_3831 : s * ℓ = 1 := inv_mul_cancel₀ hl.ne'
  have hs0 : 1.44269 ≤ s := by
    rw [hs, le_inv_comm₀ (by norm_num) hl]; norm_num at h_step_41115 ⊢; linarith
  have hT : 4 * (t : ℝ) / ℓ = 4 * t * s := by rw [hs]; ring
  have hA : 4 * (t : ℝ) * s * (harmonic (2 ^ h) : ℝ) ≥ 4 * t * h + 2 * t * s := by
    have : 4 * (t : ℝ) * s * ((harmonic (2 ^ h) : ℝ) - (h * ℓ + 1 / 2)) ≥ 0 :=
      mul_nonneg (by positivity) (by linarith)
    have e : 4 * (t : ℝ) * s * ((harmonic (2 ^ h) : ℝ) - (h * ℓ + 1 / 2)) =
        4 * t * s * (harmonic (2 ^ h) : ℝ) - (4 * t * h + 2 * t * s) := by
      linear_combination (-4 * (t : ℝ) * h) * h_step_3831
    linarith
  have hB : 4 * (t : ℝ) * s * (-log (1 - exp (-ℓ / 4))) ≤ 12 * t - 0.8572 * t * s := by
    have : 4 * (t : ℝ) * s * (-log (1 - exp (-ℓ / 4)) - (3 * ℓ - 0.2143)) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity); linarith
    have e : 4 * (t : ℝ) * s * (-log (1 - exp (-ℓ / 4)) - (3 * ℓ - 0.2143)) =
        4 * t * s * (-log (1 - exp (-ℓ / 4))) - (12 * t - 0.8572 * t * s) := by
      linear_combination (-12 * (t : ℝ)) * h_step_3831
    linarith
  unfold AuxNs1240 expLogDef_7
  have h_step_21241 : ((2 : ℕ) : ℝ) ^ h * exp (-((h : ℝ) + 3) * ℓ) = 1 / 8 := by
    rw [Nat.cast_two]; exact exp_log_eq_lem_4 h
  rw [hD, hi, hTi, hT, Nat.cast_pow, h_step_21241, show 4 / ℓ = 4 * s by ring]
  have aux_sym_8200 : 0 ≤ (s - 1.44269) * (2.32145 * t - 1.5) := by
    apply mul_nonneg <;> linarith
  push_cast
  nlinarith

end aux_sym_5167.AuxNs2379
