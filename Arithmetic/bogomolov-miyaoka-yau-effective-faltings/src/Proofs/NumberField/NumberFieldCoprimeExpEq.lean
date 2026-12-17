import Proofs.NumberField.NumberFieldIdealPrime

namespace aux_sym_5167.E.AuxNs377

theorem aux_eq_lem_9136 (x : ℚ) : aux_sym_4157.ht x = Real.log ((max x.num.natAbs x.den : ℕ) : ℝ) := by
  rw [aux_sym_4157.ht, Module.finrank_self, Nat.cast_one, div_one, ← Rat.mulHeight₁_eq_max]
  rfl

theorem aux_lem_18489 : coprimeLogDef_3 := by
  intro a b c ha hb hab habc
  subst habc
  have hac : Nat.Coprime a (a + b) := Nat.coprime_self_add_right.2 hab
  have hc0 : (0 : ℤ) < ((a + b : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < a + b)
  have hcop : Nat.Coprime ((a : ℤ)).natAbs (((a + b : ℕ) : ℤ)).natAbs := by
    rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hac
  have hx : ((a : ℚ) / ((a + b : ℕ) : ℚ)) = (((a : ℤ) : ℚ) / (((a + b : ℕ) : ℤ) : ℚ)) := by
    push_cast; rfl
  have hnum : ((a : ℚ) / ((a + b : ℕ) : ℚ)).num = (a : ℤ) := by
    rw [hx]; exact Rat.num_div_eq_of_coprime hc0 hcop
  have hden : ((((a : ℚ) / ((a + b : ℕ) : ℚ)).den : ℕ) : ℤ) = ((a + b : ℕ) : ℤ) := by
    rw [hx]; exact Rat.den_div_eq_of_coprime hc0 hcop
  have h_step_33510 : ((a : ℚ) / ((a + b : ℕ) : ℚ)).den = a + b := by exact_mod_cast hden
  rw [aux_eq_lem_9136, hnum, h_step_33510, Int.natAbs_natCast, max_eq_right (by omega)]

theorem aux_le_lem_6782 (m : ℕ) : 1 ≤ aux_sym_4157.aux_sym_9553 m := by
  unfold aux_sym_4157.aux_sym_9553
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

theorem exp_le_lem_262 (A : ℕ) : Real.exp (A : ℝ) ≤ (3 : ℝ) ^ A := by
  have h1 : Real.exp (A : ℝ) = Real.exp 1 ^ A := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [h1]
  have h2 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; linarith
  exact pow_le_pow_left₀ (Real.exp_pos 1).le h2 A

theorem aux_lem_6470 : auxDef_7632 := by
  intro h_step_42719 aux_sym_3331 ε A hε h_step_31185 a b c ha hb hab habc
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have hx0 : ((a : ℚ) / c) ≠ 0 := div_ne_zero (by exact_mod_cast ha.ne') hc0
  have hx1 : ((a : ℚ) / c) ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hc0] at h
    have : a = c := by exact_mod_cast h
    omega
  have h := h_step_31185 ℚ (Module.finrank_self ℚ) ((a : ℚ) / c) hx0 hx1
  have hd : Real.log |((NumberField.discr ℚ : ℤ) : ℝ)| = 0 := by
    rw [NumberField.discr_rat]; simp
  rw [h_step_42719 a b c ha hb hab habc, hd] at h
  have hN := aux_sym_3331 a b c ha hb hab habc
  set R : ℝ := (aux_sym_4157.aux_sym_9553 (a * b * c) : ℝ) with hR
  have hR1 : (1 : ℝ) ≤ R := by rw [hR]; exact_mod_cast aux_le_lem_6782 _
  have h_step_8789 : 0 < R := by linarith
  have aux_sym_5417 : Real.log c ≤ (1 + ε) * Real.log R + A := by
    have := mul_le_mul_of_nonneg_left hN (by linarith : (0 : ℝ) ≤ 1 + ε)
    linarith
  have aux_sym_4200 : (c : ℝ) ≤ Real.exp (A : ℝ) * R ^ (1 + ε) := by
    rw [Real.rpow_def_of_pos h_step_8789, ← Real.exp_add]
    calc (c : ℝ) = Real.exp (Real.log c) := (Real.exp_log hcpos).symm
      _ ≤ Real.exp (A + Real.log R * (1 + ε)) := by
        apply Real.exp_le_exp.2; linarith
  have h_step_26370 : 0 ≤ R ^ (1 + ε) := (Real.rpow_pos_of_pos h_step_8789 _).le
  calc (c : ℝ) ≤ Real.exp (A : ℝ) * R ^ (1 + ε) := aux_sym_4200
    _ ≤ (3 : ℝ) ^ A * R ^ (1 + ε) := mul_le_mul_of_nonneg_right (exp_le_lem_262 A) h_step_26370
    _ = ((3 ^ A : ℕ) : ℝ) * R ^ (1 + ε) := by push_cast; rfl

end aux_sym_5167.E.AuxNs377
