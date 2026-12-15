module

public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart78

@[expose] public section

namespace Corollaries

private lemma abelian_heights_lt_lem_28 (x k : ℤ) : 0 < prodDef_90 x k := by
  unfold prodDef_90
  refine Finset.prod_pos fun p hp => ?_
  have := Nat.pos_of_mem_primeFactors hp
  split_ifs
  · positivity
  · exact this

private lemma abs_le_lem_1612 (x y : ℤ) (h : x ^ 3 ≠ y ^ 2) :
    (1 : ℝ) ≤ ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) := by
  have hk : (1 : ℤ) ≤ |x ^ 3 - y ^ 2| := Int.one_le_abs (sub_ne_zero.2 h)
  have : (1 : ℤ) ≤ max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| := le_max_of_le_right hk
  exact_mod_cast this

theorem core_arithmetic_eq_lem_2774 : IsCoreArithmeticEqPred474 := by
  intro C hC x y coeff_ne_zero_of_val_lem h_step_hyp_26672
  have h := hC 1 x y coeff_ne_zero_of_val_lem h_step_hyp_26672
  set M : ℝ := ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ)
  set Q : ℝ := (prodDef_90 x (x ^ 3 - y ^ 2) : ℝ) with h_step_hyp_55996
  have hM1 : 1 ≤ M := abs_le_lem_1612 x y coeff_ne_zero_of_val_lem
  have h_step_hyp_9322 : 1 ≤ Q := by
    have h0 : 1 ≤ prodDef_90 x (x ^ 3 - y ^ 2) := abelian_heights_lt_lem_28 _ _
    rw [h_step_hyp_55996]
    exact_mod_cast h0
  have h_ne_zero_hyp_604 : 0 ≤ Q := by linarith
  have he : (6 + 1 / (((1 : ℕ) : ℝ) + 1)) = (13 / 2 : ℝ) := by norm_num
  rw [he] at h
  have val_fld_5610 : (1 : ℝ) ≤ (C 1 : ℝ) := by
    rcases Nat.eq_zero_or_pos (C 1) with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_mul] at h
      linarith
    · exact_mod_cast hpos
  have val_fld_5594 : (0 : ℝ) ≤ (C 1 : ℝ) := by linarith
  have he1 : ((1 : ℝ) - 5 * (1 / 50)) / 6 = 3 / 20 := by norm_num
  have matrix_linear_eq_lem_6442 : (1 : ℝ) + 1 / 50 = 51 / 50 := by norm_num
  rw [he1, matrix_linear_eq_lem_6442]
  have hQp : (0 : ℝ) ≤ Q ^ (13 / 2 : ℝ) := Real.rpow_nonneg h_ne_zero_hyp_604 _
  calc M ^ (3 / 20 : ℝ) ≤ ((C 1 : ℝ) * Q ^ (13 / 2 : ℝ)) ^ (3 / 20 : ℝ) :=
        Real.rpow_le_rpow (by linarith) h (by norm_num)
    _ = (C 1 : ℝ) ^ (3 / 20 : ℝ) * Q ^ (39 / 40 : ℝ) := by
        rw [Real.mul_rpow val_fld_5594 hQp, ← Real.rpow_mul h_ne_zero_hyp_604]
        norm_num
    _ ≤ (C 1 : ℝ) * Q ^ (51 / 50 : ℝ) := by
        apply mul_le_mul
        · calc (C 1 : ℝ) ^ (3 / 20 : ℝ) ≤ (C 1 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le val_fld_5610 (by norm_num)
            _ = (C 1 : ℝ) := Real.rpow_one _
        · exact Real.rpow_le_rpow_of_exponent_le h_step_hyp_9322 (by norm_num)
        · exact Real.rpow_nonneg h_ne_zero_hyp_604 _
        · exact val_fld_5594

end Corollaries
