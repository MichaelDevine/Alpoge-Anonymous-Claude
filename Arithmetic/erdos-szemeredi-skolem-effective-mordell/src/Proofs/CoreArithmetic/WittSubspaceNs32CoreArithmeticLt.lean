module
public import Proofs.WittSubspace.WittSubspaceNs32PrimeEqPred126

public section

namespace Arithmetic2.CurveReduction.WittSubspaceNs32

open Real

private theorem core_arithmetic_lt_lem_256 : IsLogExpExistsPred2 := by
  intro k lam δ J hk hδ matrix_eq_zero_lem_168 val_fld_4140
  have hk' : (0 : ℝ) < 2 * k := by positivity
  have h_le_hyp_11608 : 0 < lam := (exp_pos _).trans_le val_fld_4140
  have hL : δ * J ≤ log lam := by rwa [← log_exp (δ * J), log_le_log_iff (exp_pos _) h_le_hyp_11608]
  set r := exp (log lam / (2 * k)) with hr
  have hr1 : 1 ≤ r := one_le_exp (div_nonneg ((mul_nonneg hδ.le matrix_eq_zero_lem_168).trans hL) hk'.le)
  have h_norm_eq_hyp_6 : r ^ (2 * k) = lam := by
    rw [hr, ← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ hk'.ne', exp_log h_le_hyp_11608]
  have hrq : r ≤ ⌈r⌉₊ := Nat.le_ceil r
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ ⌈r⌉₊ := hr1.trans hrq
  have h_log_hyp_70 : δ * J / (2 * k) ≤ log ⌈r⌉₊ := by
    calc δ * J / (2 * k) ≤ log lam / (2 * k) := div_le_div_of_nonneg_right hL hk'.le
      _ = log r := (log_exp _).symm
      _ ≤ log ⌈r⌉₊ := log_le_log (by positivity) hrq
  refine ⟨⌈r⌉₊, by exact_mod_cast polynomial_rings_eq_lem_774, ?_, ?_, h_log_hyp_70, fun C₀ hC₀ => ?_⟩
  · rw [← h_norm_eq_hyp_6]
    exact pow_le_pow_left₀ (by positivity) hrq _
  · calc (⌈r⌉₊ : ℝ) ^ (2 * k) ≤ (2 * r) ^ (2 * k) :=
          pow_le_pow_left₀ (by positivity) ((Nat.ceil_lt_add_one (by positivity)).le.trans
            (by linarith)) _
      _ = 4 ^ k * lam := by rw [mul_pow, h_norm_eq_hyp_6, pow_mul]; norm_num
  · have polynomial_rings_eq_lem_1442 : (0 : ℝ) < ⌈r⌉₊ := zero_lt_one.trans_le polynomial_rings_eq_lem_774
    set A := ⌈2 * k * C₀ / δ⌉₊
    have hA : 2 * k * C₀ / δ ≤ A := Nat.le_ceil _
    calc exp (C₀ * J) = exp (2 * k * C₀ / δ * (δ * J / (2 * k))) := by
          congr 1; field_simp
      _ ≤ exp (A * log ⌈r⌉₊) := exp_le_exp.2 (mul_le_mul hA h_log_hyp_70 (by positivity)
          (by positivity))
      _ = (⌈r⌉₊ : ℝ) ^ A := by rw [exp_nat_mul, exp_log polynomial_rings_eq_lem_1442]

private theorem core_arithmetic_lt_lem_410 : IsLogExpExistsPred := by
  intro k δ J hk matrix_eq_zero_lem_168
  have hk' : (0 : ℝ) < 4 * k := by positivity
  set F := exp (δ * J / (4 * k)) with hF
  have val_fld_2760 : 2 ≤ F := by
    rw [hF, ← exp_log (two_pos : (0 : ℝ) < 2)]
    exact exp_le_exp.2 ((le_div_iff₀ hk').2 (by linarith))
  have h_step_hyp_14086 : F ^ (4 * k) = exp (δ * J) := by
    rw [hF, ← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ hk'.ne']
  have h_mem_hyp_926 : F ≤ ⌊F ^ 2⌋₊ := by
    have := Nat.lt_floor_add_one (F ^ 2)
    nlinarith
  have h_eq_hyp_6618 : (⌊F ^ 2⌋₊ : ℝ) ≤ F ^ 2 := Nat.floor_le (by positivity)
  refine ⟨⌊F ^ 2⌋₊, by exact_mod_cast val_fld_2760.trans h_mem_hyp_926, h_mem_hyp_926, ?_, ?_⟩
  · rw [← h_step_hyp_14086, show 4 * k = 2 * (2 * k) by ring, pow_mul F]
    exact pow_le_pow_left₀ (by positivity) h_eq_hyp_6618 _
  · rw [← h_step_hyp_14086]
    exact pow_le_pow_left₀ (by positivity) h_mem_hyp_926 _

theorem core_arithmetic_eq_lem_10942 : IsWittSubspaceEqPred432 := ⟨core_arithmetic_lt_lem_256, core_arithmetic_lt_lem_410⟩

end Arithmetic2.CurveReduction.WittSubspaceNs32
