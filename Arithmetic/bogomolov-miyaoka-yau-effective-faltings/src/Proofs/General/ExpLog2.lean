module
public import Proofs.WittVector.WittNumberFieldPlace9

public section

namespace aux_sym_5167.aux_sym_3096.AuxNs150

open Real

private theorem aux_lem_10237 : expLogDef_12 := by
  intro k lam δ J hk hδ aux_sym_5952 aux_sym_6910
  have hk' : (0 : ℝ) < 2 * k := by positivity
  have h_step_41741 : 0 < lam := (exp_pos _).trans_le aux_sym_6910
  have hL : δ * J ≤ log lam := by rwa [← log_exp (δ * J), log_le_log_iff (exp_pos _) h_step_41741]
  set r := exp (log lam / (2 * k)) with hr
  have hr1 : 1 ≤ r := one_le_exp (div_nonneg ((mul_nonneg hδ.le aux_sym_5952).trans hL) hk'.le)
  have h_step_22520 : r ^ (2 * k) = lam := by
    rw [hr, ← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ hk'.ne', exp_log h_step_41741]
  have hrq : r ≤ ⌈r⌉₊ := Nat.le_ceil r
  have aux_sym_1386 : (1 : ℝ) ≤ ⌈r⌉₊ := hr1.trans hrq
  have h_step_7959 : δ * J / (2 * k) ≤ log ⌈r⌉₊ := by
    calc δ * J / (2 * k) ≤ log lam / (2 * k) := div_le_div_of_nonneg_right hL hk'.le
      _ = log r := (log_exp _).symm
      _ ≤ log ⌈r⌉₊ := log_le_log (by positivity) hrq
  refine ⟨⌈r⌉₊, by exact_mod_cast aux_sym_1386, ?_, ?_, h_step_7959, fun C₀ hC₀ => ?_⟩
  · rw [← h_step_22520]
    exact pow_le_pow_left₀ (by positivity) hrq _
  · calc (⌈r⌉₊ : ℝ) ^ (2 * k) ≤ (2 * r) ^ (2 * k) :=
          pow_le_pow_left₀ (by positivity) ((Nat.ceil_lt_add_one (by positivity)).le.trans
            (by linarith)) _
      _ = 4 ^ k * lam := by rw [mul_pow, h_step_22520, pow_mul]; norm_num
  · have aux_sym_2439 : (0 : ℝ) < ⌈r⌉₊ := zero_lt_one.trans_le aux_sym_1386
    set A := ⌈2 * k * C₀ / δ⌉₊
    have hA : 2 * k * C₀ / δ ≤ A := Nat.le_ceil _
    calc exp (C₀ * J) = exp (2 * k * C₀ / δ * (δ * J / (2 * k))) := by
          congr 1; field_simp
      _ ≤ exp (A * log ⌈r⌉₊) := exp_le_exp.2 (mul_le_mul hA h_step_7959 (by positivity)
          (by positivity))
      _ = (⌈r⌉₊ : ℝ) ^ A := by rw [exp_nat_mul, exp_log aux_sym_2439]

private theorem aux_lem_15549 : expLogDef_9 := by
  intro k δ J hk aux_sym_5952
  have hk' : (0 : ℝ) < 4 * k := by positivity
  set F := exp (δ * J / (4 * k)) with hF
  have aux_sym_4641 : 2 ≤ F := by
    rw [hF, ← exp_log (two_pos : (0 : ℝ) < 2)]
    exact exp_le_exp.2 ((le_div_iff₀ hk').2 (by linarith))
  have h_step_12420 : F ^ (4 * k) = exp (δ * J) := by
    rw [hF, ← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ hk'.ne']
  have h_step_11503 : F ≤ ⌊F ^ 2⌋₊ := by
    have := Nat.lt_floor_add_one (F ^ 2)
    nlinarith
  have h_step_37999 : (⌊F ^ 2⌋₊ : ℝ) ≤ F ^ 2 := Nat.floor_le (by positivity)
  refine ⟨⌊F ^ 2⌋₊, by exact_mod_cast aux_sym_4641.trans h_step_11503, h_step_11503, ?_, ?_⟩
  · rw [← h_step_12420, show 4 * k = 2 * (2 * k) by ring, pow_mul F]
    exact pow_le_pow_left₀ (by positivity) h_step_37999 _
  · rw [← h_step_12420]
    exact pow_le_pow_left₀ (by positivity) h_step_11503 _

theorem aux_lem_14166 : auxDef_3725 := ⟨aux_lem_10237, aux_lem_15549⟩

end aux_sym_5167.aux_sym_3096.AuxNs150
