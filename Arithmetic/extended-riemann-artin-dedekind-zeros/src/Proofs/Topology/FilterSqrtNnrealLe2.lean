module

public import Proofs.Metric.DistLogNnreal8
public import Proofs.General.LogSqrtNnrealLe4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs4755.FilterSqrtNs3

open aux_sym_9833

theorem aux_le_lem_1023 {T t τ : ℝ} (hT : 100 ≤ T) {b c : ℕ} (hbc : 4 * b + 3 ≤ c) (aux_sym_9449 : 0 ≤ t) (ht : t ≤ (T ^ c)⁻¹)
    (h_step_31128 : 0 ≤ τ) (hτ : τ ≤ (T ^ c)⁻¹) : aux_sym_2300 (2 * t + 2 * τ) (4 * T) ≤ (T ^ b)⁻¹ := by
  have aux_sym_4786 : 0 < T := by linarith
  set i : ℝ := T⁻¹ with hi
  have aux_sym_8999 : 0 < i := inv_pos.2 aux_sym_4786
  have hi1 : i ≤ 1 / 100 := by rw [hi, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  have hTi : T * i = 1 := mul_inv_cancel₀ aux_sym_4786.ne'
  set p : ℝ := 2 * t + 2 * τ with hp
  have hp0 : 0 ≤ p := by positivity
  have hic : (T ^ c)⁻¹ = i ^ c := by rw [hi, inv_pow]
  have hcc : i ^ c ≤ i ^ (4 * b + 3) := pow_le_pow_of_le_one aux_sym_8999.le (by linarith) hbc
  have h_step_24319 : p ≤ 4 * i ^ (4 * b + 3) := by rw [hp]; rw [hic] at ht hτ; linarith
  have hp' : p ≤ i ^ (4 * b + 2) := by
    have e : 4 * i ^ (4 * b + 3) = (4 * i) * i ^ (4 * b + 2) := by ring
    have h4 : 4 * i ≤ 1 := by linarith
    have hpos : 0 ≤ i ^ (4 * b + 2) := by positivity
    nlinarith
  have h_step_47599 : p ≤ 1 / 2 := hp'.trans (by
    have : i ^ (4 * b + 2) ≤ i := pow_le_of_le_one aux_sym_8999.le (by linarith) (by omega)
    linarith)
  have hb := aux_sym_10207.AuxNs204.LogSqrtNs9.sqrt_le_lem_85 hp0 h_step_47599
  have hs : Real.sqrt p ≤ i ^ (2 * b + 1) := by
    calc Real.sqrt p ≤ Real.sqrt ((i ^ (2 * b + 1)) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hp'.trans (le_of_eq (by ring_nf)))
      _ = i ^ (2 * b + 1) := Real.sqrt_sq (by positivity)
  have hsum : Real.binEntropy p + p * (4 * T) ≤ (i ^ b) ^ 2 := by
    have h1 : p * (4 * T) ≤ i ^ (4 * b + 2) * (4 * T) := mul_le_mul_of_nonneg_right hp' (by positivity)
    have h2 : i ^ (4 * b + 2) * (4 * T) = 4 * i ^ (4 * b + 1) := by
      calc i ^ (4 * b + 2) * (4 * T) = 4 * i ^ (4 * b + 1) * (T * i) := by ring
        _ = 4 * i ^ (4 * b + 1) := by rw [hTi, mul_one]
    have h3 : i ^ (4 * b + 1) ≤ i ^ (2 * b + 1) := pow_le_pow_of_le_one aux_sym_8999.le (by linarith) (by omega)
    have h4 : i ^ (2 * b + 1) = i ^ (2 * b) * i := by ring
    have aux_sym_10106 : (i ^ b) ^ 2 = i ^ (2 * b) := by ring
    have h7 : 0 ≤ i ^ (2 * b) := by positivity
    rw [aux_sym_10106]
    nlinarith
  unfold aux_sym_2300
  calc Real.sqrt (Real.binEntropy p + p * (4 * T)) ≤ Real.sqrt ((i ^ b) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = i ^ b := Real.sqrt_sq (by positivity)
    _ = (T ^ b)⁻¹ := by rw [hi, inv_pow]

theorem aux_sym_6813 {T M f : ℝ} (hT : 100 ≤ T) (aux_sym_7333 : 0 ≤ M) (hM : M ≤ T) (c₁ : ℕ) (aux_sym_706 : 0 ≤ f)
    (hf : f ≤ (T ^ (c₁ + 2))⁻¹) :
    Real.sqrt M * (50 * ((4 * T) ^ (c₁ + 2 + 1))⁻¹) + M * (20 * ((4 * T) ^ (c₁ + 2 + 1))⁻¹ + 20 * f) ≤
      (T ^ c₁)⁻¹ := by
  have aux_sym_4786 : 0 < T := by linarith
  set i : ℝ := T⁻¹ with hi
  have aux_sym_8999 : 0 < i := inv_pos.2 aux_sym_4786
  have hi1 : i ≤ 1 / 100 := by rw [hi, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  have hTi : T * i = 1 := mul_inv_cancel₀ aux_sym_4786.ne'
  set x : ℝ := i ^ c₁ with hx
  have hx0 : 0 ≤ x := by positivity
  have he : ((4 * T) ^ (c₁ + 2 + 1))⁻¹ ≤ x * i ^ 3 := by
    have h1 : ((4 * T) ^ (c₁ + 2 + 1))⁻¹ ≤ (T ^ (c₁ + 2 + 1))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ aux_sym_4786.le (by linarith) _)
    have h2 : (T ^ (c₁ + 2 + 1))⁻¹ = x * i ^ 3 := by rw [hx, ← pow_add, hi, inv_pow]
    linarith
  have hf' : f ≤ x * i ^ 2 := by
    have e : (T ^ (c₁ + 2))⁻¹ = x * i ^ 2 := by rw [hx, ← pow_add, hi, inv_pow]
    linarith
  have he0 : 0 ≤ ((4 * T) ^ (c₁ + 2 + 1))⁻¹ := by positivity
  have h_step_35520 : Real.sqrt M ≤ T := by
    calc Real.sqrt M ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq aux_sym_4786.le
  have hs0 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
  have aux_sym_5336 : Real.sqrt M * (50 * ((4 * T) ^ (c₁ + 2 + 1))⁻¹) ≤ T * (50 * (x * i ^ 3)) :=
    mul_le_mul h_step_35520 (by linarith) (by positivity) aux_sym_4786.le
  have aux_sym_5555 : M * (20 * ((4 * T) ^ (c₁ + 2 + 1))⁻¹ + 20 * f) ≤ T * (20 * (x * i ^ 3) + 20 * (x * i ^ 2)) :=
    mul_le_mul hM (by linarith) (by positivity) aux_sym_4786.le
  have aux_sym_3657 : T * (50 * (x * i ^ 3)) + T * (20 * (x * i ^ 3) + 20 * (x * i ^ 2)) =
      x * (70 * i ^ 2 + 20 * i) * (T * i) := by ring
  have aux_sym_9236 : 70 * i ^ 2 + 20 * i ≤ 1 := by nlinarith
  have aux_sym_4183 : (T ^ c₁)⁻¹ = x := by rw [hx, hi, inv_pow]
  rw [aux_sym_4183]
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_9236 hx0]

end aux_sym_10207.Filter.AuxNs4755.FilterSqrtNs3
