module

public import Proofs.General.ExpLog6

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs6602

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem exp_log_le_lem_100 (a : ℝ) (ha : 0 ≤ a) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (h Z : ℝ) (q₀ P : ℕ), 0 < h →
    5 ≤ P → P ≤ q₀ ^ 2 → x ≤ q₀ → (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ Z →
    0 < logDef_94 x a P ∧ logDef_94 x a P ≤ 1 / 50 ∧ 2 ≤ auxDef_6217 x a ∧ 1 ≤ logDef_15 x a P ∧ logDef_15 x a P ≤ logDef_49 x a q₀ P ∧
      (auxDef_6217 x a : ℝ) * logDef_94 x a P ≤ 1 / 50 ∧ (auxDef_6217 x a : ℝ) * logDef_15 x a P * logDef_94 x a P = Real.log P ∧
      ((auxDef_6217 x a * logDef_49 x a q₀ P : ℕ) : ℝ) ≤ Z ∧
      Real.exp (((auxDef_6217 x a * logDef_49 x a q₀ P : ℕ) : ℝ) * logDef_94 x a P) ≤ Z ∧
      h * x ≤ auxDef_9361 h x q₀ * Real.exp (((logDef_49 x a q₀ P : ℝ) - logDef_15 x a P) * auxDef_6217 x a * logDef_94 x a P) ∧
      auxDef_9361 h x q₀ * Real.exp (((logDef_49 x a q₀ P : ℝ) - 1 - logDef_15 x a P) * auxDef_6217 x a * logDef_94 x a P) < h * x := by
  refine ⟨50, fun x hx h Z q₀ P hh h_step_25930 h_step_8840 hxq aux_sym_5944 => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, x ^ (a + 30) = u := ⟨_, rfl⟩
  have h_step_613 : (50 : ℝ) ≤ u := by
    have h1 : x ^ (1 : ℝ) ≤ x ^ (a + 30) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_one, hu] at h1
    linarith
  have hu2 : x ^ (2 * (a + 30)) = u ^ 2 := by
    rw [← hu, show 2 * (a + 30) = (a + 30) * ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul hx0,
      Real.rpow_natCast]
  have h_step_14865 : x ^ (4 * (a + 30)) = u ^ 4 := by
    rw [← hu, show 4 * (a + 30) = (a + 30) * ((4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul hx0,
      Real.rpow_natCast]
  have hq : (50 : ℝ) ≤ q₀ := le_trans hx hxq
  have aux_sym_2439 : (0 : ℝ) < q₀ := by linarith
  have h_step_50477 : (5 : ℝ) ≤ P := by exact_mod_cast h_step_25930
  have h_step_5230 : (0 : ℝ) < P := by linarith
  have h_step_46695 : (P : ℝ) ≤ (q₀ : ℝ) ^ 2 := by exact_mod_cast h_step_8840
  have aux_sym_7560 := Real.log_two_gt_d9
  norm_num at aux_sym_7560
  have h_step_14317 : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) (by linarith)
  have hL : (0.69 : ℝ) ≤ Real.log P := by linarith
  have h_step_48615 : Real.log P ≤ 2 * Real.log q₀ := by
    have h1 := Real.log_le_log h_step_5230 h_step_46695
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hQq : Real.log q₀ ≤ q₀ := by
    have := Real.log_le_sub_one_of_pos aux_sym_2439
    linarith
  have hQ : (0.69 : ℝ) ≤ Real.log q₀ := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ q₀)
    linarith
  have aux_sym_7858 : Real.exp (3 * Real.log q₀) = (q₀ : ℝ) ^ 3 := by
    have := Real.exp_log (pow_pos aux_sym_2439 3)
    rw [Real.log_pow] at this
    simpa using this
  have aux_sym_10327 : Real.exp (10 * Real.log q₀) = (q₀ : ℝ) ^ 10 := by
    have := Real.exp_log (pow_pos aux_sym_2439 10)
    rw [Real.log_pow] at this
    simpa using this
  have h_step_13928 : Real.log P * u ≤ (logDef_15 x a P : ℝ) := by
    rw [← hu]
    exact Nat.le_ceil _
  have hm_lt : (logDef_15 x a P : ℝ) < Real.log P * u + 1 := by
    rw [← hu]
    exact Nat.ceil_lt_add_one (mul_nonneg (by linarith) (Real.rpow_nonneg hx0 _))
  have hm1 : 1 ≤ logDef_15 x a P := by
    unfold logDef_15
    exact Nat.one_le_ceil_iff.2 (by rw [hu]; exact mul_pos (by linarith) (by linarith))
  have h_step_27531 : u ^ 2 ≤ (auxDef_6217 x a : ℝ) := by
    rw [← hu2]
    exact Nat.le_ceil _
  have h_step_20227 : (auxDef_6217 x a : ℝ) < u ^ 2 + 1 := by
    rw [← hu2]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg hx0 _)
  have hN2 : 2 ≤ auxDef_6217 x a := by
    have h1 : (1 : ℝ) < x ^ (2 * (a + 30)) := by rw [hu2]; nlinarith
    unfold auxDef_6217
    have h2 := (Nat.lt_ceil (n := 1)).2 (by exact_mod_cast h1)
    omega
  have h_step_6298 : logDef_94 x a P = Real.log P / ((auxDef_6217 x a : ℝ) * logDef_15 x a P) := rfl
  have hbase : auxDef_9361 h x q₀ = h * x / (q₀ : ℝ) ^ 3 := rfl
  have hK : logDef_49 x a q₀ P =
      logDef_15 x a P + ⌈3 * (logDef_15 x a P : ℝ) * Real.log q₀ / Real.log P⌉₊ := rfl
  rw [h_step_6298, hbase, hK]
  generalize auxDef_6217 x a = N at h_step_27531 h_step_20227 hN2 ⊢
  generalize logDef_15 x a P = m at h_step_13928 hm_lt hm1 ⊢
  generalize Real.log (P : ℝ) = aux_sym_8911 at *
  generalize Real.log (q₀ : ℝ) = Q at *
  have aux_sym_3331 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have h_step_37784 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have aux_sym_6804 : (0 : ℝ) < N := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have h_step_14704 : 0 < aux_sym_8911 := by linarith
  obtain ⟨y, h_step_11123⟩ : ∃ y : ℝ, y = 3 * (m : ℝ) * Q / aux_sym_8911 := ⟨_, rfl⟩
  rw [← h_step_11123]
  have hy0 : 0 ≤ y := by
    rw [h_step_11123]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm0.le) (by linarith)) h_step_14704.le
  have h_step_52055 : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have h_step_34086 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
  generalize ⌈y⌉₊ = c at h_step_52055 h_step_34086 ⊢
  have hs0 : 0 < aux_sym_8911 / m := div_pos h_step_14704 hm0
  have aux_sym_3988 : y * (aux_sym_8911 / m) = 3 * Q := by
    rw [h_step_11123, div_mul_div_comm, div_eq_iff (mul_ne_zero h_step_14704.ne' hm0.ne')]
    ring
  have hs : aux_sym_8911 / m ≤ 1 / 50 := by
    rw [div_le_iff₀ hm0]
    linarith [mul_le_mul_of_nonneg_left h_step_613 h_step_14704.le]
  have aux_sym_8197 : (N : ℝ) * (aux_sym_8911 / (N * m)) = aux_sym_8911 / m := by
    field_simp
  have h_step_32033 : 3 * Q ≤ (c : ℝ) * (aux_sym_8911 / m) := by
    rw [← aux_sym_3988]
    exact mul_le_mul_of_nonneg_right h_step_52055 hs0.le
  have hcs : (c : ℝ) * (aux_sym_8911 / m) ≤ 3 * Q + aux_sym_8911 / m := by
    have h1 := mul_le_mul_of_nonneg_right h_step_34086.le hs0.le
    rw [add_mul, aux_sym_3988, one_mul] at h1
    exact h1
  have hc1 : ((c : ℝ) - 1) * (aux_sym_8911 / m) < 3 * Q := by
    rw [← aux_sym_3988]
    exact mul_lt_mul_of_pos_right (by linarith) hs0
  have h_step_1353 : (1 : ℝ) ≤ u ^ 4 := one_le_pow₀ (by linarith)
  have hZ' : (q₀ : ℝ) ^ 10 * u ^ 4 ≤ Z := by rw [← h_step_14865]; exact aux_sym_5944
  have h_step_54464 : 0 < h * x / (q₀ : ℝ) ^ 3 := div_pos (mul_pos hh (by linarith)) (by positivity)
  refine ⟨div_pos h_step_14704 (mul_pos aux_sym_6804 hm0), ?_, hN2, hm1, Nat.le_add_right _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (mul_pos aux_sym_6804 hm0)]
    linarith [mul_le_mul_of_nonneg_left h_step_613 h_step_14704.le, mul_le_mul_of_nonneg_right aux_sym_3331 hm0.le]
  · rw [aux_sym_8197]
    exact hs
  · field_simp
  · simp only [Nat.cast_add, Nat.cast_mul]
    have h_step_23996 : (1 : ℝ) ≤ u ^ 2 := one_le_pow₀ (by linarith)
    have h_step_16038 : (N : ℝ) ≤ 2 * u ^ 2 := by linarith
    have h_step_22354 : 1 ≤ (q₀ : ℝ) * u := by
      have := mul_le_mul hq h_step_613 (by norm_num) (by linarith)
      linarith
    have hmb : (m : ℝ) ≤ 3 * q₀ * u := by
      have h1 : aux_sym_8911 * u ≤ 2 * q₀ * u := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hyb : y ≤ 5 * m * q₀ := by
      rw [h_step_11123, div_le_iff₀ h_step_14704]
      have h1 : 3 * (m : ℝ) * Q ≤ 3 * m * q₀ := mul_le_mul_of_nonneg_left hQq (by linarith)
      have h2 : 0 ≤ (m : ℝ) * q₀ := by positivity
      linarith [mul_le_mul_of_nonneg_left (by linarith : (3 : ℝ) ≤ 5 * aux_sym_8911) h2]
    have h_step_39511 : (q₀ : ℝ) * u ≤ (q₀ : ℝ) ^ 2 * u := by
      have h1 : (q₀ : ℝ) ≤ (q₀ : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    have h5 : 5 * q₀ * (m : ℝ) ≤ 5 * q₀ * (3 * q₀ * u) :=
      mul_le_mul_of_nonneg_left hmb (by positivity)
    have hsum : (m : ℝ) + c ≤ 19 * (q₀ : ℝ) ^ 2 * u := by linarith
    have h3 : (N : ℝ) * (m + c) ≤ (2 * u ^ 2) * (19 * (q₀ : ℝ) ^ 2 * u) :=
      mul_le_mul h_step_16038 hsum (by positivity) (by positivity)
    have h4 : 0 ≤ (q₀ : ℝ) ^ 2 * u ^ 3 := by positivity
    have aux_sym_10106 := mul_le_mul_of_nonneg_left (by linarith : (38 : ℝ) ≤ u) h4
    have h7 : (q₀ : ℝ) ^ 2 * u ^ 4 ≤ (q₀ : ℝ) ^ 10 * u ^ 4 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (by positivity)
    linarith
  · simp only [Nat.cast_add, Nat.cast_mul]
    have ex : (N : ℝ) * (m + c) * (aux_sym_8911 / (N * m)) = aux_sym_8911 + c * (aux_sym_8911 / m) := by
      field_simp
    rw [ex]
    calc Real.exp (aux_sym_8911 + c * (aux_sym_8911 / m)) ≤ Real.exp (10 * Q) := Real.exp_le_exp.2 (by linarith)
      _ = (q₀ : ℝ) ^ 10 := aux_sym_10327
      _ ≤ (q₀ : ℝ) ^ 10 * u ^ 4 := le_mul_of_one_le_right (by positivity) h_step_1353
      _ ≤ Z := hZ'
  · simp only [Nat.cast_add]
    have ex : ((m : ℝ) + c - m) * N * (aux_sym_8911 / (N * m)) = c * (aux_sym_8911 / m) := by
      field_simp
      ring
    rw [ex]
    calc h * x = h * x / (q₀ : ℝ) ^ 3 * (q₀ : ℝ) ^ 3 := by field_simp
      _ ≤ h * x / (q₀ : ℝ) ^ 3 * Real.exp (c * (aux_sym_8911 / m)) :=
        mul_le_mul_of_nonneg_left (by rw [← aux_sym_7858]; exact Real.exp_le_exp.2 h_step_32033) h_step_54464.le
  · simp only [Nat.cast_add]
    have ex : ((m : ℝ) + c - 1 - m) * N * (aux_sym_8911 / (N * m)) = (c - 1) * (aux_sym_8911 / m) := by
      field_simp
      ring
    rw [ex]
    calc h * x / (q₀ : ℝ) ^ 3 * Real.exp ((c - 1) * (aux_sym_8911 / m)) < h * x / (q₀ : ℝ) ^ 3 * (q₀ : ℝ) ^ 3 :=
        mul_lt_mul_of_pos_left (by rw [← aux_sym_7858]; exact Real.exp_lt_exp.2 hc1) h_step_54464
      _ = h * x := by field_simp

theorem aux_le_lem_3480 {lo : ℝ} (hlo : 1 ≤ lo) {P : ℕ} (hP : 2 ≤ P) :
    lo ^ 2 ≤ (P : ℝ) ^ logDef_149 lo P ∧ (P : ℝ) ^ logDef_149 lo P ≤ P * lo ^ 2 := by
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have h_step_5230 : (0 : ℝ) < P := by linarith
  have hL : 0 < Real.log P := Real.log_pos (by linarith)
  have h_step_21650 : 0 < lo ^ 2 := by positivity
  have aux_sym_6589 : Real.log (lo ^ 2) / Real.log P ≤ (logDef_149 lo P : ℝ) := Nat.le_ceil _
  have hv' : (logDef_149 lo P : ℝ) < Real.log (lo ^ 2) / Real.log P + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by nlinarith)) hL.le)
  have aux_sym_5406 : Real.log ((P : ℝ) ^ logDef_149 lo P) = (logDef_149 lo P : ℝ) * Real.log P := Real.log_pow _ _
  constructor
  · rw [← Real.log_le_log_iff h_step_21650 (by positivity), aux_sym_5406]
    exact (div_le_iff₀ hL).1 aux_sym_6589
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), aux_sym_5406, Real.log_mul h_step_5230.ne' h_step_21650.ne']
    have h1 := mul_lt_mul_of_pos_right hv' hL
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at h1
    linarith

end aux_sym_10207.AuxNs6602
