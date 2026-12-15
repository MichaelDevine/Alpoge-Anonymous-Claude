module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96.CoreArithmeticNs774

theorem absDef_170 {β h_exists_hyp_18 B C' x Y : ℝ} {n r G' eq eq₁ w : ℕ} (hβ : 0 < β) (h_lt_hyp_1420 : 0 < h_exists_hyp_18)
    (hPL : 3 * |B| + |C'| + h_exists_hyp_18 + 300 / β + 30 ≤ Real.log x) (val_fld_1586 : 10 ^ 4 ≤ Real.log x)
    (hn : 1 ≤ n) (hrn : r ≤ n) (hw : (w : ℝ) ≤ 60 * n / β + 1) (hG : (G' : ℝ) ≤ |C'| * Real.log x)
    (heq : (n : ℝ) * Real.log x ^ 3 / 2 ≤ eq) (h_le_hyp_3394 : eq₁ ≤ eq) (h_step_hyp_24572 : (eq : ℝ) - eq₁ ≤ h_exists_hyp_18 * n)
    (hY : Real.log Y ≤ B * Real.log x) :
    3 * (n : ℝ) * Real.log Y + (h_exists_hyp_18 + 20) * n + 4 * w ≤ eq * Real.log 2 ∧
      6 * n + (G' + 1) * r + 3 * n ≤ eq₁ - 3 * w - 9 * n ∧
      3 * (n : ℝ) * Real.log Y + n ≤ ((eq₁ - 3 * w - 9 * n : ℕ) : ℝ) * Real.log 2 := by
  set L := Real.log x
  have polynomial_rings_eq_lem_496 : 0 ≤ 300 / β := by positivity
  have h_step_hyp_42998 := abs_nonneg B
  have h_mem_hyp_3354 := abs_nonneg C'
  have h_le_hyp_4022 : (0 : ℝ) < L := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := by linarith
  have h_finrank_hyp_52 : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ G' := Nat.cast_nonneg G'
  have h_step_hyp_62208 : (0 : ℝ) ≤ eq := Nat.cast_nonneg eq
  have hw' : (w : ℝ) ≤ n * L / 5 + n := by
    have h1 : 60 * (n : ℝ) / β = n * (300 / β) / 5 := by ring
    have h2 : (n : ℝ) * (300 / β) ≤ n * L := mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_le_lem_1142
    linarith
  have e1 : (n : ℝ) * 10 ^ 4 ≤ n * L := mul_le_mul_of_nonneg_left val_fld_1586 core_arithmetic_le_lem_1142
  have e2 : (n : ℝ) * (L * 10 ^ 4) ≤ n * (L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left val_fld_1586 h_le_hyp_4022.le) core_arithmetic_le_lem_1142
  have matrix_linear_eq_lem_9940 : (n : ℝ) * (L * L * 10 ^ 4) ≤ n * (L * L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left val_fld_1586 (by positivity)) core_arithmetic_le_lem_1142
  have h_le_hyp_15186 : (n : ℝ) * Real.log Y ≤ n * (|B| * L) := by
    apply mul_le_mul_of_nonneg_left _ core_arithmetic_le_lem_1142
    exact hY.trans (mul_le_mul_of_nonneg_right (le_abs_self B) h_le_hyp_4022.le)
  have hnB : (n : ℝ) * (L * (3 * |B|)) ≤ n * (L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_4022.le) core_arithmetic_le_lem_1142
  have h_le_hyp_11386 : (n : ℝ) * h_exists_hyp_18 ≤ n * L := mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_le_lem_1142
  have h_step_hyp_9014 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith
  have h_log_le_hyp_728 : (eq : ℝ) * (1 / 2) ≤ eq * Real.log 2 := mul_le_mul_of_nonneg_left h_step_hyp_9014 h_step_hyp_62208
  have ha : 3 * (n : ℝ) * Real.log Y + (h_exists_hyp_18 + 20) * n + 4 * w ≤ eq * Real.log 2 := by
    linarith
  have h_mem_hyp_3442 : ((G' : ℝ) + 1) * r ≤ (|C'| * L + 1) * n :=
    mul_le_mul (by linarith) h_finrank_hyp_52 hr0 (by positivity)
  have prop_fld_2238 : (n : ℝ) * (L * |C'|) ≤ n * (L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_4022.le) core_arithmetic_le_lem_1142
  have h_eq_hyp_6764 : (6 * n + (G' + 1) * r + 3 * n + (3 * w + 9 * n) : ℝ) ≤ eq₁ := by
    linarith
  have log_height_abs_le_lem : 6 * n + (G' + 1) * r + 3 * n + (3 * w + 9 * n) ≤ eq₁ := by exact_mod_cast h_eq_hyp_6764
  have hle : 3 * w + 9 * n ≤ eq₁ := le_trans (Nat.le_add_left _ _) log_height_abs_le_lem
  have hb : 6 * n + (G' + 1) * r + 3 * n ≤ eq₁ - 3 * w - 9 * n := by
    rw [Nat.sub_sub]
    exact Nat.le_sub_of_add_le log_height_abs_le_lem
  have hcast : ((eq₁ - 3 * w - 9 * n : ℕ) : ℝ) = eq₁ - (3 * w + 9 * n) := by
    rw [Nat.sub_sub, Nat.cast_sub hle]
    push_cast
    ring
  have hle' : (3 * w + 9 * n : ℝ) ≤ eq₁ := by exact_mod_cast hle
  have hD0 : (0 : ℝ) ≤ eq₁ - (3 * w + 9 * n) := by linarith
  have hD : ((eq₁ : ℝ) - (3 * w + 9 * n)) * (1 / 2) ≤ (eq₁ - (3 * w + 9 * n)) * Real.log 2 :=
    mul_le_mul_of_nonneg_left h_step_hyp_9014 hD0
  refine ⟨ha, hb, ?_⟩
  rw [hcast]
  linarith

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96.CoreArithmeticNs774
