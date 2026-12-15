module
public import Proofs.ConvexMeasure.CoreArithmeticNs908ConvexMeasureEqPart3
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs3406.CoreArithmeticNs908

theorem core_arithmetic_eq_lem_2120 {om : ℕ → ℝ} (h : ∀ i, 0 ≤ om i) (i : ℕ) :
    matrixLinearDef_20 1 0 om i = (IsCoreArithmeticIffPred82 1 om i + 2 * om i + om (i + 1)) / 4 := by
  have hp : 0 ≤ IsCoreArithmeticIffPred82 1 om i := by
    cases i with
    | zero => rw [convex_measure_eq_lem_1720]; linarith [h 0, le_max_left (1 : ℝ) 0]
    | succ k => rw [convex_measure_le_lem_1264]; exact h k
  have h0 := h i
  have h1 := h (i + 1)
  simp only [matrixLinearDef_20, convexMeasureDef_308, convexMeasureDef_146, sub_zero]
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

def IsAbsLePred20 (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => card_exists_lem_2 1 0 N k - card_exists_lem_2 1 0 N (k + 1)

theorem abs_le_lem_910 (N k : ℕ) : 0 ≤ IsAbsLePred20 N k := by
  cases k with
  | zero => simp [IsAbsLePred20]
  | succ k => exact sub_nonneg.2 (convex_measure_le_lem_1464 le_rfl N (Nat.le_succ k))

theorem core_arithmetic_eq_lem_1838 (N k : ℕ) :
    IsAbsLePred20 (N + 1) (k + 1) = (IsAbsLePred20 N k + 2 * IsAbsLePred20 N (k + 1) + IsAbsLePred20 N (k + 1 + 1)) / 4 := by
  have hn := convex_measure_le_lem_2340 1 0 N
  simp only [IsAbsLePred20, convex_measure_eq_zero_lem_38]
  rw [core_arithmetic_eq_lem_2120 hn, core_arithmetic_eq_lem_2120 hn, convex_measure_le_lem_1264]
  cases k with
  | zero => simp only [IsAbsLePred20, convex_measure_eq_lem_1720]; rw [max_eq_left zero_le_one]; ring
  | succ m => simp only [IsAbsLePred20, convex_measure_le_lem_1264]; ring

def coreArithmeticDef_1868 (L : ℕ) : ℝ := 1 - 2 / ((L : ℝ) + 2) ^ 2

def coreArithmeticDef_634 (L k : ℕ) : ℝ := ((k : ℝ) + 1) * ((L : ℝ) + 1 - k)

def IsCoreArithmeticLePred476 (L N k : ℕ) : ℝ := 1 - (k : ℝ) / L - coreArithmeticDef_1868 L ^ N * coreArithmeticDef_634 L k / ((L : ℝ) + 1)

theorem core_arithmetic_le_lem_4824 (L : ℕ) : 0 ≤ coreArithmeticDef_1868 L := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [coreArithmeticDef_1868, sub_nonneg, div_le_one (by positivity)]
  nlinarith

theorem core_arithmetic_le_lem_2460 {L k : ℕ} (hk : k ≤ L + 1) : 0 ≤ coreArithmeticDef_634 L k := by
  have : (k : ℝ) ≤ L + 1 := by exact_mod_cast hk
  exact mul_nonneg (by positivity) (by linarith)

theorem core_arithmetic_le_lem_5060 (L k : ℕ) : 4 * coreArithmeticDef_634 L k ≤ ((L : ℝ) + 2) ^ 2 := by
  simp only [coreArithmeticDef_634]
  nlinarith [sq_nonneg ((L : ℝ) - 2 * k)]

theorem core_arithmetic_le_lem_5688 (L k : ℕ) : coreArithmeticDef_634 L k + 2 * coreArithmeticDef_634 L (k + 1) + coreArithmeticDef_634 L (k + 1 + 1) = 4 * coreArithmeticDef_634 L (k + 1) - 2 := by
  simp only [coreArithmeticDef_634]; push_cast; ring

theorem core_arithmetic_le_lem_3460 (L N k : ℕ) : coreArithmeticDef_1868 L ^ N * (coreArithmeticDef_634 L (k + 1) - 1 / 2) ≤ coreArithmeticDef_1868 L ^ (N + 1) * coreArithmeticDef_634 L (k + 1) := by
  have hw : 2 / ((L : ℝ) + 2) ^ 2 * coreArithmeticDef_634 L (k + 1) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [core_arithmetic_le_lem_5060 L (k + 1)]
  have hr : coreArithmeticDef_1868 L * coreArithmeticDef_634 L (k + 1) = coreArithmeticDef_634 L (k + 1) - 2 / ((L : ℝ) + 2) ^ 2 * coreArithmeticDef_634 L (k + 1) := by
    unfold coreArithmeticDef_1868; ring
  have hp := pow_nonneg (core_arithmetic_le_lem_4824 L) N
  calc coreArithmeticDef_1868 L ^ N * (coreArithmeticDef_634 L (k + 1) - 1 / 2) ≤ coreArithmeticDef_1868 L ^ N * (coreArithmeticDef_1868 L * coreArithmeticDef_634 L (k + 1)) :=
        mul_le_mul_of_nonneg_left (by rw [hr]; linarith) hp
    _ = coreArithmeticDef_1868 L ^ (N + 1) * coreArithmeticDef_634 L (k + 1) := by rw [pow_succ]; ring

theorem core_arithmetic_le_lem_5930 (L : ℕ) (hL : 1 ≤ L) (N k : ℕ) (hk : k ≤ L + 1) : IsCoreArithmeticLePred476 L N k ≤ IsAbsLePred20 N k := by
  have h_le_hyp_4022 : (0 : ℝ) < L := by exact_mod_cast hL
  have val_fld_5668 : (0 : ℝ) < (L : ℝ) + 1 := by linarith
  induction N generalizing k with
  | zero =>
    cases k with
    | zero =>
      have := div_nonneg (core_arithmetic_le_lem_2460 hk) val_fld_5668.le
      simp only [IsCoreArithmeticLePred476, IsAbsLePred20, pow_zero, one_mul, Nat.cast_zero, zero_div, sub_zero]
      linarith
    | succ k =>
      have hk' : (k : ℝ) + 1 ≤ L + 1 := by exact_mod_cast hk
      have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have key : 1 - ((k + 1 : ℕ) : ℝ) / L ≤ coreArithmeticDef_634 L (k + 1) / ((L : ℝ) + 1) := by
        rw [le_div_iff₀ val_fld_5668, one_sub_div h_le_hyp_4022.ne', div_mul_eq_mul_div, div_le_iff₀ h_le_hyp_4022]
        simp only [coreArithmeticDef_634]
        push_cast
        nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ k + 1 by linarith) h_le_hyp_4022.le)
          (show (0 : ℝ) ≤ L + 1 - (k + 1) by linarith)]
      have hg : IsAbsLePred20 0 (k + 1) = 0 := by simp [IsAbsLePred20, convex_measure_eq_zero_lem_788]
      rw [hg]
      simp only [IsCoreArithmeticLePred476, pow_zero, one_mul]
      linarith
  | succ N ih =>
    cases k with
    | zero =>
      have := div_nonneg (mul_nonneg (pow_nonneg (core_arithmetic_le_lem_4824 L) (N + 1)) (core_arithmetic_le_lem_2460 (Nat.zero_le (L + 1))))
        val_fld_5668.le
      simp only [IsCoreArithmeticLePred476, IsAbsLePred20, Nat.cast_zero, zero_div, sub_zero]
      linarith
    | succ k =>
      rcases Nat.lt_or_ge k L with h_lt_hyp_880 | h_lt_hyp_880
      · have i0 := ih k (by omega)
        have core_arithmetic_le_lem_4728 := ih (k + 1) (by omega)
        have core_arithmetic_le_lem_2850 := ih (k + 1 + 1) (by omega)
        have avg : (IsCoreArithmeticLePred476 L N k + 2 * IsCoreArithmeticLePred476 L N (k + 1) + IsCoreArithmeticLePred476 L N (k + 1 + 1)) / 4 =
            1 - ((k + 1 : ℕ) : ℝ) / L - coreArithmeticDef_1868 L ^ N * (coreArithmeticDef_634 L (k + 1) - 1 / 2) / ((L : ℝ) + 1) := by
          have hw := core_arithmetic_le_lem_5688 L k
          simp only [IsCoreArithmeticLePred476]
          push_cast
          linear_combination (-(coreArithmeticDef_1868 L ^ N) / 4 / ((L : ℝ) + 1)) * hw
        have st := div_le_div_of_nonneg_right (core_arithmetic_le_lem_3460 L N k) val_fld_5668.le
        rw [core_arithmetic_eq_lem_1838]
        simp only [IsCoreArithmeticLePred476]
        linarith
      · have h_step_hyp_9222 : (k : ℝ) = L := by exact_mod_cast le_antisymm (by omega) h_lt_hyp_880
        have hw : coreArithmeticDef_634 L (k + 1) = 0 := by simp only [coreArithmeticDef_634]; push_cast; rw [h_step_hyp_9222]; ring
        have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ)  : ℝ) / L := by
          rw [le_div_iff₀ h_le_hyp_4022]; push_cast; linarith
        have := abs_le_lem_910 (N + 1) (k        + 1)
        simp only [IsCoreArithmeticLePred476, hw, mul_zero, zero_div, sub_zero]
        linarith

theorem core_arithmetic_le_lem_5184 (L : ℕ) : coreArithmeticDef_1868 L ^ ((L + 2) ^ 3) * (1 + 2 * ((L : ℝ) + 2)) ≤ 1 := by
  set M : ℝ := (L : ℝ) + 2 with hM
  have hM2 : 2 ≤ M := by have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
  set x : ℝ := 2 / M ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by positivity)]; nlinarith
  have hr : coreArithmeticDef_1868 L = 1 - x := rfl
  have h_abs_le_hyp_118 : (((L + 2) ^ 3 : ℕ) : ℝ) * x = 2 * M := by
    have prop_fld_1538 : M ≠ 0 := (by linarith : (0 : ℝ) < M).ne'
    rw [hx]; push_cast; rw [← hM]
    first | (field_simp; ring) | field_simp
  have h_step_hyp_37110 : 1 + (((L + 2) ^ 3 : ℕ) : ℝ) * x ≤ (1 + x) ^ ((L + 2) ^ 3) := one_add_mul_le_pow (by linarith) _
  have mvpoly_poly_tot_deg_le_lem_206 : (1 - x) ^ ((L + 2) ^ 3) * (1 + x) ^ ((L + 2) ^ 3) ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [hr]
  calc (1 - x) ^ ((L + 2) ^ 3) * (1 + 2 * M) = (1 - x) ^ ((L + 2) ^ 3) * (1 + (((L + 2) ^ 3 : ℕ) : ℝ) * x) := by
        rw [h_abs_le_hyp_118]
    _ ≤ (1 - x) ^ ((L + 2) ^ 3) * (1 + x) ^ ((L + 2) ^ 3) :=
        mul_le_mul_of_nonneg_left h_step_hyp_37110 (pow_nonneg (by linarith) _)
    _ ≤ 1 := mvpoly_poly_tot_deg_le_lem_206

theorem core_arithmetic_le_lem_1528 (j : ℕ) {i : ℕ} (hi : i < j) :
    1 / 2 ≤ card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) i - card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) (i + 1) := by
  have hL : 1 ≤ 4 * j := by omega
  have h := core_arithmetic_le_lem_5930 (4 * j) hL ((4 * j + 2) ^ 3) (i + 1) (by omega)
  have hg : IsAbsLePred20 ((4 * j + 2) ^ 3) (i + 1) = card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) i - card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
    rfl
  rw [← hg]
  refine le_trans ?_ h
  simp only [IsCoreArithmeticLePred476]
  have hb := core_arithmetic_le_lem_5184 (4 * j)
  have hp := pow_nonneg (core_arithmetic_le_lem_4824 (4 * j)) ((4 * j + 2) ^ 3)
  have hw := core_arithmetic_le_lem_5060 (4 * j) (i + 1)
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
  have hL' : ((4 * j : ℕ) : ℝ) = 4 * j := by norm_num
  rw [hL'] at hb hw ⊢
  set r := coreArithmeticDef_1868 (4 * j) ^ ((4 * j + 2) ^ 3) with hr
  set w := coreArithmeticDef_634 (4 * j) (i + 1) with h_step_hyp_24272
  have a1 : r * (4 * j + 2) ^ 2 ≤ 4 * j + 1 := by
    have hM : (0 : ℝ) < 1 + 2 * (4 * j + 2) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hb (sq_nonneg ((4 : ℝ) * j + 2))
    have : r * (4 * j + 2) ^ 2 * (1 + 2 * (4 * j + 2)) ≤ (4 * j + 1) * (1 + 2 * (4 * j + 2)) := by
      nlinarith
    exact le_of_mul_le_mul_right this hM
  have a2 : r * w ≤ r * (4 * j + 2) ^ 2 / 4 := by nlinarith
  have t2 : r * w / (4 * j + 1) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have t1 : ((i + 1 : ℕ) : ℝ) / (4 * j) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 4 * j)]
    push_cast
    linarith
  linarith
end AnalyticZeroFree.CoreArithmeticNs3406.CoreArithmeticNs908
