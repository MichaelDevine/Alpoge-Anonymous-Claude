module
public import Proofs.CoreArithmetic.WittSubspaceNs8CoreArithmetic2860

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.WittSubspaceNs8

open AnalyticZeroFree.CoreArithmeticNs3406 MeasureTheory Set
open scoped ENNReal

def convexMeasureDef_900 (B₁ : ℕ) : ℕ := 4 * (B₁ + 1)

def convexMeasureDef_282 (B : ℕ) : ℝ := 1 / (2 * B + 2)

def convexMeasureDef_444 (B : ℕ) : ℝ := ((B : ℝ) + 5) / ((B : ℝ) + 1)

def convexMeasureDef_722 (B₁ B : ℕ) (μ : ℝ) : ℝ := max (convexMeasureDef_444 B - 4 * B * μ / convexMeasureDef_900 B₁) 0

def logSumDef_6 (B₁ : ℕ) (μ : ℝ) (i : ℕ) : ℝ :=
  ∑ B ∈ Finset.Icc 2 B₁,
    Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * card_exists_lem_2 (convexMeasureDef_722 B₁ B μ) (convexMeasureDef_282 B) (combinatorics_graph_le_lem_1572 B) i

def logDef_4 (B₁ : ℕ) : ℝ := 6 * Real.log (convexMeasureDef_900 B₁)

private lemma convex_measure_lt_lem_98 (B₁ : ℕ) : (convexMeasureDef_900 B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by
  unfold convexMeasureDef_900; push_cast; ring

private lemma convex_measure_lt_lem_96 (B₁ : ℕ) : (0 : ℝ) < convexMeasureDef_900 B₁ := by
  rw [convex_measure_lt_lem_98]; positivity

private lemma convex_measure_lt_lem_94 (B : ℕ) : 0 < convexMeasureDef_282 B := by
  unfold convexMeasureDef_282; positivity

private lemma convex_measure_le_lem_4092 (B : ℕ) : 0 < convexMeasureDef_444 B := by
  unfold convexMeasureDef_444; positivity

private lemma convex_measure_le_lem_1880 {B : ℕ} (hB : 2 ≤ B) : convexMeasureDef_444 B ≤ 7 / 3 := by
  have h_subset_hyp_210 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  unfold convexMeasureDef_444
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma log_le_lem_988 (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) := by
  apply mul_nonneg
  · apply Real.log_nonneg
    have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith
  · have := convex_measure_lt_lem_94 B
    linarith

private lemma convex_measure_le_lem_3430 (B₁ B : ℕ) {μ ν : ℝ} (h : μ ≤ ν) :
    convexMeasureDef_722 B₁ B ν ≤ convexMeasureDef_722 B₁ B μ := by
  unfold convexMeasureDef_722
  apply max_le_max _ le_rfl
  have : 4 * (B : ℝ) * μ / convexMeasureDef_900 B₁ ≤ 4 * B * ν / convexMeasureDef_900 B₁ := by gcongr
  linarith

private lemma log_sum_le_of_prime_lem_58 (n : ℕ) :
    ∑ B ∈ Finset.Icc 2 n, Real.log (1 + 1 / (B : ℝ)) ≤ Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Finset.Icc_eq_empty (by norm_num)]
      simp only [Finset.sum_empty]
      apply Real.log_nonneg
      norm_num
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : Real.log ((n : ℝ) + 1) + Real.log (1 + 1 / ((n + 1 : ℕ) : ℝ)) =
          Real.log (((n + 1 : ℕ) : ℝ) + 1) := by
        rw [← Real.log_mul h1.ne' (by positivity)]
        congr 1
        push_cast
        field_simp
      linarith

private lemma log_sum_le_lem_92 (B₁ : ℕ) :
    ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) ≤ Real.log (convexMeasureDef_900 B₁) := by
  refine (log_sum_le_of_prime_lem_58 B₁).trans (Real.log_le_log (by positivity) ?_)
  rw [convex_measure_lt_lem_98]
  have : (0 : ℝ) ≤ B₁ := Nat.cast_nonneg _
  linarith

private lemma supp_tot_deg_le_of_mvpoly_poly_lem_4 (B₁ : ℕ) {B : ℕ} (hB : 2 ≤ B) {μ : ℝ} (hμ : 0 ≤ μ) (i : ℕ) :
    Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) *
        card_exists_lem_2 (convexMeasureDef_722 B₁ B μ) (convexMeasureDef_282 B) (combinatorics_graph_le_lem_1572 B) i ≤ Real.log (1 + 1 / (B : ℝ)) * 6 := by
  have he := convex_measure_lt_lem_94 B
  have h_le_hyp_8336 : 0 ≤ convexMeasureDef_722 B₁ B μ := le_max_right _ _
  have h_step_hyp_17702 : convexMeasureDef_722 B₁ B μ ≤ convexMeasureDef_444 B := by
    unfold convexMeasureDef_722
    apply max_le _ (convex_measure_le_lem_4092 B).le
    have : 0 ≤ 4 * (B : ℝ) * μ / convexMeasureDef_900 B₁ :=
      div_nonneg (mul_nonneg (by positivity) hμ) (Nat.cast_nonneg _)
    linarith
  have hτ := convex_measure_le_lem_1880 hB
  have h1 := abs_le_lem_1608 h_le_hyp_8336 he (combinatorics_graph_le_lem_1572 B) i
  have h2 := core_arithmetic_le_lem_4792 h_le_hyp_8336 he i
  have h_le_hyp_11176 : 0 ≤ 4 * convexMeasureDef_282 B * (i : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg i)
  have h3 : max (convexMeasureDef_722 B₁ B μ - 4 * convexMeasureDef_282 B * i) 0 ≤ convexMeasureDef_722 B₁ B μ :=
    max_le (by linarith) h_le_hyp_8336
  have h5 : (max (convexMeasureDef_722 B₁ B μ - 4 * convexMeasureDef_282 B * i) 0) ^ 2 ≤ 6 := by
    have := pow_le_pow_left₀ (le_max_right _ _) h3 2
    nlinarith
  have core_arithmetic_eq_lem_23628 : 8 * convexMeasureDef_282 B * card_exists_lem_2 (convexMeasureDef_722 B₁ B μ) (convexMeasureDef_282 B) (combinatorics_graph_le_lem_1572 B) i ≤ 6 := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 8 * convexMeasureDef_282 B)
    linarith
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 diff_on_diff_exists_lem_8

theorem convex_measure_eq_lem_1124 (B₁ : ℕ) (μ : ℝ) : Antitone (logSumDef_6 B₁ μ) := by
  intro i j hij
  unfold logSumDef_6
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (cont_eq_lem_284 _ _ _ hij) (log_le_lem_988 B)

theorem convex_measure_le_lem_1896 (B₁ i : ℕ) : Antitone fun μ : ℝ => logSumDef_6 B₁ μ i := by
  intro μ ν hμν
  unfold logSumDef_6
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (abs_eq_zero_of_mono_lem _ _ (convex_measure_le_lem_3430 B₁ B hμν) i) (log_le_lem_988 B)

theorem convex_measure_le_lem_3410 {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ : ℝ} (hμ : 0 ≤ μ) (i : ℕ) :
    logSumDef_6 B₁ μ i ≤ logDef_4 B₁ := by
  unfold logSumDef_6 logDef_4
  calc ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) *
          card_exists_lem_2 (convexMeasureDef_722 B₁ B μ) (convexMeasureDef_282 B) (combinatorics_graph_le_lem_1572 B) i
      ≤ ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) * 6 := by
        apply Finset.sum_le_sum
        intro B hB
        exact supp_tot_deg_le_of_mvpoly_poly_lem_4 B₁ (Finset.mem_Icc.mp hB).1 hμ i
    _ = 6 * ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun B _ => by ring
    _ ≤ 6 * Real.log (convexMeasureDef_900 B₁) := by
        have := log_sum_le_lem_92 B₁
        linarith

theorem convex_measure_eq_zero_lem_362 {B₁ : ℕ} {μ : ℝ} (hμ : (convexMeasureDef_900 B₁ : ℝ) / 3 ≤ μ) (i : ℕ) :
    logSumDef_6 B₁ μ i = 0 := by
  unfold logSumDef_6
  apply Finset.sum_eq_zero
  intro B hB
  have val_fld_2436 : (2 : ℝ) ≤ B := by exact_mod_cast (Finset.mem_Icc.mp hB).1
  have hm := convex_measure_lt_lem_96 B₁
  have hγ : convexMeasureDef_722 B₁ B μ = 0 := by
    unfold convexMeasureDef_722
    apply max_eq_right
    have h1 : 4 * (B : ℝ) / 3 ≤ 4 * B * μ / convexMeasureDef_900 B₁ := by
      rw [le_div_iff₀ hm]
      have : (0 : ℝ) ≤ 4 * B := by positivity
      nlinarith
    have h2 : convexMeasureDef_444 B ≤ 4 * (B : ℝ) / 3 := by
      unfold convexMeasureDef_444
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [hγ, core_arithmetic_eq_zero_lem_310 le_rfl (convex_measure_lt_lem_94 B).le]
  simp

theorem convex_measure_eq_zero_lem_76 {B₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) {i : ℕ}
    (hi : (convexMeasureDef_900 B₁ : ℝ) / 8 + 2 ≤ i) : logSumDef_6 B₁ μ i = 0 := by
  unfold logSumDef_6
  apply Finset.sum_eq_zero
  intro B hB
  have val_fld_2436 : (2 : ℝ) ≤ B := by exact_mod_cast (Finset.mem_Icc.mp hB).1
  have h_nat_deg_eq_hyp_30 : (B : ℝ) ≤ B₁ := by exact_mod_cast (Finset.mem_Icc.mp hB).2
  have hm := convex_measure_lt_lem_96 B₁
  have he := convex_measure_lt_lem_94 B
  have h_le_hyp_8336 : 0 ≤ convexMeasureDef_722 B₁ B μ := le_max_right _ _
  have hτ := convex_measure_le_lem_4092 B
  have h_step_hyp_17702 : convexMeasureDef_722 B₁ B μ < convexMeasureDef_444 B := by
    unfold convexMeasureDef_722
    have : 0 < 4 * (B : ℝ) * μ / convexMeasureDef_900 B₁ := by positivity
    exact max_lt (by linarith) hτ
  have h_le_hyp_11482 : convexMeasureDef_722 B₁ B μ / (4 * convexMeasureDef_282 B) = convexMeasureDef_722 B₁ B μ * ((B : ℝ) + 1) / 2 := by
    unfold convexMeasureDef_282
    field_simp
    ring
  have h_eq_hyp_1930 : convexMeasureDef_444 B * ((B : ℝ) + 1) = B + 5 := by
    unfold convexMeasureDef_444
    field_simp
  have hx : convexMeasureDef_722 B₁ B μ / (4 * convexMeasureDef_282 B) + 1 / 2 < ((i + 1 : ℕ) : ℝ) := by
    rw [h_le_hyp_11482]
    push_cast
    rw [convex_measure_lt_lem_98] at hi
    have : convexMeasureDef_722 B₁ B μ * ((B : ℝ) + 1) < B + 5 := by
      rw [← h_eq_hyp_1930]
      exact mul_lt_mul_of_pos_right h_step_hyp_17702 (by positivity)
    linarith
  have hfix : coreArithmeticDef_2056 (convexMeasureDef_722 B₁ B μ) (convexMeasureDef_282 B) ≤ i := by
    unfold coreArithmeticDef_2056
    have := (Nat.floor_lt (by positivity)).mpr hx
    omega
  rw [core_arithmetic_eq_zero_lem_162 h_le_hyp_8336 he _ hfix]
  simp

end AnalyticZeroFree.WittSubspaceNs8
