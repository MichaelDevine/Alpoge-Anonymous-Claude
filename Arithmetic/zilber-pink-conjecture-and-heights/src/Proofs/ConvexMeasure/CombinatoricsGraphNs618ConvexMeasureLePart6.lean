module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs680

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree

open AnalyticZeroFree.WittSubspaceNs8

theorem convex_measure_le_lem_2722 (B : ℕ) : 0 < convexMeasureDef_444 B := by
  unfold convexMeasureDef_444
  positivity

theorem convex_measure_le_lem_1314 (B : ℕ) : 1 ≤ convexMeasureDef_444 B := by
  unfold convexMeasureDef_444
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem convex_measure_le_lem_2496 {B : ℕ} (hB : 2 ≤ B) : convexMeasureDef_444 B ≤ 7 / 3 := by
  unfold convexMeasureDef_444
  have h2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem convex_measure_lt_lem_44 (B : ℕ) : 0 < convexMeasureDef_282 B := by
  unfold convexMeasureDef_282
  positivity

theorem convex_measure_lt_lem_28 (B : ℕ) : convexMeasureDef_444 B * (1 / (2 * ((B : ℝ) + 5))) = convexMeasureDef_282 B := by
  unfold convexMeasureDef_444 convexMeasureDef_282
  rw [div_mul_div_comm, mul_one, div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem convex_measure_le_lem_1542 (B₁ : ℕ) : (0 : ℝ) < convexMeasureDef_900 B₁ := by
  unfold convexMeasureDef_900
  positivity

theorem convex_measure_lt_lem_100 (m : ℕ) {wd r : ℝ} (h_deriv_hyp_20 : 0 < wd) (hr : 0 < r) {B : ℕ} (hB : 1 ≤ B) :
    0 < convexMeasureDef_580 m wd r B := by
  unfold convexMeasureDef_580
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  exact div_pos (mul_pos (mul_pos (mul_pos (convex_measure_le_lem_2722 B) (convex_measure_le_lem_1542 _)) hr) h_deriv_hyp_20) (by positivity)

theorem convex_measure_eq_lem_3918 (m : ℕ) {wd r : ℝ} (h_deriv_hyp_20 : 0 < wd) (hr : 0 < r) {B : ℕ} (hB : 1 ≤ B)
    (μ : ℝ) :
    convexMeasureDef_444 B * (2 * μ / convexMeasureDef_580 m wd r B) = 4 * B * (μ / (r * wd)) / convexMeasureDef_900 (convexMeasureDef_534 m) := by
  unfold convexMeasureDef_580
  have hg := (convex_measure_le_lem_2722 B).ne'
  have hW := (convex_measure_le_lem_1542 (convexMeasureDef_534 m)).ne'
  have hB' : (B : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem convex_measure_eq_lem_778 (γ e : ℝ) (N : ℕ) : CoreArithmeticNs3406.card_exists_lem_2 (max γ 0) e N = CoreArithmeticNs3406.card_exists_lem_2 γ e N := by
  unfold CoreArithmeticNs3406.card_exists_lem_2
  rw [show CoreArithmeticNs3406.matrixLinearDef_20 (max γ 0) e = CoreArithmeticNs3406.matrixLinearDef_20 γ e from funext (core_arithmetic_eq_lem_25066 γ e)]

theorem convex_measure_eq_lem_1450 (γ : ℝ) (B N i : ℕ) :
    convexMeasureDef_444 B * CoreArithmeticNs3406.card_exists_lem_2 γ (1 / (2 * ((B : ℝ) + 5))) N i = CoreArithmeticNs3406.card_exists_lem_2 (convexMeasureDef_444 B * γ) (convexMeasureDef_282 B) N i := by
  rw [← convex_measure_lt_lem_28 B, abs_le_lem_1796 (convex_measure_le_lem_2722 B)]
  simp only [Pi.smul_apply, smul_eq_mul]

theorem log_le_lem_676 (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) :=
  mul_nonneg (Real.log_nonneg (by have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
                                  linarith))
    (by linarith [convex_measure_lt_lem_44 B])

theorem convex_measure_le_lem_2366 (k : ℕ) (lam μ : ℝ) : convexMeasureDef_92 k lam μ ≤ 1 - 2 * μ / lam := by
  unfold convexMeasureDef_92
  have := min_le_left 1 (μ * k / lam)
  linarith

theorem convex_measure_le_lem_398 (m k : ℕ) {wd r : ℝ} (h_deriv_hyp_20 : 0 < wd) (hr : 0 < r) (μ : ℝ) (i : ℕ) :
    logSumDef_16 m k wd r μ i ≤ logSumDef_6 (convexMeasureDef_534 m) (μ / (r * wd)) i := by
  unfold logSumDef_16 logSumDef_6
  apply Finset.sum_le_sum
  intro B hB
  have hB1 : 1 ≤ B := le_trans (by norm_num) (Finset.mem_Icc.1 hB).1
  rw [mul_assoc, convex_measure_eq_lem_1450]
  apply mul_le_mul_of_nonneg_left _ (log_le_lem_676 B)
  apply abs_eq_zero_of_mono_lem _ _ _ i
  unfold convexMeasureDef_722
  apply le_max_of_le_left
  have h1 := mul_le_mul_of_nonneg_left (convex_measure_le_lem_2366 k (convexMeasureDef_580 m wd r B) μ) (convex_measure_le_lem_2722 B).le
  rw [mul_sub, mul_one, convex_measure_eq_lem_3918 m h_deriv_hyp_20 hr hB1] at h1
  exact h1

theorem convex_measure_eq_lem_3390 {m k : ℕ} {wd r j₀ μ : ℝ} (h_deriv_hyp_20 : 0 < wd) (hr : 0 < r) (norm_le_lem_480 : r ≤ 2)
    (hk : 2 * ((m : ℝ) * wd) ≤ k * j₀) (hμ : j₀ ≤ μ) (i : ℕ) :
    logSumDef_16 m k wd r μ i = logSumDef_6 (convexMeasureDef_534 m) (μ / (r * wd)) i := by
  unfold logSumDef_16 logSumDef_6
  apply Finset.sum_congr rfl
  intro B hB
  have val_fld_2436 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  have hB1 : 1 ≤ B := le_trans (by norm_num) val_fld_2436
  have val_fld_3706 : B ≤ convexMeasureDef_534 m := (Finset.mem_Icc.1 hB).2
  have val_fld_4140 := convex_measure_lt_lem_100 m h_deriv_hyp_20 hr hB1
  have hW : (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) ≤ m := by
    have h3 : 1 ≤ m / 4 := by unfold convexMeasureDef_534 at val_fld_3706; omega
    have : convexMeasureDef_900 (convexMeasureDef_534 m) ≤ m := by
      unfold convexMeasureDef_900 convexMeasureDef_534
      have := Nat.mul_div_le m 4
      omega
    exact_mod_cast this
  have h_step_hyp_24042 : convexMeasureDef_580 m wd r B ≤ μ * k := by
    have hB' : (2 : ℝ) ≤ B := by exact_mod_cast val_fld_2436
    have hg := convex_measure_le_lem_2496 val_fld_2436
    have hg0 := (convex_measure_le_lem_2722 B).le
    have h1 : convexMeasureDef_580 m wd r B ≤ 2 * ((m : ℝ) * wd) := by
      unfold convexMeasureDef_580
      rw [div_le_iff₀ (by positivity)]
      have h_prod_ne_zero_hyp_6 : (0 : ℝ) ≤ convexMeasureDef_900 (convexMeasureDef_534 m) := (convex_measure_le_lem_1542 _).le
      have e1 : convexMeasureDef_444 B * convexMeasureDef_900 (convexMeasureDef_534 m) ≤ 7 / 3 * m :=
        mul_le_mul hg hW h_prod_ne_zero_hyp_6 (by norm_num)
      have e2 : convexMeasureDef_444 B * convexMeasureDef_900 (convexMeasureDef_534 m) * r ≤ 7 / 3 * m * 2 :=
        mul_le_mul e1 norm_le_lem_480 hr.le (by positivity)
      have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_right e2 h_deriv_hyp_20.le
      have hmw : 0 ≤ (m : ℝ) * wd := by positivity
      have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_left hB' hmw
      linarith
    have h2 : (k : ℝ) * j₀ ≤ k * μ := mul_le_mul_of_nonneg_left hμ (by positivity)
    linarith
  have artin_galois_exists_of_submodule_matrix_lem : min 1 (μ * k / convexMeasureDef_580 m wd r B) = 1 :=
    min_eq_left ((one_le_div val_fld_4140).2 h_step_hyp_24042)
  have h_step_hyp_3440 : max (convexMeasureDef_444 B * convexMeasureDef_92 k (convexMeasureDef_580 m wd r B) μ) 0 =
      convexMeasureDef_722 (convexMeasureDef_534 m) B (μ / (r * wd)) := by
    unfold convexMeasureDef_722 convexMeasureDef_92
    rw [artin_galois_exists_of_submodule_matrix_lem]
    congr 1
    rw [show 2 * (1 : ℝ) - 1 - 2 * μ / convexMeasureDef_580 m wd r B = 1 - 2 * μ / convexMeasureDef_580 m wd r B by ring, mul_sub,
      mul_one, convex_measure_eq_lem_3918 m h_deriv_hyp_20 hr hB1]
  rw [mul_assoc, convex_measure_eq_lem_1450, ← convex_measure_eq_lem_778, h_step_hyp_3440]

theorem convex_measure_eq_zero_lem_114 {m k : ℕ} {wd r μ : ℝ} (h_deriv_hyp_20 : 0 < wd) (hr : 0 < r) (hk : 1 ≤ k)
    (hμ : μ ≤ r * wd / (2 * k)) (i : ℕ) : logSumDef_16 m k wd r μ i = 0 := by
  unfold logSumDef_16
  apply Finset.sum_eq_zero
  intro B hB
  have val_fld_2436 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  have hB1 : 1 ≤ B := le_trans (by norm_num) val_fld_2436
  have val_fld_3706 : B ≤ convexMeasureDef_534 m := (Finset.mem_Icc.1 hB).2
  have val_fld_4140 := convex_measure_lt_lem_100 m h_deriv_hyp_20 hr hB1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_hyp_24042 : 2 * (r * wd) ≤ convexMeasureDef_580 m wd r B := by
    unfold convexMeasureDef_580
    have hB' : (0 : ℝ) < B := by positivity
    rw [le_div_iff₀ (by positivity)]
    have hW : 4 * ((B : ℝ) + 1) ≤ convexMeasureDef_900 (convexMeasureDef_534 m) := by
      unfold convexMeasureDef_900
      have : (B : ℝ) ≤ convexMeasureDef_534 m := by exact_mod_cast val_fld_3706
      push_cast
      linarith
    have hg := convex_measure_le_lem_1314 B
    have hrw : 0 < r * wd := mul_pos hr h_deriv_hyp_20
    have e1 : 4 * ((B : ℝ) + 1) ≤ convexMeasureDef_444 B * convexMeasureDef_900 (convexMeasureDef_534 m) := by
      nlinarith [(convex_measure_le_lem_1542 (convexMeasureDef_534 m)).le]
    nlinarith
  have hneg : convexMeasureDef_92 k (convexMeasureDef_580 m wd r B) μ ≤ 0 := by
    unfold convexMeasureDef_92
    have hm1 := min_le_right 1 (μ * k / convexMeasureDef_580 m wd r B)
    rcases le_or_gt μ 0 with h0 | h0
    · have e1 : μ * k / convexMeasureDef_580 m wd r B ≤ μ / convexMeasureDef_580 m wd r B := by
        apply div_le_div_of_nonneg_right _ val_fld_4140.le
        nlinarith
      have e2 : μ / convexMeasureDef_580 m wd r B ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 val_fld_4140.le
      have matrix_linear_eq_lem_9940 : 2 * μ / convexMeasureDef_580 m wd r B = 2 * (μ / convexMeasureDef_580 m wd r B) := by ring
      linarith
    · have e1 : μ * k ≤ r * wd / 2 := by
        have h_lt_hyp_660 : (0 : ℝ) < k := by linarith
        rw [le_div_iff₀ (by positivity), mul_comm] at hμ
        nlinarith
      have e2 : μ * k / convexMeasureDef_580 m wd r B ≤ 1 / 4 := by
        rw [div_le_iff₀ val_fld_4140]
        linarith
      have matrix_linear_eq_lem_9940 : 0 ≤ 2 * μ / convexMeasureDef_580 m wd r B := div_nonneg (by linarith) val_fld_4140.le
      linarith
  have hle : convexMeasureDef_444 B * convexMeasureDef_92 k (convexMeasureDef_580 m wd r B) μ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (convex_measure_le_lem_2722 B).le hneg
  rw [mul_assoc, convex_measure_eq_lem_1450, core_arithmetic_eq_zero_lem_310 hle (convex_measure_lt_lem_44 B).le]
  simp

theorem convex_measure_le_lem_3060 (m k : ℕ) (wd r μ : ℝ) (i : ℕ) : 0 ≤ logSumDef_16 m k wd r μ i := by
  unfold logSumDef_16
  apply Finset.sum_nonneg
  intro B _
  exact mul_nonneg (mul_nonneg (log_le_lem_676 B) (convex_measure_le_lem_2722 B).le) (mono_abs_le_lem_28 _ _ _ i)

theorem measurable_eq_lem_80 (m k : ℕ) (wd r μ : ℝ) : Antitone (logSumDef_16 m k wd r μ) := by
  intro i j hij
  unfold logSumDef_16
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (cont_eq_lem_284 _ _ _ hij) (mul_nonneg (log_le_lem_676 B) (convex_measure_le_lem_2722 B).le)

theorem cont_eq_of_measurable_lem (m k : ℕ) (wd r : ℝ) (i : ℕ) : Measurable fun μ : ℝ => logSumDef_16 m k wd r μ i := by
  unfold logSumDef_16
  apply Continuous.measurable
  apply continuous_finsetSum
  intro B _
  apply continuous_const.mul
  apply (abs_eq_of_cont_lem _ _ _).comp
  unfold convexMeasureDef_92
  fun_prop

end AnalyticZeroFree
