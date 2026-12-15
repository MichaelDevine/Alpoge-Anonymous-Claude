module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs820

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

theorem convex_measure_eq_lem_4536 (n : ℕ) (c d : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    sumIntegralDef n (c • a) (d • b) = (c : ℝ) * d * sumIntegralDef n a b := by
  unfold sumIntegralDef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem sqrt_zmod_le_lem (c : ℝ≥0) (P : AbelianHeightsNs136) (h η : ℝ) : (c • P).convex_measure_eq_lem_2594 h η = c • P.convex_measure_eq_lem_2594 h η := by
  funext j μ
  by_cases hμ : 0 < μ <;> simp [AbelianHeightsNs136.convex_measure_eq_lem_2594, hμ]

theorem sqrt_le_of_zmod_lem_2 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc q a) (J' : w.ConvexMeasureNs1206 sc q b) (c d : ℝ≥0) (hcd : c • a = d • b) {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) :
    dist (c • J.Y X) (d • J'.Y X) ≤ ((c : ℝ) + d) * Real.sqrt (100 * sc.e * sc.T) := by
  have h1 := J.abs_le_of_zmod_lem w hX
  have h2 := J'.abs_le_of_zmod_lem w hX
  have h3 := J.abs_le_lem_896 w J' hX
  set E := 100 * sc.e * sc.T with hE
  have h_step_hyp_4904 : 0 ≤ E := by
    have := sc.polynomial_rings_lt_lem_40
    have : (0 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
    positivity
  have hG : (c : ℝ) ^ 2 * sumIntegralDef sc.n a a + (d : ℝ) ^ 2 * sumIntegralDef sc.n b b -
      2 * (c * d * sumIntegralDef sc.n a b) = 0 := by
    have e1 : (c : ℝ) ^ 2 * sumIntegralDef sc.n a a = sumIntegralDef sc.n (c • a) (c • a) := by
      rw [convex_measure_eq_lem_4536]; ring
    have e2 : (d : ℝ) ^ 2 * sumIntegralDef sc.n b b = sumIntegralDef sc.n (d • b) (d • b) := by
      rw [convex_measure_eq_lem_4536]; ring
    have matrix_linear_eq_lem_9940 : (c : ℝ) * d * sumIntegralDef sc.n a b = sumIntegralDef sc.n (c • a) (d • b) := by
      rw [convex_measure_eq_lem_4536]
    rw [e1, e2, matrix_linear_eq_lem_9940, hcd]
    ring
  have has_deriv_eq_lem_62 : dist (c • J.Y X) (d • J'.Y X) ^ 2 =
      (c : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (J.Y X) ^ 2 + (d : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (J'.Y X) ^ 2 - 2 * (c * d * tensorLiouvilleDef_126 (J.Y X) (J'.Y X)) := by
    have hip : tensorLiouvilleDef_126 (c • J.Y X) (d • J'.Y X) = c * d * tensorLiouvilleDef_126 (J.Y X) (J'.Y X) := by
      rw [convex_measure_le_lem_1476]
    rw [← hip]
    unfold tensorLiouvilleDef_126
    rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_6884]
    ring
  have hc0 : (0 : ℝ) ≤ c := c.2
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := d.2
  have hb1 := abs_le.1 h1
  have hb2 := abs_le.1 h2
  have h_mem_hyp_4052 := abs_le.1 h3
  have hsq : dist (c • J.Y X) (d • J'.Y X) ^ 2 ≤ (((c : ℝ) + d) * Real.sqrt E) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h_step_hyp_4904, has_deriv_eq_lem_62]
    have linear_recurrence_eq_lem_486 : (c : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (J.Y X) ^ 2 ≤ (c : ℝ) ^ 2 * (sumIntegralDef sc.n a a + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have linear_recurrence_eq_lem_500 : (d : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (J'.Y X) ^ 2 ≤ (d : ℝ) ^ 2 * (sumIntegralDef sc.n b b + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have linear_recurrence_eq_lem_320 : (c : ℝ) * d * (sumIntegralDef sc.n a b - E) ≤ c * d * tensorLiouvilleDef_126 (J.Y X) (J'.Y X) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc0 core_arithmetic_exists_lem_828)
    nlinarith [hG]
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (add_nonneg hc0 core_arithmetic_exists_lem_828) (Real.sqrt_nonneg _))
    (by norm_num)).1 hsq

theorem convex_measure_le_lem_3310 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) : CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k ≤ 1 := by
  unfold CoreArithmeticNs130.primePrimeDef_36 CoreArithmeticNs130.artinGaloisDef_26
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  · exact le_rfl
  · exact zero_le_one
  · exact zero_le_one

theorem convex_measure_eq_zero_lem_450 {r : ℕ} (hr : 1 ≤ r) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (hj : r ≤ j) (k : ℤ) :
    CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k = 0 := by
  unfold CoreArithmeticNs130.primePrimeDef_36 CoreArithmeticNs130.artinGaloisDef_26
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hj' : (r : ℝ) ≤ j := by exact_mod_cast hj
  split_ifs with h1 h2 h3
  · rw [Real.toNNReal_eq_zero, sub_nonpos, le_div_iff₀ hr']
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  · omega
  · rfl
  · rfl

theorem convex_measure_le_lem_3618 {r : ℕ} {η : ℝ} {k₀ : ℤ} (hη : 0 < η) (hk₀ : k₀ ≤ 0) (i j : ℕ) (k : ℤ) (h : CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k ≠ 0) :
    k₀ ≤ k ∧ k < logDef_50 η := by
  unfold CoreArithmeticNs130.primePrimeDef_36 at h
  unfold logDef_50
  split_ifs at h with h1 h2
  · exact ⟨le_trans hk₀ h1.1, h1.2⟩
  · refine ⟨h2.1, lt_of_lt_of_le h2.2 ?_⟩
    exact Int.ceil_nonneg (div_pos (Real.log_pos one_lt_two) hη).le
  all_goals exact absurd rfl h

theorem measurable_eq_lem_108 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : CombinatoricsGraphNs h η β r k₀) {P : AbelianHeightsNs136} {i : ℕ} (c : ℝ≥0) (hc : c ≤ 1)
    (h_eq_hyp_7536 : ∀ j k, (P j k : ℝ) ≤ r * ((P j k : ℝ) - P (j + 1) k))
    (hle : ∀ j k, P j k ≤ CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k) :
    (c • P).ConvexMeasureSitesNs2 r k₀ (logDef_50 η) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast hN.prop_fld_2116
  have hanti : ∀ k, Antitone fun j => P j k := by
    intro k
    refine antitone_nat_of_succ_le fun j => ?_
    have h1 := h_eq_hyp_7536 j k
    have h0 : (0 : ℝ) ≤ P j k := (P j k).2
    have : ((P (j + 1) k : ℝ≥0) : ℝ) ≤ P j k := by
      by_contra hlt
      push Not at hlt
      have : (r : ℝ) * ((P j k : ℝ) - P (j + 1) k) < 0 := mul_neg_of_pos_of_neg hr (by linarith)
      linarith
    exact_mod_cast this
  refine ⟨fun k j j' h_step_hyp_38906 => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hanti k h_step_hyp_38906
  · simp only [Pi.smul_apply, smul_eq_mul]
    calc c * P j k ≤ 1 * 1 := mul_le_mul' hc ((hle j k).trans (convex_measure_le_lem_3310 r η k₀ i j k))
      _ = 1 := one_mul 1
  · simp only [Pi.smul_apply, smul_eq_mul]
    have := le_antisymm ((hle j k).trans (convex_measure_eq_zero_lem_450 hN.prop_fld_2116 η k₀ i j hj k).le) (by positivity)
    rw [this, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul] at hjk
    have hP : P j k ≠ 0 := fun h0 => hjk (by rw [h0, mul_zero])
    refine convex_measure_le_lem_3618 (r := r) hN.val_fld_6058 hN.prop_fld_1722 i j k fun h0 => hP ?_
    exact le_antisymm ((hle j k).trans h0.le) (by positivity)

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs820
