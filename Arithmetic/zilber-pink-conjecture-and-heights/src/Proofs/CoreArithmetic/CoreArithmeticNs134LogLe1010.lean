module

public import Proofs.WittSubspace.PlacedTensorLiouvillePadicLogSumPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleLogAbsLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs134LogLe852

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

theorem log_le_lem_1010 (n : ℕ) : 0 ≤ Real.log (2 * (n : ℝ)) := by
  have h : (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem log_height_le_lem_88 (p : ℤ × ℤ) : 0 ≤ ht p := Real.log_natCast_nonneg _

theorem log_le_lem_332 {H m : ℝ} (hH : 1 ≤ H) (hm : 1 ≤ m) :
    Real.log (2 * H * (2 * m)) ≤ 2 * Real.log (2 * H * m) := by
  have h2 : 2 ≤ 2 * H * m := by nlinarith
  rw [← Real.log_rpow (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  nlinarith

theorem log_prime_le_lem {H m : ℝ} (hH : 1 ≤ H) (hm : 1 ≤ m) : Real.log (2 * m) ≤ Real.log (2 * H * m) := by
  apply Real.log_le_log (by positivity)
  nlinarith

theorem log_sum_le_lem_52 {k : ℕ} (E : WittSubspaceNs624 A k) (ν : ConvexMeasureNs A) :
    ∑ v, -d.logSumDef_14 ν (E.z v) - 360 * E.PolynomialRingsNs1248 ^ 2 * (2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) ≤
      d.logSumDef_18 ν (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) := by
  have h := CoreArithmeticFieldNs48.log_sum_le_lem_156 E d ν (le_refl (2 * E.PolynomialRingsNs1248))
  rcases Nat.eq_zero_or_pos E.PolynomialRingsNs1248 with h0 | hR
  · simp only [h0, Nat.cast_zero, mul_zero] at h ⊢
    simpa using h
  · have hR1 : (1 : ℝ) ≤ E.PolynomialRingsNs1248 := by exact_mod_cast hR
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast CoreArithmeticFieldNs48.convex_measure_eq_zero_lem_708 E hR
    have hl := log_le_lem_332 hH hR1
    push_cast at h
    nlinarith

theorem convex_measure_eq_lem_152 {C : ℝ} (hC : 920 ≤ C) : d.IsLogCoprimeSumLePred C := by
  intro k E p hc hp
  have hpe := (log_le_lem_1248 d (le_refl 200) E p (ConvexMeasureNs.triv A) (fun _ => ∅) hc hp
    (fun _ _ _ => Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)).1
  simp only [padicValLogSumDef_2, Finset.sum_empty, mul_zero, Finset.sum_const_zero, add_zero, zero_sub,
    d.convex_measure_eq_lem_5944, d.convex_measure_eq_zero_lem_158] at hpe
  have hg := log_sum_le_lem_52 d E (ConvexMeasureNs.triv A)
  simp only [d.convex_measure_eq_lem_5944, d.convex_measure_eq_zero_lem_158, Finset.sum_neg_distrib] at hg
  have h_eq_hyp_7622 := log_height_le_lem_88 p
  have hn : 0 ≤ ht p * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)) ^ 2 := mul_nonneg h_eq_hyp_7622 (sq_nonneg _)
  rcases Nat.eq_zero_or_pos E.PolynomialRingsNs1248 with h0 | hR
  · simp only [h0, Nat.cast_zero] at hpe hg ⊢
    nlinarith
  · have hR1 : (1 : ℝ) ≤ E.PolynomialRingsNs1248 := by exact_mod_cast hR
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast CoreArithmeticFieldNs48.convex_measure_eq_zero_lem_708 E hR
    have hl := log_prime_le_lem hH hR1
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (2 * E.H  * E.PolynomialRingsNs1248) := Real.log_nonneg (by nlinarith)
    have hsq : (1 : ℝ) ≤ (E.PolynomialRingsNs1248 : ℝ) ^ 2 := by nlinarith
    have h1 : 200 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.PolynomialRingsNs1248) ≤ 200 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) := by
      have := mul_le_mul_of_nonneg_left   hl (by positivity : (0 : ℝ) ≤ 200 * E.PolynomialRingsNs1248 ^ 2)
      linarith
    have h2 : 920 * ((E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) ≤ C * ((E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) :=
      mul_le_mul_of_nonneg_right hC (by   positivity)
    nlinarith

end AnalyticZeroFree.CoreArithmeticNs134
