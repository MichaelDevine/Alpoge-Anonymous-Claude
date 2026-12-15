module

public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186
public import Proofs.ArtinGalois.QuantitativeConvexMeasureLePart4
public import Proofs.ArtinGalois.FieldCardLt
public import Proofs.CoreArithmetic.ArtinGaloisNs38IdealExists
public import Proofs.CoreArithmetic.AnalyticZeroFreePrimeSumLe
public import Proofs.ConvexMeasure.FieldIntegrableLe2
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart13
public import Proofs.ArtinGalois.QuantitativeLogExists12
public import Proofs.ArtinGalois.QuantitativeLogExists22
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_4100 {w : CombinatoricsGraphNs232 L} (g : convexMeasureDef_312) (y : w.W.M.F) : norm_integral_eq_of_measurable_lem (g • y) = norm_integral_eq_of_measurable_lem y := by
  have h := convex_measure_eq_lem_3466 g y y
  rw [convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_266] at h
  exact (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 h

theorem artin_galois_le_lem_302 {c MatrixLinearNs1324 S X M : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ S) (h_le_hyp_4022 : 0 ≤ MatrixLinearNs1324) (hL : MatrixLinearNs1324 ≤ 2 * S)
    (hX : X + 1 ≤ M) (hM : 0 ≤ M) : 10 * c * (X + 1) * MatrixLinearNs1324 ≤ 20 * S ^ 2 * M := by
  have h0 : 0 ≤ c * MatrixLinearNs1324 := mul_nonneg hc0 h_le_hyp_4022
  have h1 : c * MatrixLinearNs1324 ≤ S * (2 * S) := mul_le_mul hc hL h_le_hyp_4022 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hX h0, mul_le_mul_of_nonneg_right h1 hM]

theorem log_le_lem_1202 {S : ℝ} (hS1 : 1 ≤ S) :
    0 ≤ 20 * S * (1 + Real.log (S / S⁻¹ ^ 14)) ∧ 20 * S * (1 + Real.log (S / S⁻¹ ^ 14)) ≤ 320 * S ^ 2 := by
  have hS0 : 0 < S := by linarith
  have val_fld_6544 : S / S⁻¹ ^ 14 = S ^ 15 := by
    rw [inv_pow, div_inv_eq_mul]; ring
  rw [val_fld_6544, Real.log_pow]
  have h0 := Real.log_nonneg hS1
  have h1 := Real.log_le_sub_one_of_pos hS0
  push_cast
  constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left h1 hS0.le]

set_option maxHeartbeats 800000 in
theorem artin_galois_eq_of_prime_lem_36 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {y : w.W.M.F}
    {R B : ℝ} (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) (hB : B ≤ G) {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : CoreArithmeticNs3040 w ω y x e δ) (MatrixLinearNs2220 : WittSubspaceNs122) (h_sum_hyp_130 : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top w.W) ^ 2 ≤ S ^ 2) {ϱ : ℝ≥0}
    (h_lt_hyp_82 : (ϱ : ℝ) ≤ S) :
    ∃ y' : w.W.M.F, w.IsRat y' (R + S ^ 4) (B + S ^ 30) ∧
      CoreArithmeticNs3040 w ω y' (fun P => ArtinDedekindLSeries.ArtinGaloisNs38.ideal_exists_lem (w.A.res P) MatrixLinearNs2220 ϱ (x P)) e (δ + S⁻¹ ^ 12) := by
  obtain ⟨⟨hS, h_step_hyp_57512, h_log_le_hyp_990, hΛ⟩, hω, prop_fld_2202⟩ := hreg
  have h_le_hyp_13652 : (100 : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.hundred
  have h_le_hyp_9446 : w.artinGaloisDef_1328 ≤ S := (le_self_pow₀ (by linarith) (by norm_num)).trans prop_fld_2202
  have h_le_hyp_14232 : (10 : ℝ) ^ 20 ≤ S := by
    have h1 : (100 : ℝ) ^ 10 ≤ w.artinGaloisDef_1328 ^ 10 := pow_le_pow_left₀ (by norm_num) h_le_hyp_13652 10
    have h2 : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_step_hyp_40126 : 0 ≤ w.artinGaloisDef_1328 := by linarith
  have h_lt_hyp_1714 : (0 : ℝ) ≤ ϱ := ϱ.2
  have val_fld_2938 : 1 ≤ G := (one_le_pow₀ hS1).trans h_step_hyp_57512
  have val_fld_3972 : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_le_hyp_884 : 1 ≤ S ^ 7 := one_le_pow₀ hS1
  have h_le_hyp_4820 : 20000 * S ^ 9 ≤ G := by
    have h1 : S ^ 50 = S ^ 9 * S ^ 41 := by ring
    have h2 : 20000 ≤ S ^ 41 := (by linarith : (20000 : ℝ) ≤ S).trans (le_self_pow₀ hS1 (by norm_num))
    have h3 : 0 ≤ S ^ 9 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    linarith
  have h_lt_hyp_38 : S ^ 7 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_le_hyp_11680 : S ^ 3 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_log_hyp_84 : Real.log (2 * G) ≤ 2 * S := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have h_log_le_hyp_994 : 0 ≤ Real.log (2 * G) := Real.log_nonneg (by linarith)
  have htop : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top w.W) ≤ S := (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) hS0.le two_ne_zero).1 h_sum_hyp_130
  have h_step_hyp_45158 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W (IsPrimeLePred116 MatrixLinearNs2220.I)) ≤ S := by
    rw [WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem (W := w.W) MatrixLinearNs2220, artin_galois_eq_lem_4100] at htop
    exact htop
  have h_eq_hyp_7668 : norm_integral_eq_of_measurable_lem (convexMeasureDef_424 w.W MatrixLinearNs2220.I) ≤ S := by
    rw [(convex_measure_eq_lem_916 (disjoint_eq_lem_36 (W := w.W) MatrixLinearNs2220.I)).1]
    exact h_step_hyp_45158
  have hu : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 ≤ S⁻¹ := by positivity
  have hu1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
  have h_lt_hyp_562 : S⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  have h_lt_hyp_1236 : 0 < S⁻¹ ^ 14 := by positivity
  have h_le_hyp_12530 : S⁻¹ ^ 14 ≤ 1 := pow_le_one₀ hu0 hu1
  have h_step_hyp_11582 : S * S⁻¹ ^ 14 = S⁻¹ ^ 13 := by
    calc S * S⁻¹ ^ 14 = S⁻¹ ^ 13 * (S * S⁻¹) := by ring
      _ = S⁻¹ ^ 13 := by rw [hu, mul_one]
  have h_le_hyp_8954 : S⁻¹ ^ 13 ≤ 1 := pow_le_one₀ hu0 hu1
  have h_le_hyp_5372 : 1 / (2 * G) ≤ S⁻¹ ^ 13 := by
    rw [inv_pow, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : S ^ 13 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have h_step_hyp_22974 : 4 * S⁻¹ ^ 13 ≤ S⁻¹ ^ 12 := by
    have : S⁻¹ ^ 13 = S⁻¹ ^ 12 * S⁻¹ := pow_succ _ _
    rw [this]
    have := mul_le_mul_of_nonneg_left h_lt_hyp_562 (pow_nonneg hu0 12)
    linarith
  obtain ⟨h_le_hyp_11154, h_step_hyp_29856⟩ := log_le_lem_1202 hS1
  have h_log_le_hyp_18 : (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) ≤ 320 * S ^ 3 := by
    have := mul_le_mul h_lt_hyp_82 h_step_hyp_29856 h_le_hyp_11154 hS0.le
    have e : S * (320 * S ^ 2) = 320 * S ^ 3 := by ring
    linarith
  have h_le_hyp_7626 : 0 ≤ (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) := mul_nonneg h_lt_hyp_1714 h_le_hyp_11154
  have h_eq_hyp_7758 : w.artinGaloisDef_1328 * (S + 1) ≤ 2 * S ^ 2 := by
    have := mul_le_mul h_le_hyp_9446 (by linarith : S + 1 ≤ 2 * S) (by linarith) hS0.le
    have e : S * (2 * S) = 2 * S ^ 2 := by ring
    linarith
  have h_le_hyp_7264 : (ϱ : ℝ) * (w.artinGaloisDef_1328 * (S + 1)) ≤ 2 * S ^ 3 := by
    have := mul_le_mul h_lt_hyp_82 h_eq_hyp_7758 (by positivity) hS0.le
    have e : S * (2 * S ^ 2) = 2 * S ^ 3 := by ring
    linarith
  have h_le_hyp_4756 : S ≤ G := (le_self_pow₀ hS1 (by norm_num)).trans h_step_hyp_57512
  have h_le_hyp_4866 : 1 ≤ S ^ 3 := one_le_pow₀ hS1
  have val_fld_1558 : 1000 * S ^ 3 ≤ S ^ 4 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (1000 : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 3)
    have e : S * S ^ 3 = S ^ 4 := by ring
    linarith
  obtain ⟨t0, h_step_hyp_44786, -, h_step_hyp_24574⟩ := AnalyticZeroFree.Field.Quantitative.prime_le_of_log_lem_2 w (convex_measure_eq_lem_3392 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 MatrixLinearNs2220.I)) hS1 h_lt_hyp_1236 h_le_hyp_12530 h_step_hyp_45158
  obtain ⟨n0, h_step_hyp_33838, -, h_step_hyp_25932⟩ := AnalyticZeroFree.Field.Quantitative.prime_le_of_log_lem_6 w MatrixLinearNs2220.I hS1 h_lt_hyp_1236 h_le_hyp_12530 h_eq_hyp_7668
  have ht := (CombinatoricsGraphNs232.IsRat.g w h_step_hyp_44786 MatrixLinearNs2220.g).smul ϱ
  have hn := (CombinatoricsGraphNs232.IsRat.g w h_step_hyp_33838 MatrixLinearNs2220.g).smul ϱ
  have h_le_hyp_14572 : w.artinGaloisDef_1328 ≤ 2 * G := by linarith
  have h_step_hyp_6306 : (2 * G) ^ 10 ≤ ω.Λ := by
    have h1 : 2 * G ≤ G ^ 2 := by
      have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by linarith : (0 : ℝ) ≤ G)
      rw [pow_two]; exact this
    have h2 : (2 * G) ^ 10 ≤ (G ^ 2) ^ 10 := pow_le_pow_left₀ (by positivity) h1 10
    have h3 : (G ^ 2) ^ 10 ≤ G ^ 1000 := by rw [← pow_mul]; exact pow_le_pow_right₀ val_fld_2938 (by norm_num)
    linarith
  have h_le_hyp_11280 : (100 : ℝ) ≤ 2 * G := by linarith
  obtain ⟨v1, h_le_hyp_9520, -, h_step_hyp_10066⟩ := AnalyticZeroFree.Field.Quantitative.log_exists_lem_22 w ω hω (S := 2 * G) (δ := S⁻¹ ^ 13) h_le_hyp_11280 h_le_hyp_14572 h_le_hyp_5372 h_le_hyp_8954
    (by linarith) (by linarith) (by linarith) (by linarith) h_step_hyp_6306 hy ht
  have hX1 : R + (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) + 1 ≤ 322 * S ^ 7 := by linarith
  have h_le_hyp_1782 := artin_galois_le_lem_302 h_step_hyp_40126 h_le_hyp_9446 h_log_le_hyp_994 h_log_hyp_84 hX1 (by positivity)
  have e1 : 20 * S ^ 2 * (322 * S ^ 7) = 6440 * S ^ 9 := by ring
  obtain ⟨v2, h_step_hyp_3048, -, h_step_hyp_20194⟩ := AnalyticZeroFree.Field.Quantitative.log_exists_lem_22 w ω hω (S := 2 * G) (δ := S⁻¹ ^ 13) h_le_hyp_11280 h_le_hyp_14572 h_le_hyp_5372 h_le_hyp_8954
    (by linarith) (by linarith) (by linarith) (by linarith) h_step_hyp_6306 h_le_hyp_9520 hn
  have hX2 : R + (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) + S⁻¹ ^ 13 +
      (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) + 1 ≤ 643 * S ^ 7 := by linarith
  have h_step_hyp_49376 := artin_galois_le_lem_302 h_step_hyp_40126 h_le_hyp_9446 h_log_le_hyp_994 h_log_hyp_84 hX2 (by positivity)
  have e2 : 20 * S ^ 2 * (643 * S ^ 7) = 12860 * S ^ 9 := by ring
  refine ⟨v2, h_step_hyp_3048.mono ?_ ?_, ?_⟩
  · linarith
  · have h_le_hyp_10858 : S ^ 30 = S ^ 9 * S ^ 21 := by ring
    have h21 : 20000 ≤ S ^ 21 := (by linarith     : (20000 : ℝ) ≤ S).trans (le_self_pow₀ hS1 (by norm_num))
    have := mul_le_mul_of_nonneg_left h21 (by     positivity : (0 : ℝ) ≤ S ^ 9)
    linarith
  · obtain ⟨g, hg0, IsSumExistsPred28, hm⟩ := h
    refine ⟨g, hg0, IsSumExistsPred28, ?_⟩
    have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω hm (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω h_step_hyp_10066 h_step_hyp_20194)
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω core_arithmetic_eq_lem_7230 (by have := pow_nonneg hu0 13; linarith) fun P hP hQ => ?_
    obtain ⟨h_ne_zero_hyp_604, ⟨h_step_hyp_9322, -⟩, ⟨h_le_hyp_5894, -⟩⟩ := hQ
    have hPs : P ∈ w.IsMultiplicativeSpectrumPoint := hω (Finset.mem_coe.2 hP)
    have log_height_finrank_eq_zero_of_mvpoly_poly_lem : w.zmodZmodDef P (ϱ • (MatrixLinearNs2220.g • t0)) = ϱ • (MatrixLinearNs2220.g • w.zmodZmodDef P t0) := by
      rw [w.matrix_linear_eq_lem_886 P ϱ, w.artin_galois_eq_lem_4642 hPs MatrixLinearNs2220.g t0]
    have hrn : w.zmodZmodDef P (ϱ • (MatrixLinearNs2220.g • n0)) = ϱ • (MatrixLinearNs2220.g • w.zmodZmodDef P n0) := by
      rw [w.matrix_linear_eq_lem_886 P ϱ, w.artin_galois_eq_lem_4642 hPs MatrixLinearNs2220.g n0]
    have dt : dist (w.zmodZmodDef P (ϱ • (MatrixLinearNs2220.g • t0))) (ϱ • MatrixLinearNs2220.top (w.A.res P)) ≤ S⁻¹ ^ 13 := by
      rw [log_height_finrank_eq_zero_of_mvpoly_poly_lem, WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem (W := w.A.res P) MatrixLinearNs2220, CoreArithmeticNs3666.convex_measure_eq_zero_lem, _root_.dist_smul]
      have := mul_le_mul h_lt_hyp_82 (show dist (w.zmodZmodDef P t0) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) (IsPrimeLePred116 MatrixLinearNs2220.I)) ≤ S⁻¹ ^ 14 from h_step_hyp_24574 P hPs)
        dist_nonneg hS0.le
      linarith
    have deriv_norm_integral_le_lem_2 : dist (w.zmodZmodDef P (ϱ • (MatrixLinearNs2220.g • n0))) (ϱ • MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) ≤ S⁻¹ ^ 13 := by
      rw [hrn, WittSubspaceNs122.mvpoly_poly_eq_lem_14, CoreArithmeticNs3666.convex_measure_eq_zero_lem, _root_.dist_smul]
      have := mul_le_mul h_lt_hyp_82 (h_step_hyp_25932 P hPs) dist_nonneg hS0.le
      linarith
    show dist (w.zmodZmodDef P v2) ((x P ⊞₂ ϱ • MatrixLinearNs2220.top (w.A.res P)) ⊞₂ ϱ • MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) ≤ g P + (δ + S⁻¹ ^ 12)
    have e1 := dist_triangle (w.zmodZmodDef P v2) (w.zmodZmodDef P v1 ⊞₂ w.zmodZmodDef P (ϱ • (MatrixLinearNs2220.g • n0)))
      ((x P ⊞₂ ϱ • MatrixLinearNs2220.top (w.A.res P)) ⊞₂ ϱ • MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P))
    have e2 := convex_measure_eq_lem_7224 (w.zmodZmodDef P v1) (w.zmodZmodDef P (ϱ • (MatrixLinearNs2220.g • n0))) (x P ⊞₂ ϱ • MatrixLinearNs2220.top (w.A.res P))
      (ϱ • MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P))
    have matrix_linear_eq_lem_9940 := dist_triangle (w.zmodZmodDef P v1) (w.zmodZmodDef P y ⊞₂ w.zmodZmodDef P (ϱ • (MatrixLinearNs2220.g • t0))) (x P ⊞₂ ϱ • MatrixLinearNs2220.top (w.A.res P))
    have matrix_linear_eq_lem_662 := convex_measure_eq_lem_7224 (w.zmodZmodDef P y) (w.zmodZmodDef P (ϱ • (MatrixLinearNs2220.g • t0))) (x P) (ϱ • MatrixLinearNs2220.top (w.A.res P))
    linarith

end ArtinDedekindLSeries.ArtinGaloisNs38
