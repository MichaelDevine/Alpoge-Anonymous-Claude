module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
public import Proofs.ArtinGalois.ArtinGaloisNs1954ConvexMeasureEq
public import Proofs.CoreArithmetic.ArtinGaloisNs1954LogLe1034
public import Proofs.ConvexMeasure.ConvexMeasureBasicNs2BasicConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs1670ArtinGaloisEq
public import Proofs.ArtinGalois.FieldConvexMeasureEq
public import Proofs.ArtinGalois.QuantitativeMatrixLinearEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureLePart2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ConvexMeasureIncNs
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs268

variable {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt}

theorem log_le_lem_656 (p : CoreArithmeticNs226 L) : 0 ≤ h.galoisLogCardDef p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem polynomial_rings_le_lem_10 (S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p) (s : Finset (CoreArithmeticNs226 L)) : 0 ≤ matrixLinearDef_20 S s :=
  Finset.sum_nonneg fun p _ => mul_nonneg (log_le_lem_656 p) (S p).artin_galois_le_lem_98

theorem artin_galois_le_lem_1632 {p : CoreArithmeticNs226 L} (T : ConvexMeasureIncNs h c p) (y z : h.W.M.F) : T.off y - T.off z ≤ dist y z * T.len := by
  rw [T.artin_galois_exists_lem_540 y, T.artin_galois_exists_lem_540 z]
  have e := T.abs_le_lem_1626 y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 (FilteredRingGrading.convex_measure_eq_zero_lem_532 (ConvexMeasureBasicNs2.convex_measure_eq_lem_1214 h.toExt) y)
    (FilteredRingGrading.convex_measure_eq_zero_lem_532 (ConvexMeasureBasicNs2.convex_measure_eq_lem_1214 h.toExt) z)
  have d := FilteredRingGrading.abs_le_lem_1176 (ConvexMeasureBasicNs2.convex_measure_eq_lem_1214 h.toExt) y z
  have := (abs_le.1 e).2
  nlinarith [T.artin_galois_le_lem_98]

theorem artin_galois_le_lem_2146 {p : CoreArithmeticNs226 L} (T : ConvexMeasureIncNs h c p) (y : h.W.M.F) : T.off y ≤ norm_integral_eq_of_measurable_lem y * T.len := by
  have := artin_galois_le_lem_1632 T y 0
  rw [T.mvpoly_poly_tot_deg_ne_zero_lem_6] at this
  simpa [norm_integral_eq_of_measurable_lem] using this

theorem sum_le_lem_1196 (S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p) (s : Finset (CoreArithmeticNs226 L)) (y : h.W.M.F) :
    ∑ p ∈ s, h.galoisLogCardDef p * (S p).off y ≤ norm_integral_eq_of_measurable_lem y * matrixLinearDef_20 S s := by
  rw [matrixLinearDef_20, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have := artin_galois_le_lem_2146 (S p) y
  nlinarith [log_le_lem_656 (h := h) p]

theorem artin_galois_le_lem_1550 (S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p) (s : Finset (CoreArithmeticNs226 L)) {y : h.W.M.F} (hy : h.ConvexMeasureReductionNs2 y) :
    -(norm_integral_eq_of_measurable_lem y * matrixLinearDef_20 S s) ≤ CoreArithmeticNs1650 S s y := by
  have h0 := ConvexMeasureBasicNs2.sum_le_lem_770 h.toExt hy
  have := sum_le_lem_1196 S s y
  rw [CoreArithmeticNs1650]; linarith

theorem artin_galois_le_lem_1432 (S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p) (s : Finset (CoreArithmeticNs226 L)) (y w : h.W.M.F) :
    CoreArithmeticNs1650 S s w - CoreArithmeticNs1650 S s y ≤ h.height_2 w - h.height_2 y + dist y w * matrixLinearDef_20 S s := by
  have : ∑ p ∈ s, h.galoisLogCardDef p * (S p).off y - ∑ p ∈ s, h.galoisLogCardDef p * (S p).off w ≤ dist y w * matrixLinearDef_20 S s := by
    rw [← Finset.sum_sub_distrib, matrixLinearDef_20, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have := artin_galois_le_lem_1632 (S p) y w
    nlinarith [log_le_lem_656 (h := h) p]
  rw [CoreArithmeticNs1650, CoreArithmeticNs1650]; linarith

theorem artin_galois_le_lem_914 (S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p) (s : Finset (CoreArithmeticNs226 L)) {y : h.W.M.F} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) :
    CoreArithmeticNs1650 S s y ≤ h.height_2 y + norm_integral_eq_of_measurable_lem (absDef_564 y) * matrixLinearDef_20 S s := by
  have : -(norm_integral_eq_of_measurable_lem (absDef_564 y) * matrixLinearDef_20 S s) ≤ ∑ p ∈ s, h.galoisLogCardDef p * (S p).off y := by
    rw [matrixLinearDef_20, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have := (S p).matrix_linear_prop_lem_2210 y hy
    nlinarith [log_le_lem_656 (h := h) p]
  rw [CoreArithmeticNs1650]; linarith

end ArtinGaloisNs268

namespace ArtinGaloisNs268

variable {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt}

theorem convex_measure_eq_zero_lem_52 (x : h.W.M.F) : 0 ≤ norm_integral_eq_of_measurable_lem x := dist_nonneg

theorem iterate {artinGaloisDef_1328 : ℝ} (hB : h.IsLogLePred24 artinGaloisDef_1328) (prop_fld_2202 : 0 ≤ artinGaloisDef_1328) (S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p) (s : Finset (CoreArithmeticNs226 L))
    {w : h.W.M.F} {I : Finset CombinatoricsGraphNs16} {δ r Λ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) (h_le_hyp_6862 : 0 ≤ Λ)
    (hw : h.ConvexMeasureReductionNs2 w) (hI : ConvexMeasureConeNs26 I w) (hM : ConvexMeasureNs1194 w δ r) (k : ℕ)
    (hk : ∀ j < k, Real.log (2 * (2 ^ j * r) / δ) ≤ Λ) :
    ∃ (m : h.W.M.F) (I' : Finset CombinatoricsGraphNs16), h.ConvexMeasureReductionNs2 m ∧ ConvexMeasureConeNs26 I' m ∧ ConvexMeasureNs1194 m δ (2 ^ k * r) ∧
      CoreArithmeticNs1650 S s m ≤ 2 ^ k * CoreArithmeticNs1650 S s w + k * 2 ^ k * (artinGaloisDef_1328 * r * Λ) ∧
      norm_integral_eq_of_measurable_lem (absDef_564 m) ≤ 2 ^ k * norm_integral_eq_of_measurable_lem (absDef_564 w) ∧ norm_integral_eq_of_measurable_lem m ^ 2 ≤ 2 ^ k * norm_integral_eq_of_measurable_lem w ^ 2 + 4 ^ k * norm_integral_eq_of_measurable_lem (absDef_564 w) ^ 2 := by
  induction k with
  | zero => exact ⟨w, I, hw, hI, by simpa using hM, by simp, by simp, by simp; positivity⟩
  | succ k ih =>
    obtain ⟨m, I', hm, hI', h_step_hyp_27176, hs, hp, hn⟩ := ih fun j hj => hk j (by omega)
    have hr : 0 < r := lt_of_lt_of_le hδ hδr
    have h_le_hyp_2840 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h_le_hyp_6670 : δ ≤ 2 ^ k * r := le_trans hδr (le_mul_of_one_le_left hr.le h_le_hyp_2840)
    obtain ⟨m', I'', hm', h_step_hyp_60338, h_card_le_hyp_54, hs', hp', hn'⟩ := ArtinGaloisNs1954.convex_measure_eventually_lem_2 hB S s hδ h_le_hyp_6670 hm hI' h_step_hyp_27176
    have e2 : (2 : ℝ) ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    have matrix_linear_eq_lem_662 : (4 : ℝ) ^ (k + 1) = 4 ^ k * 4 := pow_succ 4 k
    have h_le_hyp_7296 : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    refine ⟨m', I'', hm', h_step_hyp_60338, ?_, ?_, ?_, ?_⟩
    · rw [e2]; convert h_card_le_hyp_54 using 1; ring
    · have hl := hk k (lt_add_one k)
      have h0 : 0 ≤ artinGaloisDef_1328 * (2 ^ k * r) := by positivity
      have hX : artinGaloisDef_1328 * (2 ^ k * r) * Real.log (2 * (2 ^ k * r) / δ) ≤ 2 ^ k * (artinGaloisDef_1328 * r * Λ) := by
        have := mul_le_mul_of_nonneg_left hl h0
        linarith
      have h_step_hyp_61424 : 0 ≤ 2 ^ k * (artinGaloisDef_1328 * r * Λ) := by positivity
      rw [e2]; push_cast
      nlinarith
    · rw [e2]; nlinarith
    · have hq : norm_integral_eq_of_measurable_lem (absDef_564 m) ^ 2 ≤ 4 ^ k * norm_integral_eq_of_measurable_lem (absDef_564 w) ^ 2 := by
        have := pow_le_pow_left₀ (convex_measure_eq_zero_lem_52 (absDef_564 m)) hp 2
        rw [mul_pow, h_le_hyp_7296] at this
        exact this
      rw [e2, matrix_linear_eq_lem_662]; nlinarith

end ArtinGaloisNs268

theorem matrix_linear_mem_lem : ∃ C : ℝ, 0 < C ∧ ∀ (h : ConvexMeasureReductionNs L) (artinGaloisDef_1328 : ℝ) (m0 : ℕ), CoreArithmeticNs134 h artinGaloisDef_1328 m0 →
    ∀ (c : ArtinGaloisStruct10 h.toExt) (S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p) (s : Finset (CoreArithmeticNs226 L)) (y : h.W.M.F) (R B : ℝ),
      h.IsRat y R B → 1 ≤ R → norm_integral_eq_of_measurable_lem (absDef_564 y) * (1 + matrixLinearDef_20 S s) ≤ 1 →
        -(C * artinGaloisDef_1328 * R * Real.log (2 * R * (1 + matrixLinearDef_20 S s)) ^ 2) ≤ CoreArithmeticNs1650 S s y ∧ CoreArithmeticNs1650 S s y ≤ h.height_2 y + 1 := by
  obtain ⟨C, hC, hnum⟩ := ArtinGaloisNs1954.log_le_lem_1034
  refine ⟨C, hC, ?_⟩
  intro h artinGaloisDef_1328 m0 hL c S s y R B hy hR hpr
  have h_le_hyp_6660 : 0 ≤ matrixLinearDef_20 S s := ArtinGaloisNs268.polynomial_rings_le_lem_10 S s
  have h_eq_hyp_6456 := ArtinGaloisNs268.convex_measure_eq_zero_lem_52 (h := h) (absDef_564 y)
  have h_step_hyp_36806 : norm_integral_eq_of_measurable_lem (absDef_564 y) * matrixLinearDef_20 S s ≤ 1 := by nlinarith
  refine ⟨?_, by have := ArtinGaloisNs268.artin_galois_le_lem_914 S s hy.mean; linarith⟩
  set Θ := matrixLinearDef_20 S s with hΘ
  have prop_fld_2202 : 100 ≤ artinGaloisDef_1328 := hL.hundred
  obtain ⟨ν, hN, hbound⟩ := hnum R Θ artinGaloisDef_1328 hR h_le_hyp_6660 prop_fld_2202
  set δ : ℝ := 1 / (1 + Θ) with h_step_hyp_59250
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [h_step_hyp_59250, div_le_one (by linarith)]; linarith
  have h_le_hyp_11754 : δ * Θ ≤ 1 := by
    rw [h_step_hyp_59250, one_div, inv_mul_le_iff₀ (by linarith)]; linarith
  have hy' : h.IsRat y R (h.height_2 y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  obtain ⟨w, hw, h_mem_hyp_3364, h_step_hyp_18508, h_deriv_hyp_20, -⟩ := ConvexMeasureBasicNs2.convex_measure_prop_lem hy' hδ (show R + 2 * δ ≤ 3 * R by linarith)
  obtain ⟨I, hI⟩ := AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2038.convex_measure_exists_lem_76 h.toExt hw
  have h_step_hyp_46062 : ConvexMeasureNs1194 w δ (3 * R) := ArtinGaloisNs1670.artin_galois_eq_lem_8306 h h_mem_hyp_3364 le_rfl
  set Λ := Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) with h_step_hyp_40176
  have h_le_hyp_6862 : 0 ≤ Λ := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ 2 ^ (ν + 1) := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this (by linarith))
      (by linarith)
  have h_log_lt_hyp_64 : ∀ j < ν, Real.log (2 * (2 ^ j * (3 * R)) / δ) ≤ Λ := by
    intro j hj
    apply Real.log_le_log (by positivity)
    have e : 2 * (2 ^ j * (3 * R)) / δ = 2 ^ (j + 1) * (3 * R) * (1 + Θ) := by
      rw [h_step_hyp_59250]; field_simp; ring
    rw [e]
    have : (2 : ℝ) ^ (j + 1) ≤ 2 ^ (ν + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : 0 ≤ 3 * R * (1 + Θ) := by positivity
    nlinarith
  obtain ⟨m, -, hm, -, -, hs, -, hn⟩ :=
    ArtinGaloisNs268.iterate hL.box (by linarith) S s hδ (by linarith) h_le_hyp_6862 hw hI h_step_hyp_46062 ν h_log_lt_hyp_64
  have h_sum_hyp_258 := ConvexMeasureBasicNs2.convex_measure_eq_lem_1214 h.toExt
  have h_step_hyp_41738 : norm_integral_eq_of_measurable_lem w ≤ 3 * R := MatrixLinearNs370.ConvexMeasureNs2096.convex_measure_le_lem_708 h_sum_hyp_258 (by linarith) h_mem_hyp_3364.2
  have h_ne_zero_hyp_188 := ArtinGaloisNs268.convex_measure_eq_zero_lem_52 (h := h) w
  have h_eq_hyp_6708 : norm_integral_eq_of_measurable_lem (absDef_564 w) ≤ norm_integral_eq_of_measurable_lem (absDef_564 y) + 2 * δ := by
    have := AnalyticZeroFree.Field.ArtinGaloisNs526.galois_exists_lem_4 h.toExt w y
    linarith
  have h_step_hyp_11948 := ArtinGaloisNs268.convex_measure_eq_zero_lem_52 (h := h) (absDef_564 w)
  have h_step_hyp_15976 : norm_integral_eq_of_measurable_lem (absDef_564 w) * Θ ≤ 3 := by nlinarith
  set N : ℝ := 2 ^ ν with h_step_hyp_57466
  have val_fld_4070 : 0 < N := by positivity
  have matrix_linear_eq_lem_662 : (4 : ℝ) ^ ν = N ^ 2 := by rw [h_step_hyp_57466, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [matrix_linear_eq_lem_662] at hn
  set convexMeasureDef_132 := Real.sqrt N with h_step_hyp_6350
  have hsN : convexMeasureDef_132 ^ 2 = N := Real.sq_sqrt val_fld_4070.le
  have h_le_hyp_12578 : 0 ≤ convexMeasureDef_132 := Real.sqrt_nonneg N
  have hY : 3 * R * (1 + Θ) ≤ convexMeasureDef_132 := by
    have := Real.abs_le_sqrt hN
    rwa [abs_of_nonneg (by positivity)] at this
  have hnm : norm_integral_eq_of_measurable_lem m ≤ convexMeasureDef_132 * (3 * R) + N * norm_integral_eq_of_measurable_lem (absDef_564 w) := by
    have hm0 := ArtinGaloisNs268.convex_measure_eq_zero_lem_52 (h := h) m
    have hsq : norm_integral_eq_of_measurable_lem m ^ 2 ≤ (convexMeasureDef_132 * (3 * R) + N * norm_integral_eq_of_measurable_lem (absDef_564 w)) ^ 2 := by
      have : N * norm_integral_eq_of_measurable_lem w ^ 2 ≤ N * (3 * R) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ val_fld_4070.le
        exact pow_le_pow_left₀ h_ne_zero_hyp_188 h_step_hyp_41738 2
      nlinarith [mul_nonneg (mul_nonneg h_le_hyp_12578 (by linarith : (0 : ℝ) ≤ 3 * R)) (mul_nonneg val_fld_4070.le h_step_hyp_11948)]
    exact (pow_le_pow_iff_left₀ hm0 (by positivity) two_ne_zero).1 hsq
  have h_le_hyp_6188 : norm_integral_eq_of_measurable_lem m * Θ ≤ 4 * N := by
    have h1 : convexMeasureDef_132 * (3 * R) * Θ ≤ N := by
      have : 3 * R * Θ ≤ convexMeasureDef_132 := by nlinarith
      calc convexMeasureDef_132 * (3 * R) * Θ = convexMeasureDef_132 * (3 * R * Θ) := by ring
        _ ≤ convexMeasureDef_132 * convexMeasureDef_132 := mul_le_mul_of_nonneg_left this h_le_hyp_12578
        _ = N := by rw [← hsN]; ring
    have h2 : N * norm_integral_eq_of_measurable_lem (absDef_564 w) * Θ ≤ 3 * N := by
      have := mul_le_mul_of_nonneg_left h_step_hyp_15976 val_fld_4070.le
      linarith
    have := mul_le_mul_of_nonneg_right hnm h_le_hyp_6660
    linarith
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := ArtinGaloisNs268.artin_galois_le_lem_1550 S s hm
  have h_step_hyp_21354 : 0 ≤ N * (CoreArithmeticNs1650 S s w + 4 + ν * (artinGaloisDef_1328 * (3 * R) * Λ)) := by linarith
  have h_step_hyp_2046 : -(4 + ν * (artinGaloisDef_1328 * (3 * R) * Λ)) ≤ CoreArithmeticNs1650 S s w := by
    have := (mul_nonneg_iff_of_pos_left val_fld_4070).1 h_step_hyp_21354
    linarith
  have hyw : CoreArithmeticNs1650 S s w - CoreArithmeticNs1650 S s y ≤ 2 := by
    have := ArtinGaloisNs268.artin_galois_le_lem_1432 S s y w
    have hd : dist y w * Θ ≤ 2 * δ * Θ := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_right h_deriv_hyp_20 h_le_hyp_6660
    linarith
  linarith

end ArtinDedekindLSeries.ConvexMeasureIncNs
