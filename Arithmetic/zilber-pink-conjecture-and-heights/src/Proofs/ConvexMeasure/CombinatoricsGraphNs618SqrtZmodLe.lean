module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeSumExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart26
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableEq68
public import Proofs.ConvexMeasure.ConvexMeasureNs2046ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ConvexMeasureNs878PrimeZmodLePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1850
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone AnalyticZeroFree.ConvexMeasureNs2138 AnalyticZeroFree.ConvexMeasureNs444

variable {p : ℕ} [Fact p.Prime]

theorem sqrt_zmod_le_lem {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (c : ℝ≥0) : ConvexMeasureNs1910 n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · simp [hz m hm']

theorem mono_card_abs_le_lem {i n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 i a) (h : i ≤ n) : ConvexMeasureNs1910 n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (h.trans hm)⟩

theorem log_eq_lem_228 : (zmodDef_38 p).real Set.univ = Real.log p := by
  have h2 : (Measure.map Real.log (zmodDef_38 p)) Set.univ = (zmodDef_38 p) Set.univ := by
    rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
  rw [ConvexMeasureNs2046.measurable_log_eq_lem, Measure.restrict_apply_univ, Real.volume_Ico, zero_add, sub_zero] at h2
  rw [measureReal_def, ← h2,
    ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))]

theorem log_le_lem_314 {f g : ℝ → ℝ≥0} {F G : ℝ} (hf : ∀ μ, (f μ : ℝ) ≤ F) (hg : ∀ μ, (g μ : ℝ) ≤ G)
    (hF : 0 ≤ F) : primeIntegralPrimeDef p f g ≤ F * G * Real.log p := by
  have := ArtinGaloisNs1612.measurable_integral_le_lem (p := p)
  have h := norm_integral_le_of_norm_le_const (μ := zmodDef_38 p) (f := fun μ => (f μ : ℝ) * g μ) (C := F * G)
    (Filter.Eventually.of_forall fun μ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (hf μ) (hg μ) (by positivity) hF)
  rw [log_eq_lem_228, Real.norm_eq_abs] at h
  unfold primeIntegralPrimeDef
  exact (le_abs_self _).trans h

theorem log_sum_le_lem_132 {n : ℕ} {f g : ℕ → ℝ → ℝ≥0} {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, (f m μ : ℝ) ≤ F) (hg : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, (g m μ : ℝ) ≤ G) :
    ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (g m)) ≤ n * (F * G * Real.log p) := by
  have hc : ∀ (u : ℕ → ℝ → ℝ≥0) (U : ℝ), 0 ≤ U → (∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, (u m μ : ℝ) ≤ U) →
      ∀ m μ, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (u m) μ : ℝ) ≤ U := by
    intro u U hU hu m μ
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]; exact hu m μ hμ
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, NNReal.coe_zero]; exact hU
  calc _ ≤ ∑ m ∈ Finset.range n, F * G * Real.log p :=
        Finset.sum_le_sum fun m _ => log_le_lem_314 (hc f F hF hf m) (hc g G hG hg m) hF
    _ = n * (F * G * Real.log p) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem convex_measure_eq_lem_6090 (c : ℝ≥0) (f g : ℝ → ℝ≥0) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c • f)) g = c * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) g := by
  unfold primeIntegralPrimeDef
  rw [← integral_const_mul]
  congr 1; funext μ
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p <;> simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ, mul_assoc]

theorem convex_measure_eq_lem_6114 (n : ℕ) (c : ℝ≥0) (a b C : ℕ → ℝ → ℝ≥0) :
    matrixMatrixDef_4 p n (c • a + c • b) C = c * matrixMatrixDef_4 p n (fun i μ => a i μ + b i μ) C := by
  unfold matrixMatrixDef_4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (c • a + c • b) i = c • fun μ => a i μ + b i μ := by funext μ; simp [mul_add]
  rw [this, convex_measure_eq_lem_6090]

theorem convex_measure_eq_of_measurable_lem_102 {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (h_step_hyp_32836 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f + g)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p h) =
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p h) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p h) := by
  have := ArtinGaloisNs1612.measurable_integral_le_lem (p := p)
  obtain ⟨h_poly_hyp_20, h_mvpoly_poly_ne_zero_hyp⟩ := h_step_hyp_32836
  have hI : ∀ u : ℝ → ℝ≥0, Measurable u → (∃ B : ℝ≥0, ∀ μ, u μ ≤ B) →
      Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p u μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p h μ) (zmodDef_38 p) := by
    rintro u hu ⟨B, hB⟩
    refine Integrable.of_bound (((hu.indicator measurable_eq_lem_68).coe_nnreal_real).mul
      ((hh.indicator measurable_eq_lem_68).coe_nnreal_real)).aestronglyMeasurable ((B : ℝ) * h_poly_hyp_20)
      (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul (NNReal.coe_le_coe.2 ((Set.indicator_le_self _ _ μ).trans (hB μ)))
      (NNReal.coe_le_coe.2 ((Set.indicator_le_self _ _ μ).trans (h_mvpoly_poly_ne_zero_hyp μ))) (by positivity) (by positivity)
  unfold primeIntegralPrimeDef
  rw [← integral_add (hI f hf hfb) (hI g hg hgb)]
  congr 1; funext μ
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p <;> simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ, add_mul]

theorem convex_measure_eq_lem_3534 {f f' g : ℝ → ℝ≥0} (h : ∀ μ ∈ matrix_linear_eq_lem_80 p, f μ * g μ = f' μ * g μ) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) = primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f') (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) := by
  unfold primeIntegralPrimeDef; congr 1; funext μ
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]; exact_mod_cast h μ hμ
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]

theorem integral_eq_lem_298 (hw : IsConvexMeasureIffPred8) {f g : ℝ → ℝ≥0} (hfg : ∀ μ ∈ matrix_linear_eq_lem_80 p, g μ ≤ f μ) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ => f μ - g μ)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p convexMeasureDef_60) = ∫ μ in matrix_linear_eq_lem_80 p, ((f μ : ℝ) - g μ) * μ ∂zmodDef_38 p := by
  unfold primeIntegralPrimeDef
  rw [← integral_indicator measurable_eq_lem_68]
  congr 1; funext μ
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · have h1 := (convex_measure_le_lem_700 hw hμ).1
    simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, convexMeasureDef_60, NNReal.coe_sub (hfg μ hμ),
      Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ μ)]
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]

theorem convex_measure_prop_of_zmod_lem_156 {n : ℕ} {E₁ E₂ L L' : towerBound → ZMod (p ^ n)} {v : OnePoint (ZMod p)}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (hF : ConvexMeasureNs2250 E₁ E₂ v L L') : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact ConvexMeasureNs878.sum_zmod_eq_lem_24 hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

theorem zmod_eq_lem_80 {n : ℕ} {L L' : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) : MatrixLinearNs1134 L := h.computable_eq_lem_10

theorem zmod_mem_lem_36 {n : ℕ} {L L' : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) : MatrixLinearNs1134 L' := h.snd

theorem witt_subspace_eq_of_supp_lem_14 {W : primeZmodDef_40 p} {N : Finset (OnePoint (ZMod p))} {z z' : OnePoint (AlgClosureLoc6 p) → W.M.F} {ξ : CurveReduction p W.M}
    (h : ∀ v ∈ N, z (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) = z' (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v)) :
    ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) z ξ = ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) z' ξ := by
  unfold ConvexMeasureNs1422.PolynomialRingsLemmasNs
  rw [Finset.sum_map, Finset.sum_map, Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by rw [h v core_arithmetic_eq_lem_15176]]

end AnalyticZeroFree.ConvexMeasureNs1850
