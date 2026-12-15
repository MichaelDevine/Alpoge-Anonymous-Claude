import Proofs.SchemesCurves.SchemesCurvesNs392NcardEq

noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct

namespace SchemesCurvesNs392
variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

def mvpolyPolyIdealDef (σ : E →+* ℂ) (t w a : K) (R : ℝ) (T : ℂ) : ℝ≥0∞ :=
  ∑' χ : {χ : AbelianHeightsNs2 K σ // χ.1 t = T}, ‖χ.1.1 w‖ₑ ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator 1 (χ.1.1 a)

lemma measurable_integral_lt_lem_2 (matrix_linear_eq_lem_7804 : SchemesCurvesStruct166) (hK : IsFunctionField E K) (σ : E →+* ℂ) (d : Derivation E K K) (t : K)
    (ht : Transcendental E t) (hD : ∀ u, D E K u = d u • D E K t) (a : K) (R : ℝ) :
    Measurable (mvpolyPolyIdealDef σ t (d a) a R) ∧ ∫⁻ T, mvpolyPolyIdealDef σ t (d a) a R T < ⊤ := by
  by_cases hda : d a = 0
  · have h0 : mvpolyPolyIdealDef σ t (d a) a R = 0 := by
      funext T; simp [mvpolyPolyIdealDef, hda]
    rw [h0]; exact ⟨measurable_zero, by simp⟩
  · obtain ⟨hmeas, hle⟩ := matrix_linear_eq_lem_7804.val_fld_570 E K hK σ t a (d a) ((Metric.closedBall (0 : ℂ) R).indicator 1)
      (mvpolyPolyIdealDef σ t (d a) a R) ht hda (hD a) (measurable_one.indicator measurableSet_closedBall) (fun T => rfl)
    refine ⟨hmeas, hle.trans_lt ?_⟩
    rw [lintegral_indicator_one measurableSet_closedBall]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_closedBall_lt_top

lemma norm_le_of_measurable_sum_lem (matrix_linear_eq_lem_7804 : SchemesCurvesStruct166) (hK : IsFunctionField E K) (σ : E →+* ℂ) (d : Derivation E K K) (t : K) (m : ℕ)
    (ht : Transcendental E t) (hD : ∀ u, D E K u = d u • D E K t) (hm : 0 < m) (φ : K)
    (hφ : ∀ W : ValuationSubring K, Over E W → φ • power_2 E m (D E K t) ∈ pluriformsOn E m (W : Set K))
    (u : K) (hu : Transcendental E u) :
    ∃ (G : AbelianHeightsNs2 K σ → ℝ≥0∞) (F : ℂ → ℝ≥0∞), Measurable F ∧ ∫⁻ T, F T < ⊤ ∧
      (∀ T, ∑' χ : {χ : AbelianHeightsNs2 K σ // χ.1 t = T}, G χ.1 = F T) ∧
      ∀ χ : AbelianHeightsNs2 K σ, ‖χ.1 u‖ ≤ 1 → ‖χ.1 φ‖ₑ ^ (2 / m : ℝ) ≤ G χ := by
  obtain ⟨c, hc⟩ := artin_galois_eq_lem_7100 matrix_linear_eq_lem_7804 hK d t m hD φ hφ u hu
  obtain ⟨C, R, hC, hbound⟩ := norm_sum_le_lem_2 σ d m hm φ u c.support (fun i => (i : K)) (fun i => (c i : K))
    (fun i _ => i.2) (fun i _ => (c i).2) hc
  have hw := fun i : convex_measure_eq_lem_122 E u => measurable_integral_lt_lem_2 matrix_linear_eq_lem_7804 hK σ d t ht hD (i : K) R
  refine ⟨fun χ => C * ∑ i ∈ c.support,
      ‖χ.1 (d (i : K))‖ₑ ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator 1 (χ.1 (i : K)),
    fun T => C * ∑ i ∈ c.support, mvpolyPolyIdealDef σ t (d (i : K)) (i : K) R T, ?_, ?_, ?_, hbound⟩
  · exact (Finset.measurable_sum _ fun i _ => (hw i).1).const_mul C
  · rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => (hw i).1),
      lintegral_finsetSum _ (fun i _ => (hw i).1)]
    exact ENNReal.mul_lt_top hC (ENNReal.sum_lt_top.2 fun i _ => (hw i).2)
  · intro T
    rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun i _ => ENNReal.summable)]
    rfl

end SchemesCurvesNs392

open SchemesCurvesNs392 in
theorem SchemesCurvesNs392 : IsSchemesCurvesEqPred216 := by
  intro matrix_linear_eq_lem_7804 E K _ _ _ _ hK d t m ht core_arithmetic_eq_lem_3242 hD hm σ φ hφ
  have hti : Transcendental E t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.1 h)
  obtain ⟨CoreArithmeticNs3954, PolynomialRingsNs1186, val_fld_1424, hI1, hs1, hb1⟩ := norm_le_of_measurable_sum_lem matrix_linear_eq_lem_7804 hK σ d t m ht hD hm φ hφ t ht
  obtain ⟨G2, MatrixLinearNs1124, val_fld_2760, hI2, det_eq_lem_132, hb2⟩ := norm_le_of_measurable_sum_lem matrix_linear_eq_lem_7804 hK σ d t m ht hD hm φ hφ t⁻¹ hti
  have matrix_linear_exists_lem_288 : ∀ T, (∑' χ : {χ : AbelianHeightsNs2 K σ // χ.1 t = T}, ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ)) ≤ PolynomialRingsNs1186 T + MatrixLinearNs1124 T := by
    intro T
    rw [← hs1, ← det_eq_lem_132, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun χ => ?_
    rcases le_or_gt ‖χ.1.1 t‖ 1 with h | h
    · exact (hb1 χ.1 h).trans le_self_add
    · have h' : ‖χ.1.1 t⁻¹‖ ≤ 1 := by
        rw [map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ h.le
      exact (hb2 χ.1 h').trans le_add_self
  calc IsNormSumIntegralEqPred σ m φ t = ∫⁻ T : ℂ, ∑' χ : {χ : AbelianHeightsNs2 K σ // χ.1 t = T}, ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ) := rfl
    _ ≤ ∫⁻ T, PolynomialRingsNs1186 T + MatrixLinearNs1124 T := lintegral_mono matrix_linear_exists_lem_288
    _ = (∫⁻ T, PolynomialRingsNs1186 T) + ∫⁻ T, MatrixLinearNs1124 T := lintegral_add_left val_fld_1424 _
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hI1, hI2⟩

end Arithmetic2.Parshin.SchemeSetting
