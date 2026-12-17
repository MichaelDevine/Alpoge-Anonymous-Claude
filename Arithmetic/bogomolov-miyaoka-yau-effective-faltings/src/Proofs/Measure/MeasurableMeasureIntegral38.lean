import Proofs.Measure.MeasureNumberFieldDerivationMem

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory AuxNs2369
open scoped ENNReal NNReal TensorProduct

namespace AuxNs2757
variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

def aux_sym_257 (σ : E →+* ℂ) (t w a : K) (R : ℝ) (T : ℂ) : ℝ≥0∞ :=
  ∑' χ : {χ : AuxNs43 K σ // χ.1 t = T}, ‖χ.1.1 w‖ₑ ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator 1 (χ.1.1 a)

lemma measurable_integral_lt_of_derivation_lem (aux_sym_6199 : AuxStruct205) (hK : auxDef_3164 E K) (σ : E →+* ℂ) (d : Derivation E K K) (t : K)
    (ht : Transcendental E t) (hD : ∀ u, D E K u = d u • D E K t) (a : K) (R : ℝ) :
    Measurable (aux_sym_257 σ t (d a) a R) ∧ ∫⁻ T, aux_sym_257 σ t (d a) a R T < ⊤ := by
  by_cases hda : d a = 0
  · have h0 : aux_sym_257 σ t (d a) a R = 0 := by
      funext T; simp [aux_sym_257, hda]
    rw [h0]; exact ⟨measurable_zero, by simp⟩
  · obtain ⟨hmeas, hle⟩ := aux_sym_6199.fld_265 E K hK σ t a (d a) ((Metric.closedBall (0 : ℂ) R).indicator 1)
      (aux_sym_257 σ t (d a) a R) ht hda (hD a) (measurable_one.indicator measurableSet_closedBall) (fun T => rfl)
    refine ⟨hmeas, hle.trans_lt ?_⟩
    rw [lintegral_indicator_one measurableSet_closedBall]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_closedBall_lt_top

lemma measurable_integral_le_of_derivation_lem (aux_sym_6199 : AuxStruct205) (hK : auxDef_3164 E K) (σ : E →+* ℂ) (d : Derivation E K K) (t : K) (m : ℕ)
    (ht : Transcendental E t) (hD : ∀ u, D E K u = d u • D E K t) (hm : 0 < m) (φ : K)
    (hφ : ∀ W : ValuationSubring K, Over E W → φ • aux_decl_196 E m (D E K t) ∈ pluriformsOn_2 E m (W : Set K))
    (u : K) (hu : Transcendental E u) :
    ∃ (G : AuxNs43 K σ → ℝ≥0∞) (F : ℂ → ℝ≥0∞), Measurable F ∧ ∫⁻ T, F T < ⊤ ∧
      (∀ T, ∑' χ : {χ : AuxNs43 K σ // χ.1 t = T}, G χ.1 = F T) ∧
      ∀ χ : AuxNs43 K σ, ‖χ.1 u‖ ≤ 1 → ‖χ.1 φ‖ₑ ^ (2 / m : ℝ) ≤ G χ := by
  obtain ⟨c, hc⟩ := aux_sym_7565 aux_sym_6199 hK d t m hD φ hφ u hu
  obtain ⟨C, R, hC, hbound⟩ := sum_lem_9 σ d m hm φ u c.support (fun i => (i : K)) (fun i => (c i : K))
    (fun i _ => i.2) (fun i _ => (c i).2) hc
  have hw := fun i : aux_sym_354 E u => measurable_integral_lt_of_derivation_lem aux_sym_6199 hK σ d t ht hD (i : K) R
  refine ⟨fun χ => C * ∑ i ∈ c.support,
      ‖χ.1 (d (i : K))‖ₑ ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator 1 (χ.1 (i : K)),
    fun T => C * ∑ i ∈ c.support, aux_sym_257 σ t (d (i : K)) (i : K) R T, ?_, ?_, ?_, hbound⟩
  · exact (Finset.measurable_sum _ fun i _ => (hw i).1).const_mul C
  · rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => (hw i).1),
      lintegral_finsetSum _ (fun i _ => (hw i).1)]
    exact ENNReal.mul_lt_top hC (ENNReal.sum_lt_top.2 fun i _ => (hw i).2)
  · intro T
    rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun i _ => ENNReal.summable)]
    rfl

end AuxNs2757

open AuxNs2757 in
theorem AuxNs2757 : auxDef_7122 := by
  intro aux_sym_6199 E K _ _ _ _ hK d t m ht aux_sym_1538 hD hm σ φ hφ
  have hti : Transcendental E t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.1 h)
  obtain ⟨aux_sym_10825, aux_sym_5369, aux_sym_2568, hI1, hs1, hb1⟩ := measurable_integral_le_of_derivation_lem aux_sym_6199 hK σ d t m ht hD hm φ hφ t ht
  obtain ⟨G2, aux_sym_4354, aux_sym_4641, hI2, aux_sym_4074, hb2⟩ := measurable_integral_le_of_derivation_lem aux_sym_6199 hK σ d t m ht hD hm φ hφ t⁻¹ hti
  have aux_sym_2202 : ∀ T, (∑' χ : {χ : AuxNs43 K σ // χ.1 t = T}, ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ)) ≤ aux_sym_5369 T + aux_sym_4354 T := by
    intro T
    rw [← hs1, ← aux_sym_4074, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun χ => ?_
    rcases le_or_gt ‖χ.1.1 t‖ 1 with h | h
    · exact (hb1 χ.1 h).trans le_self_add
    · have h' : ‖χ.1.1 t⁻¹‖ ≤ 1 := by
        rw [map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ h.le
      exact (hb2 χ.1 h').trans le_add_self
  calc integralRingHomComplexDef σ m φ t = ∫⁻ T : ℂ, ∑' χ : {χ : AuxNs43 K σ // χ.1 t = T}, ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ) := rfl
    _ ≤ ∫⁻ T, aux_sym_5369 T + aux_sym_4354 T := lintegral_mono aux_sym_2202
    _ = (∫⁻ T, aux_sym_5369 T) + ∫⁻ T, aux_sym_4354 T := lintegral_add_left aux_sym_2568 _
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hI1, hI2⟩

end aux_sym_5167.AuxNs6225.aux_sym_956
