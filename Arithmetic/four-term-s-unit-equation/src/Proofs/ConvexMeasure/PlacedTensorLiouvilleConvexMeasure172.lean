module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1422
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleChainMeasurableMem

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2062
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

namespace ConvexMeasureNs2050

def convexMeasureDef_172 (x : ConvexMeasureNs1758 Λ M) : EReal := -(x.matrix_linear_le_lem_12 : EReal)

theorem convex_measure_eq_zero_lem_40 : ConvexMeasureNs1758.matrix_linear_le_lem_12 (⊤ : ConvexMeasureNs1758 Λ M) = 0 := ConvexMeasureNs1758.convex_measure_eq_lem_700 (Λ := Λ) (M := M) ▸ ConvexMeasureNs1758.convex_measure_eq_zero_lem_658 ⊤
theorem polynomial_rings_eq_lem_3596 : ConvexMeasureNs1758.matrix_linear_le_lem_12 (⊥ : ConvexMeasureNs1758 Λ M) = 0 := ConvexMeasureNs1758.convex_measure_eq_lem_7616 (Λ := Λ) (M := M) ▸ ConvexMeasureNs1758.convex_measure_eq_zero_lem_658 ⊥

omit [Infinite K] in
private theorem convex_measure_iff_lem_38 {x : ConvexMeasureNs1758 Λ M} {c : EReal} : c ≤ convexMeasureDef_172 x ↔ c ≤ 0 ∧ x.matrix_linear_le_lem_12 ≤ (-c).toENNReal := by
  rw [convexMeasureDef_172, EReal.le_neg]
  refine ⟨fun h => ⟨EReal.neg_le_neg_iff.1 ?_, ?_⟩, fun h => ?_⟩
  · simpa using (EReal.coe_ennreal_nonneg _).trans h
  · simpa using EReal.toENNReal_le_toENNReal h
  · rw [← EReal.coe_toENNReal (x := -c) (by simpa using EReal.neg_le_neg_iff.2 h.1)]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 h.2

theorem convex_measure_prop_lem_654 : FilteredRingGrading.ConvexMeasureNs558 (convexMeasureDef_172 : ConvexMeasureNs1758 Λ M → EReal) where
  bot := by simp [convexMeasureDef_172, polynomial_rings_eq_lem_3596]
  top := by simp [convexMeasureDef_172, convex_measure_eq_zero_lem_40]
  ne_top x := by simp [convexMeasureDef_172]
  sup x y := by
    have neg : ∀ a b : ℝ≥0∞, -(a : EReal) + -(b : EReal) = -((a + b : ℝ≥0∞) : EReal) := fun a b => by
      rw [EReal.coe_ennreal_add, EReal.neg_add (by simp) (by simp), sub_eq_add_neg]
    rw [convexMeasureDef_172, convexMeasureDef_172, convexMeasureDef_172, convexMeasureDef_172, neg, neg, EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact ConvexMeasureNs1758.abs_le_lem_768 x y
  ideal_exists_lem_88 := by
    let := ConvexMeasureNs2062.convexMeasureDef_22 (L := ConvexMeasureNs1758 Λ M)
    refine upperSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun x y hx lim => ?_
    exact convex_measure_iff_lem_38.2 ⟨(convex_measure_iff_lem_38.1 (hx 0)).1, ConvexMeasureNs1758.core_arithmetic_le_of_tendsto_lem_14 x y _ (tendsto_iff_dist_tendsto_zero.1 lim)
      fun i => (convex_measure_iff_lem_38.1 (hx i)).2⟩

theorem convex_measure_lt_lem_356 : FilteredRingGrading.ConvexMeasureNs996 (convexMeasureDef_172 : ConvexMeasureNs1758 Λ M → EReal) 0 := by
  refine ⟨fun S => by simp [convexMeasureDef_172, EReal.coe_ennreal_nonneg], fun a => ?_⟩
  rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
  split_ifs <;> simp [convexMeasureDef_172, convex_measure_eq_zero_lem_40, polynomial_rings_eq_lem_3596]

theorem integrable_integral_eq_lem_2 (ξ : ConvexMeasureNs1422 Λ M) : FilteredRingGrading.defect convexMeasureDef_172 0 ξ = ξ.PolynomialRingsNs64 := by
  simp [FilteredRingGrading.defect, ConvexMeasureNs1422.PolynomialRingsNs64, convexMeasureDef_172, sub_eq_add_neg]

theorem convex_measure_eq_lem_1296 : LowerSemicontinuous (ConvexMeasureNs1422.PolynomialRingsNs64 : ConvexMeasureNs1422 Λ M → ℝ≥0∞) :=
  funext (integrable_integral_eq_lem_2 (Λ := Λ) (M := M)) ▸ convex_measure_lt_lem_356.convex_measure_exists_lem_248 convex_measure_prop_lem_654

theorem convex_measure_ne_lem_112 {ξ : ConvexMeasureNs1422 Λ M} (fin : (range ξ.step).Finite) (h : ξ.ConvexMeasureNs310) (a : ℝ) : (ξ.step a).matrix_linear_le_lem_12 ≠ ∞ := by
  obtain ⟨b, hb, e⟩ := FilteredRingGrading.convex_measure_exists_lem_12 fin a
  refine fun top => h (top_le_iff.1 (le_trans ?_ (setLIntegral_le_lintegral (Icc b a) _)))
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ∞) fun c hc => by
    rw [← top, le_antisymm (ξ.anti hc.1 |>.trans e.le) (ξ.anti hc.2)]]
  simp [hb]

theorem integral_eq_lem_386 {ξ : ConvexMeasureNs1422 Λ M} (fin : (range ξ.step).Finite) (h : ∀ a, (ξ.step a).matrix_linear_le_lem_12 ≠ ∞) :
    ξ.PolynomialRingsNs64 = ENNReal.ofReal (∫ a, (ξ.step a).matrix_linear_le_lem_12.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (FilteredRingGrading.integrable_eq_lem_136 fin (fun S => S.matrix_linear_le_lem_12.toReal) (by simp [polynomial_rings_eq_lem_3596]) (by simp [convex_measure_eq_zero_lem_40]))
    (.of_forall fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (h _), ConvexMeasureNs1422.PolynomialRingsNs64]

theorem convex_measure_ne_lem_74 {ξ : ConvexMeasureNs1422 Λ M} (h : ξ.ConvexMeasureNs310) {ε : ℝ} (hε : 0 < ε) : ∃ y : ConvexMeasureNs1422 Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).matrix_linear_le_lem_12 ≠ ∞) ∧ dist ξ y < ε ∧ y.matrix_linear_le_lem_12 ≤ ξ.matrix_linear_le_lem_12 := by
  obtain ⟨y, fin, -, sum_ne_zero_of_abs_lem, le⟩ := convex_measure_lt_lem_356.convex_measure_exists_lem_146 convex_measure_prop_lem_654 ξ hε
  rw [integrable_integral_eq_lem_2, integrable_integral_eq_lem_2] at le
  exact ⟨y, fin, convex_measure_ne_lem_112 fin (ne_top_of_le_ne_top h le), sum_ne_zero_of_abs_lem, ENNReal.toReal_mono h le⟩

theorem sum_prod_ne_zero_of_mvpoly_poly_lem (ξ : ConvexMeasureNs1422 Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ y : ConvexMeasureNs1422 Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).matrix_linear_le_lem_12 ≠ ∞) ∧ dist ξ y < ε := by
  have dense := FilteredRingGrading.abs_mem_lem_246 (𝒟 := {x : ConvexMeasureNs1758 Λ M | x.matrix_linear_le_lem_12 ≠ ∞}) (by simp [convex_measure_eq_zero_lem_40]) (by simp [polynomial_rings_eq_lem_3596])
    (fun x hx y hy => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (le_self_add.trans (ConvexMeasureNs1758.abs_le_lem_768 x y)))
    fun x δ hδ => by
      obtain ⟨f, 𝔟, h, sum_ne_zero_of_abs_lem⟩ := x.2 _ (half_pos hδ)
      exact ⟨ConvexMeasureNs1758.gen Λ f 𝔟 h, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ConvexMeasureNs1758.core_arithmetic_le_lem_900 f 𝔟 h),
        ((ConvexMeasureNs1758.convex_measure_iff_lem_326 x (ConvexMeasureNs1758.gen Λ f 𝔟 h) _).2 sum_ne_zero_of_abs_lem).trans_lt (half_lt_self hδ)⟩
  obtain ⟨y, hy, sum_ne_zero_of_abs_lem⟩ := Metric.mem_closure_iff.1 (dense ξ) ε hε
  exact ⟨y, hy.1, hy.2, sum_ne_zero_of_abs_lem⟩

end ConvexMeasureNs2050
end ConvexMeasureNs2026
end PlacedTensorLiouville
