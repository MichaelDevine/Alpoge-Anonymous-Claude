module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod260

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense]
variable {I₀ : Finset CombinatoricsGraphNs16} {G : Subgroup convexMeasureDef_312} [Fintype G] {s : OnePoint (ZMod p)} {t : ℝ≥0} {w : CurveReduction p W.M}

theorem convex_measure_le_lem_3496 (hG : ∀ g ∈ G, convex_measure_eq_lem_1760 g (IsPrimeLePred116 I₀) = IsPrimeLePred116 I₀) {η : ℝ} {u u' : W.M.F} (hu : ConvexMeasureNs1050 I₀ η u)
    (hu' : ConvexMeasureNs1050 I₀ η u') (θ : ℝ≥0) :
    (zmodDef_384 I₀ G s t w θ u + zmodDef_384 I₀ G s t w θ u') / 2 ≤
      zmodDef_384 I₀ G s t w θ (mid u u') + 2 * η * (t * norm_integral_eq_of_measurable_lem w) := by
  have hfix : ∀ x : W.M.F, ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) (absDef_484 (IsPrimeLePred116 I₀) x) := fun x =>
    (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 (IsPrimeLePred116 I₀)).1 (closed_abs_eq_lem_2 (IsPrimeLePred116 I₀)).2 x).1
  set v := absDef_484 (IsPrimeLePred116 I₀) u with h_step_hyp_52626
  set v' := absDef_484 (IsPrimeLePred116 I₀) u' with h_step_hyp_32566
  have core_arithmetic_eq_lem_15176 : ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) v := hfix u
  have hv' : ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) v' := hfix u'
  have hm : ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) (mid v v') :=
    (ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 (IsPrimeLePred116 I₀)).1 (closed_abs_eq_lem_2 (IsPrimeLePred116 I₀)).2).convex v core_arithmetic_eq_lem_15176 v' hv' (1 / 2)
      ⟨by norm_num, by norm_num⟩
  have hmid : mid v v' ⊞₂ θ • convexMeasureDef_424 W I₀ = mid (v ⊞₂ θ • convexMeasureDef_424 W I₀) (v' ⊞₂ θ • convexMeasureDef_424 W I₀) := by
    have := convex_measure_eq_lem_6504 (W := W) (hG 1 G.one_mem) core_arithmetic_eq_lem_15176 hv' θ
    simpa only [one_smul] using this
  have hc := convex_measure_eq_lem_4432 (G := G) (s := s) (t := t) (w := w) (v ⊞₂ θ • convexMeasureDef_424 W I₀)
    (v' ⊞₂ θ • convexMeasureDef_424 W I₀) (1 / 2) ⟨by norm_num, by norm_num⟩
  have h3 : (zmodDef_384 I₀ G s t w θ v + zmodDef_384 I₀ G s t w θ v') / 2 ≤
      zmodDef_384 I₀ G s t w θ (mid v v') := by
    rw [convex_measure_eq_lem_5088 hG core_arithmetic_eq_lem_15176 θ, convex_measure_eq_lem_5088 hG hv' θ, convex_measure_eq_lem_5088 hG hm θ, hmid]
    have e : mid (v ⊞₂ θ • convexMeasureDef_424 W I₀) (v' ⊞₂ θ • convexMeasureDef_424 W I₀) =
        polynomial_rings_eq_lem_2166 (v ⊞₂ θ • convexMeasureDef_424 W I₀) (v' ⊞₂ θ • convexMeasureDef_424 W I₀) (1 / 2) := rfl
    rw [e]
    linarith
  have h1 := convex_measure_le_lem_1572 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ u v
  have h2 := convex_measure_le_lem_1572 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ u' v'
  have h4 := convex_measure_le_lem_1572 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ (mid v v') (mid u u')
  have h5 : dist (mid v v') (mid u u') ≤ (dist u v + dist u' v') / 2 := by
    rw [CoreArithmeticNs3666.convex_measure_le_lem_1232, CoreArithmeticNs3666.convex_measure_le_lem_1232, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    have hb := CoreArithmeticNs3666.convex_measure_eq_lem_7224 v v' u u'
    rw [dist_comm v u, dist_comm v' u'] at hb
    have : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [this]
    linarith
  have hL : 0 ≤ (t : ℝ) * norm_integral_eq_of_measurable_lem w := mul_nonneg t.2 (convex_measure_eq_zero_lem_728 w)
  have hη : 0 ≤ η := le_trans dist_nonneg hu
  have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_left (show dist u v ≤ η from hu) hL
  have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_left (show dist u' v' ≤ η from hu') hL
  have hu0 : dist u v ≤ η := hu
  have h_ne_zero_hyp_1544 : dist u' v' ≤ η := hu'
  have linear_recurrence_eq_lem_320 : (t : ℝ) * norm_integral_eq_of_measurable_lem w * dist (mid v v') (mid u u') ≤ (t : ℝ) * norm_integral_eq_of_measurable_lem w * η := by
    apply mul_le_mul_of_nonneg_left _ hL
    linarith
  nlinarith

theorem convex_measure_le_lem_4038 (hG : ∀ g ∈ G, convex_measure_eq_lem_1760 g (IsPrimeLePred116 I₀) = IsPrimeLePred116 I₀) {η : ℝ} {u : W.M.F} (hu : ConvexMeasureNs1050 I₀ η u)
    (e : ℝ≥0) :
    zmodDef_384 I₀ G s t w (1 / 2 + e) (u ⊞₂ (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) ≤
      zmodDef_384 I₀ G s t w e u + 2 * η * (t * norm_integral_eq_of_measurable_lem w) := by
  have hfix : ∀ x : W.M.F, ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) (absDef_484 (IsPrimeLePred116 I₀) x) := fun x =>
    (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 (IsPrimeLePred116 I₀)).1 (closed_abs_eq_lem_2 (IsPrimeLePred116 I₀)).2 x).1
  set v := absDef_484 (IsPrimeLePred116 I₀) u with h_step_hyp_52626
  have core_arithmetic_eq_lem_15176 : ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) v := hfix u
  have e1 : zmodDef_384 I₀ G s t w (1 / 2 + e) (v ⊞₂ (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) =
      zmodDef_384 I₀ G s t w e v := by
    unfold zmodDef_384
    refine Finset.expect_congr rfl fun g _ => ?_
    rw [convex_measure_eq_lem_4310 (hG g g.2) core_arithmetic_eq_lem_15176 e]
  have h1 := convex_measure_le_lem_1572 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) (1 / 2 + e)
    (u ⊞₂ (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) (v ⊞₂ (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀))
  have h2 := convex_measure_le_lem_1572 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) e v u
  have hd : dist (u ⊞₂ (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) (v ⊞₂ (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) ≤ dist u v := by
    have := CoreArithmeticNs3666.convex_measure_eq_lem_7224 u ((1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) v ((1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀))
    simpa using this
  have hL : 0 ≤ (t : ℝ) * norm_integral_eq_of_measurable_lem w := mul_nonneg t.2 (convex_measure_eq_zero_lem_728 w)
  have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_left (le_trans hd hu) hL
  have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_left (show dist v u ≤ η by rw [dist_comm]; exact hu) hL
  rw [e1] at h1
  nlinarith

theorem convex_measure_le_lem_950 (hG : ∀ g ∈ G, convex_measure_eq_lem_1760 g (IsPrimeLePred116 I₀) = IsPrimeLePred116 I₀) {η : ℝ} {u : W.M.F} (hu : ConvexMeasureNs956 u)
    (hη : ConvexMeasureNs1050 I₀ η u) (e : ℝ≥0) (hx : ConvexMeasureNs1050 I₀ η (PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_prop_lem_2 W e u))
    (hpr : dist (Lift.IsAbsMemPred4 G (absDef_484 (IsPrimeLePred116 I₀) u ⊞₂ e • convexMeasureDef_424 W I₀)) (absDef_484 (IsPrimeLePred116 I₀) (absDef_484 (IsPrimeLePred116 I₀) u ⊞₂ e • convexMeasureDef_424 W I₀)) ≤ η) :
    zmodDef_384 I₀ G s t w e u ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) (t • PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_prop_lem_2 W e u) w + 5 * η * (t * norm_integral_eq_of_measurable_lem w) := by
  have hfix : ∀ x : W.M.F, ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) (absDef_484 (IsPrimeLePred116 I₀) x) := fun x =>
    (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 (IsPrimeLePred116 I₀)).1 (closed_abs_eq_lem_2 (IsPrimeLePred116 I₀)).2 x).1
  set v := absDef_484 (IsPrimeLePred116 I₀) u with h_step_hyp_52626
  have core_arithmetic_eq_lem_15176 : ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) v := hfix u
  have hB : (WittSubspaceNs122.core_arithmetic_le_lem_6 I₀).Is (IsPrimeLePred116 I₀) := CombinatoricsGraphNs104.convex_measure_iff_lem_158.2 (convex_measure_iff_lem_304 I₀)
  have h_eq_hyp_4572 : PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_prop_lem_2 W e v = absDef_484 (IsPrimeLePred116 I₀) (v ⊞₂ e • convexMeasureDef_424 W I₀) := by
    rw [abs_le_lem_1736 hB core_arithmetic_eq_lem_15176 e]
    simp [WittSubspaceNs122.mvpoly_poly_eq_lem_14, WittSubspaceNs122.core_arithmetic_le_lem_6]
  have hcf : ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) (PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_prop_lem_2 W e v) := convex_measure_le_lem_1146 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I₀) core_arithmetic_eq_lem_15176 e
  have h5 : zmodDef_260 G s t w (absDef_484 (IsPrimeLePred116 I₀) (v ⊞₂ e • convexMeasureDef_424 W I₀)) =
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) (t • PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_prop_lem_2 W e v) w := by
    rw [← h_eq_hyp_4572]
    unfold zmodDef_260
    have hg : ∀ g : G, (g : convexMeasureDef_312) • PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_prop_lem_2 W e v = PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_prop_lem_2 W e v :=
      fun g => hcf g (hG g g.2)
    simp only [hg]
    exact Finset.expect_const ⟨⟨1, G.one_mem⟩, Finset.mem_univ _⟩ _
  have h1 := convex_measure_le_lem_1572 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) e u v
  have h2 := convex_measure_eq_lem_5088 (s := s) (t := t) (w := w) hG core_arithmetic_eq_lem_15176 e
  have h3 := convex_measure_le_lem_330 (G := G) (s := s) (t := t) (w := w) (v ⊞₂ e • convexMeasureDef_424 W I₀)
  have h4 := convex_measure_le_lem_2678 (G := G) (s := s) (t := t) (w := w) (Lift.IsAbsMemPred4 G (v ⊞₂ e • convexMeasureDef_424 W I₀))
    (absDef_484 (IsPrimeLePred116 I₀) (v ⊞₂ e • convexMeasureDef_424 W I₀))
  have core_arithmetic_eq_lem_23628 := ConvexMeasureNs1422.matrix_linear_le_lem_2242 (ξ := w) (s := linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) (z := t • PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_prop_lem_2 W e v)
    (z' := t • PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_prop_lem_2 W e u)
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem] at core_arithmetic_eq_lem_23628
  have h_dvd_hyp_98 : dist (PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_prop_lem_2 W e v) (PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_prop_lem_2 W e u) ≤ dist v u :=
    convex_measure_le_lem_2350 (ConvexMeasureConeNs2.convex_measure_eq_lem_7594 core_arithmetic_eq_lem_15176 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I₀)) hu e
  have hL : 0 ≤ (t : ℝ) * norm_integral_eq_of_measurable_lem w := mul_nonneg t.2 (convex_measure_eq_zero_lem_728 w)
  have huv : dist u v ≤ η := hη
  have h_lt_hyp_1032 : 0 ≤ η := le_trans dist_nonneg huv
  have hvu : dist v u ≤ η := by rw [dist_comm]; exact huv
  have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_left huv hL
  have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_left hpr hL
  have linear_recurrence_eq_lem_320 : (t : ℝ) * dist (PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_prop_lem_2 W e v) (PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_prop_lem_2 W e u) * norm_integral_eq_of_measurable_lem w ≤
      (t : ℝ) * norm_integral_eq_of_measurable_lem w * η := by
    have := mul_le_mul_of_nonneg_left (le_trans h_dvd_hyp_98 hvu) hL
    nlinarith [convex_measure_eq_zero_lem_728 w, t.2, dist_nonneg (x := PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_prop_lem_2 W e v) (y := PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_prop_lem_2 W e u)]
  nlinarith

end AnalyticZeroFree
