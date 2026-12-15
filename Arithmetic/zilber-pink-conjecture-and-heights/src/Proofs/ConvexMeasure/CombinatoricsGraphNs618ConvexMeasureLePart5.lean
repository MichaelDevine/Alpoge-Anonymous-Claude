module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart35
public import Proofs.ConvexMeasure.ConvexMeasureNs1308SumsConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
open CoreArithmeticNs3666

theorem convex_measure_le_lem_2070 {X : Type} [MetricSpace X] [MulAction convexMeasureDef_312 X] [IsIsometricSMul convexMeasureDef_312 X] (g : convexMeasureDef_312)
    (x y : X) : dist (g • x) x ≤ dist (g • y) y + 2 * dist x y := by
  linarith [dist_triangle4 (g • x) (g • y) y x, dist_smul g x y, dist_comm y x]

section
variable {K : Type} [Field K] [Infinite K] {W : ConvexMeasureNs210 K} {ι Δ : Type} [Fintype ι]

def CombinatoricsGraphNs2 (L : ConvexMeasureNs832 W.M W.mass) (ν : ι → K) (ϑ R τ D : ℝ) (Z : towerBound → Δ) (z : ι → W.M.F)
    (u : W.M.F) : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (E : towerBound → Γ) (x wittSubspaceDef_1026 : ι → W.M.F) (x₀ : W.M.F) (χ : FilteredRingGrading L.S) (g : convexMeasureDef_312)
    (δ : ℝ), MatrixLinearNs1134 E → Indep E Z →
    (∀ i, ConvexMeasureConeNs14 (x i) ∧ ConvexMeasureConeNs2 E (x i) ∧ ConvexMeasureExactNs (wittSubspaceDef_1026 i) R ∧ dist (wittSubspaceDef_1026 i) (x i) ≤ τ) → ConvexMeasureConeNs14 x₀ →
    ConvexMeasureConeNs2 E x₀ → ConvexMeasureExactNs χ R → L.integralDef_50 χ ≠ ∞ → ϑ * (L.integralDef_50 χ).toReal ≤ 1 →
    (∀ i, dist (L.artin_galois_eventually_lem_124 (ν i) χ) (x i) ≤ 3) → dist (L.artin_galois_eventually_lem_124 0 χ) x₀ ≤ 3 →
    (∀ i, dist (g • (wittSubspaceDef_1026 i ⊞₂ z i)) (wittSubspaceDef_1026 i ⊞₂ z i) ≤ δ) → dist (g • (x₀ ⊞₂ u)) (x₀ ⊞₂ u) ≤ δ + D
end

theorem convex_measure_le_lem_644 :
    ∀ᶠ s : Sc in val_eq_lem_8, 0 < s.convexMeasureDef_126 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.convexMeasureDef_126 16 := by
  filter_upwards [convex_measure_eventually_lem_46 1, convex_measure_le_lem_3066 4 21] with s hl matrix_eq_zero_lem_168
  refine ⟨by unfold Sc.convexMeasureDef_126; positivity, by linarith, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.convexMeasureDef_126 16 := by rw [Sc.convexMeasureDef_126, inv_pow]; field_simp; ring

theorem convex_measure_le_lem_2000 : ∀ᶠ s : Sc in val_eq_lem_8, ∀ {K : Type} [Field K] [Infinite K] (W : ConvexMeasureNs210 K)
    [W.IsDense] (L : ConvexMeasureNs832 W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ)
    (Z : towerBound → Δ) (z : ι → W.M.F) (h_poly_hyp_58 : FilteredRingGrading L.S), CoreArithmeticNs48 ν s.J⁻¹ →
    (∀ i, ConvexMeasureConeNs2 Z (z i) ∧ ConvexMeasureExactNs (z i) (s.lam ^ 5) ∧ norm_integral_eq_of_measurable_lem (z i) ≤ m) →
    L.ConvexMeasureNs24 ν (s.convexMeasureDef_126 16) z h_poly_hyp_58 → ConvexMeasureExactNs h_poly_hyp_58 (s.lam ^ 5) →
    CombinatoricsGraphNs2 L ν (s.convexMeasureDef_126 16) (s.lam ^ 5) (s.convexMeasureDef_126 17) (20 * √(m + 1)) Z z (L.artin_galois_eventually_lem_124 0 h_poly_hyp_58) := by
  filter_upwards [_root_.PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.split 16, convex_measure_le_lem_644, convex_measure_eventually_lem_46 1] with s sp ⟨pos, h_ne_zero_hyp_608, IsCombinatoricsGraphLtPred12⟩ hl
    K _ _ W _ L ι Δ _ _ ν m Z z h_poly_hyp_58 hν hz h₀ r₀
  intro Γ _ E x wittSubspaceDef_1026 x₀ χ g δ hE hi hx n₀ f₀ hχ fin h_step_hyp_60714 sum_ne_zero_of_abs_lem convex_measure_le_lem_3234 hg
  have hm : 0 ≤ m := (convex_measure_eq_zero_lem_728 _).trans (hz (Classical.arbitrary ι)).2.2
  have convexMeasureDef_462 : ∀ i, ConvexMeasureExactNs (wittSubspaceDef_1026 i ⊞₂ z i) (2 * s.lam ^ 5) := fun i => by
    simpa [two_mul] using (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, hξ, h_step_hyp_26964⟩ := L.core_arithmetic_exists_of_closed_abs_lem hν pos (by positivity) IsCombinatoricsGraphLtPred12 _ convexMeasureDef_462
  have sq := sp W L ν (s.convexMeasureDef_126 16) (s.lam ^ 5) m E Z x wittSubspaceDef_1026 z x₀ 0 χ h_poly_hyp_58 ξ hν le_rfl
    (pow_le_pow_right₀ hl (by norm_num)) hm hE hi hx n₀ f₀ hz hχ fin h_step_hyp_60714 sum_ne_zero_of_abs_lem convex_measure_le_lem_3234 h₀ r₀ hξ h_step_hyp_26964
  have abs_le_lem_1434 := (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (sq.trans
    (by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num : _ ≤ (10 * √(m + 1)) ^ 2))
  have move := convex_measure_le_lem_1838 L pos.le g hξ hξ hg ⟨_, _, hν, pos, by positivity, IsCombinatoricsGraphLtPred12, convexMeasureDef_462⟩ 0
  linarith [convex_measure_le_lem_2070 g (x₀ ⊞₂ L.artin_galois_eventually_lem_124 0 h_poly_hyp_58) (L.artin_galois_eventually_lem_124 0 ξ), dist_comm (L.artin_galois_eventually_lem_124 0 ξ) (x₀ ⊞₂ L.artin_galois_eventually_lem_124 0 h_poly_hyp_58)]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
