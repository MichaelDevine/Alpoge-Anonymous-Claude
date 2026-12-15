module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic1354
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic2346

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] (I₀ : Finset CombinatoricsGraphNs16)

def ConvexMeasureNs1050 (η : ℝ) (u : W.M.F) : Prop := dist u (absDef_484 (IsPrimeLePred116 I₀) u) ≤ η

variable {I₀}

theorem convex_measure_eq_lem_2864 {u : W.M.F} (hu : ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) u) : ConvexMeasureNs1050 I₀ 0 u := by
  have hc := closed_abs_eq_lem_2 (X := W.M.F) (IsPrimeLePred116 I₀)
  unfold ConvexMeasureNs1050 absDef_484
  rw [convex_measure_mem_lem_500 (hc.1.convex_measure_eq_of_closed_lem hc.2) hu, dist_self]

theorem ConvexMeasureNs1050.box {η η' : ℝ} {u u' : W.M.F} (hu : ConvexMeasureNs1050 I₀ η u) (hu' : ConvexMeasureNs1050 I₀ η' u') :
    ConvexMeasureNs1050 I₀ (η + η') (u ⊞₂ u') := by
  have hc := closed_abs_eq_lem_2 (X := W.M.F) (IsPrimeLePred116 I₀)
  have hC := hc.1.convex_measure_eq_of_closed_lem hc.2
  unfold ConvexMeasureNs1050 at *
  calc dist (u ⊞₂ u') (absDef_484 (IsPrimeLePred116 I₀) (u ⊞₂ u'))
      ≤ dist (u ⊞₂ u') (absDef_484 (IsPrimeLePred116 I₀) u ⊞₂ absDef_484 (IsPrimeLePred116 I₀) u') :=
        convex_measure_le_lem_2912 hC _ (hc.1.box _ (abelian_heights_mem_of_submodule_lem_2 hC u) _ (abelian_heights_mem_of_submodule_lem_2 hC u'))
    _ ≤ dist u (absDef_484 (IsPrimeLePred116 I₀) u) + dist u' (absDef_484 (IsPrimeLePred116 I₀) u') := CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _
    _ ≤ η + η' := add_le_add hu hu'

theorem ConvexMeasureNs1050.smul {η : ℝ} {u : W.M.F} (hu : ConvexMeasureNs1050 I₀ η u) (c : ℝ≥0) : ConvexMeasureNs1050 I₀ (c * η) (c • u) := by
  have hc := closed_abs_eq_lem_2 (X := W.M.F) (IsPrimeLePred116 I₀)
  have hC := hc.1.convex_measure_eq_of_closed_lem hc.2
  unfold ConvexMeasureNs1050 at *
  calc dist (c • u) (absDef_484 (IsPrimeLePred116 I₀) (c • u)) ≤ dist (c • u) (c • absDef_484 (IsPrimeLePred116 I₀) u) :=
        convex_measure_le_lem_2912 hC _ (hc.1.smul c _ (abelian_heights_mem_of_submodule_lem_2 hC u))
    _ = c * dist u (absDef_484 (IsPrimeLePred116 I₀) u) := CoreArithmeticNs3666.convex_measure_eq_zero_lem c _ _
    _ ≤ c * η := mul_le_mul_of_nonneg_left hu c.coe_nonneg

theorem ConvexMeasureNs1050.mono {η η' : ℝ} {u : W.M.F} (hu : ConvexMeasureNs1050 I₀ η u) (h : η ≤ η') : ConvexMeasureNs1050 I₀ η' u :=
  le_trans hu h

variable {g : convexMeasureDef_312}

theorem convex_measure_eq_lem_2220 (hg : convex_measure_eq_lem_1760 g (IsPrimeLePred116 I₀) = IsPrimeLePred116 I₀) : FilteredRingGrading.ConvexMeasureShiftNs (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) (g • convexMeasureDef_424 W I₀) := by
  have h := disjoint_eq_lem_36 (W := W) I₀
  have e : g • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀) = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀) := by rw [convex_measure_eq_lem_5350 g (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I₀), hg]
  unfold FilteredRingGrading.ConvexMeasureShiftNs at *
  rw [← e, ← convex_measure_eq_lem_3814, h, convex_measure_eq_zero_lem_972]

theorem convex_measure_prop_lem_394 (hg : convex_measure_eq_lem_1760 g (IsPrimeLePred116 I₀) = IsPrimeLePred116 I₀) {u : W.M.F} (hu : ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) u) :
    ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) (g • convexMeasureDef_424 W I₀) u := by
  have hl : ConvexMeasureConeNs26 I₀ u := hu.convex_measure_prop_lem_1182 (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I₀)
  have hp : CoreArithmeticNs3666.ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) (convexMeasureDef_424 W I₀) u := core_arithmetic_prop_lem_2346 hl
  have hu' : g • u = u := hu g hg
  have h2 : tensorLiouvilleDef_126 u (convexMeasureDef_424 W I₀) = tensorLiouvilleDef_126 (g • u) (g • convexMeasureDef_424 W I₀) := (convex_measure_eq_lem_3466 g _ _).symm
  rw [hu'] at h2
  unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at hp ⊢
  rw [← h2]
  exact hp

theorem convex_measure_eq_lem_6436 (hg : convex_measure_eq_lem_1760 g (IsPrimeLePred116 I₀) = IsPrimeLePred116 I₀) {u : W.M.F} (hu : ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) u) (θ : ℝ≥0) :
    u ⊞₂ θ • (g • convexMeasureDef_424 W I₀) = g • (u ⊞₂ θ • convexMeasureDef_424 W I₀) := by
  rw [convex_measure_eq_lem_3814, hu g hg, smul_comm g θ (convexMeasureDef_424 W I₀)]

theorem convex_measure_eq_lem_4310 (hg : convex_measure_eq_lem_1760 g (IsPrimeLePred116 I₀) = IsPrimeLePred116 I₀) {u : W.M.F} (hu : ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) u) (e : ℝ≥0) :
    (u ⊞₂ (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) ⊞₂ (1 / 2 + e) • (g • convexMeasureDef_424 W I₀) = u ⊞₂ e • (g • convexMeasureDef_424 W I₀) := by
  have h : IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀) ⊞₂ g • convexMeasureDef_424 W I₀ = 0 := convex_measure_eq_lem_2220 hg
  have hpu := convex_measure_prop_lem_394 hg hu
  have hF : CoreArithmeticNs3666.ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) (g • convexMeasureDef_424 W I₀) (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) := convex_measure_prop_lem_394 hg (convex_measure_eq_lem_6708 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I₀))
  have hx : CoreArithmeticNs3666.ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) (g • convexMeasureDef_424 W I₀) (u ⊞₂ (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) :=
    ConvexMeasureNs1122.box h hpu (hF.smul _)
  have h1 := (ConvexMeasureNs1122.convex_measure_eq_lem_7110 h hpu 0 (1 / 2)).2
  rw [zero_add, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_lem_2852] at h1
  have h' : g • convexMeasureDef_424 W I₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀) = 0 := by rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090]; exact h
  have h2 := (ConvexMeasureNs1122.convex_measure_eq_lem_7110 h' hx.symm (1 / 2) e).1
  rw [← h2, h1]

end AnalyticZeroFree
