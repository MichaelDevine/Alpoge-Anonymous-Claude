module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleChain2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixLinearNs1238

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace Chain2
variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L]
theorem convex_measure_eq_zero_lem_546 (F : Chain2 L) : integrableIntegralDef F F = 0 := le_antisymm (by
  simpa using convex_measure_le_lem_3884 le_rfl (convex_measure_eq_zero_lem_536 F le_rfl) (convex_measure_eq_zero_lem_536 F le_rfl))
  (sqrt_integral_le_lem F F)
theorem convex_measure_le_lem_4246 (F G : Chain2 L) : integrableIntegralDef F G = integrableIntegralDef G F := by simp only [integrableIntegralDef, add_comm]
private theorem sqrt_le_lem_186 {F G : Chain2 L} (h : integrableIntegralDef F G ≤ 0) : F = G :=
  Chain2.ext (ConvexMeasureNs2062.convex_measure_eq_lem_270 (le_antisymm
    ((convex_measure_le_lem_1162 F G).trans (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h)) (ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _)))
theorem abs_eq_zero_lem_448 (F G H : Chain2 L) : integrableIntegralDef F H ≤ integrableIntegralDef F G + integrableIntegralDef G H := by
  rcases le_or_gt (integrableIntegralDef F G) 0 with h₁ | h₁
  · rw [sqrt_le_lem_186 h₁, convex_measure_eq_zero_lem_546, zero_add]
  rcases le_or_gt (integrableIntegralDef G H) 0 with h₂ | h₂
  · rw [sqrt_le_lem_186 h₂, convex_measure_eq_zero_lem_546, add_zero]
  exact convex_measure_le_lem_3730 F G H h₁ h₂
theorem convex_measure_eq_lem_5732 {F G : Chain2 L} (h : integrableIntegralDef F G = 0) : F = G := sqrt_le_lem_186 h.le
instance : MetricSpace (Chain2 L) where
  dist := integrableIntegralDef
  dist_self := convex_measure_eq_zero_lem_546
  dist_comm := convex_measure_le_lem_4246
  dist_triangle := abs_eq_zero_lem_448
  eq_of_dist_eq_zero := convex_measure_eq_lem_5732
theorem integral_eq_lem_128 (F G : Chain2 L) : dist F G = √(2 * ∫ r in Set.Ioi (0:ℝ), (coeffAbsSumDef F G r + coeffAbsSumDef G F r)) := rfl
theorem core_arithmetic_mem_lem_374 (F G : Chain2 L) : ∃ μ : Measure ℝ, μ Set.univ = ENNReal.ofReal (ConvexMeasureNs1242.rank L) ∧
    (∀ r, coeffAbsSumDef F G r = ∫ a, max (a - r) 0 ∂μ) ∧ (∀ r, coeffAbsSumDef G F r = ∫ a, max (-a - r) 0 ∂μ) ∧
    dist F G ^ 2 = ∫ a, a ^ 2 ∂μ :=
  (convex_measure_exists_lem_198 F G).imp fun _ h => ⟨h.mass, h.convex_measure_eq_lem_6880, h.integral_eq_lem_90, h.integral_eq_lem_396⟩
theorem integrable_eq_lem_38 (F G : Chain2 L) : IntegrableOn (coeffAbsSumDef F G) (Set.Ioi 0) := integrable_lt_lem_8 F G
theorem cont_le_lem_22 (F G : Chain2 L) : ConvexMeasureNs2062.convexMeasureDef_34 F.pt G.pt ≤ √(ConvexMeasureNs1242.rank L) * dist F G := convex_measure_le_lem_1162 F G
theorem cont_eq_lem_156 : Continuous (convex_measure_eq_lem_7024 : Chain2 L → ℝ) :=
  (LipschitzWith.of_dist_le' (K := √(ConvexMeasureNs1242.rank L)) fun F G =>
    (ConvexMeasureNs2062.abs_le_lem_772 F.pt G.pt).trans (cont_le_lem_22 F G)).continuous
theorem convex_measure_eq_lem_702 (s : ℝ) (F G : Chain2 L) : dist (F.shift s) (G.shift s) = dist F G := by
  simp only [integral_eq_lem_128, coeffAbsSumDef, convex_measure_mem_lem_274, ConvexMeasureNs1242.convex_measure_eq_lem_4574 _ s, ConvexMeasureNs1242.convex_measure_le_lem_1800]
theorem convex_measure_eq_lem_2162 (s : ℝ) (F G : Chain2 L) :
    dist (F.shift s) G ^ 2 = dist F G ^ 2 + 2 * s * (F.convex_measure_eq_lem_7024 - G.convex_measure_eq_lem_7024) + s ^ 2 * ConvexMeasureNs1242.rank L :=
  convex_measure_eq_lem_3490 s F G
theorem integral_eq_lem_338 (F H : Chain2 L) : dist F H ^ 2 / 2 =
    (∫ β in Set.Ioi (0:ℝ), (val H.pt - val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt))) +
    ∫ β in Set.Iic (0:ℝ), (val (ConvexMeasureNs1242.shift β F.pt) - val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt)) := by
  have low : ∀ β, val (ConvexMeasureNs1242.shift β F.pt) - val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt) = coeffAbsSumDef F H (-β) := fun β => by
    rw [coeffAbsSumDef, ← ConvexMeasureNs1242.convex_measure_le_lem_1800 β, ← ConvexMeasureNs1242.shift_add, add_neg_cancel, ConvexMeasureNs1242.convex_measure_eq_lem_4136, ConvexMeasureNs2062.rel, inf_comm]
  simp only [low]
  rw [integral_comp_neg_Iic 0 (coeffAbsSumDef F H), neg_zero, show dist F H ^ 2 = _ from integral_eq_lem_396 F H,
    integral_add (integrable_eq_lem_38 F H) (integrable_eq_lem_38 H F), mul_div_cancel_left₀ _ two_ne_zero, add_comm]
  rfl
theorem convex_measure_le_lem_4300 {F G : Chain2 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : F.pt ≤ ConvexMeasureNs1242.shift δ G.pt)
    (h₂ : G.pt ≤ ConvexMeasureNs1242.shift δ F.pt) : dist F G ≤ δ * √(ConvexMeasureNs1242.rank L) :=
  convex_measure_le_lem_3884 hδ (ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 h₁) (ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 h₂)
variable {L' : Type*} [Lattice L'] [ConvexMeasureNs1242 L']
theorem convex_measure_eq_lem_2126 (f : L → L') (hi core_arithmetic_eq_lem_15176 hs hb) : Isometry (convexMeasureDef_6 f hi core_arithmetic_eq_lem_15176 hs hb) :=
  Isometry.of_dist_eq fun F G => by simp only [integral_eq_lem_128, coeffAbsSumDef, convexMeasureDef_6, ← hs, ConvexMeasureNs2062.rel, ← hi, core_arithmetic_eq_lem_15176]
end Chain2

end PlacedTensorLiouville
