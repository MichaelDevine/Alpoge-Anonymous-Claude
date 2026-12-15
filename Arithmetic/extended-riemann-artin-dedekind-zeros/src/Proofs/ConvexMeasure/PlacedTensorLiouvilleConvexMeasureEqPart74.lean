module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleChain2Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixLinearNs1238Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace Chain2
variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L]

theorem convex_measure_eq_zero_lem_546 (F : Chain2 L) : integrableIntegralDef F F = 0 := by
  have h := convex_measure_le_lem_3884 le_rfl (convex_measure_eq_zero_lem_536 F le_rfl)
    (convex_measure_eq_zero_lem_536 F le_rfl)
  simp only [zero_mul] at h
  exact le_antisymm h (sqrt_integral_le_lem F F)

theorem convex_measure_le_lem_4246 (F G : Chain2 L) : integrableIntegralDef F G = integrableIntegralDef G F := by
  simp only [integrableIntegralDef, add_comm (coeffAbsSumDef F G _)]

theorem convex_measure_eq_lem_5732 {F G : Chain2 L} (h : integrableIntegralDef F G = 0) : F = G := by
  have h' := convex_measure_le_lem_1162 F G
  rw [h, mul_zero] at h'
  exact Chain2.ext (ConvexMeasureNs2062.convex_measure_eq_lem_270 (le_antisymm h' (ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _)))

theorem abs_eq_zero_lem_448 (F G H : Chain2 L) : integrableIntegralDef F H ≤ integrableIntegralDef F G + integrableIntegralDef G H := by
  rcases (sqrt_integral_le_lem F G).eq_or_lt with h₁ | h₁
  · obtain rfl := convex_measure_eq_lem_5732 h₁.symm
    simp [convex_measure_eq_zero_lem_546]
  rcases (sqrt_integral_le_lem G H).eq_or_lt with h₂ | h₂
  · obtain rfl := convex_measure_eq_lem_5732 h₂.symm
    simp [convex_measure_eq_zero_lem_546]
  exact convex_measure_le_lem_3730 F G H h₁ h₂

instance : MetricSpace (Chain2 L) where
  dist := integrableIntegralDef
  dist_self := convex_measure_eq_zero_lem_546
  dist_comm := convex_measure_le_lem_4246
  dist_triangle := abs_eq_zero_lem_448
  eq_of_dist_eq_zero := convex_measure_eq_lem_5732

theorem integral_eq_lem_128 (F G : Chain2 L) :
    dist F G = √(2 * ∫ r in Set.Ioi (0:ℝ), (coeffAbsSumDef F G r + coeffAbsSumDef G F r)) := rfl

theorem core_arithmetic_mem_lem_374 (F G : Chain2 L) :
    ∃ μ : Measure ℝ, μ Set.univ = ENNReal.ofReal (ConvexMeasureNs1242.rank L) ∧
    (∀ r, coeffAbsSumDef F G r = ∫ a, max (a - r) 0 ∂μ) ∧ (∀ r, coeffAbsSumDef G F r = ∫ a, max (-a - r) 0 ∂μ) ∧
    dist F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  obtain ⟨μ, h⟩ := convex_measure_exists_lem_198 F G
  exact ⟨μ, h.mass, h.convex_measure_eq_lem_6880, h.integral_eq_lem_90, h.integral_eq_lem_396⟩

theorem integrable_eq_lem_38 (F G : Chain2 L) : IntegrableOn (coeffAbsSumDef F G) (Set.Ioi 0) :=
  integrable_lt_lem_8 F G

theorem cont_le_lem_22 (F G : Chain2 L) : ConvexMeasureNs2062.convexMeasureDef_34 F.pt G.pt ≤ √(ConvexMeasureNs1242.rank L) * dist F G :=
  convex_measure_le_lem_1162 F G

theorem cont_eq_lem_156 : Continuous (convex_measure_eq_lem_7024 : Chain2 L → ℝ) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal √(ConvexMeasureNs1242.rank L)) fun F G => by
    rw [Real.dist_eq, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact (ConvexMeasureNs2062.abs_le_lem_772 _ _).trans (cont_le_lem_22 F G)).continuous

private theorem convex_measure_eq_lem_3084 (s r : ℝ) (F G : Chain2 L) :
    coeffAbsSumDef (F.shift s) (G.shift s) r = coeffAbsSumDef F G r := by
  simp only [coeffAbsSumDef, convex_measure_mem_lem_274, ConvexMeasureNs1242.convex_measure_eq_lem_4574 r s, ConvexMeasureNs1242.convex_measure_le_lem_1800]

theorem convex_measure_eq_lem_702 (s : ℝ) (F G : Chain2 L) : dist (F.shift s) (G.shift s) = dist F G := by
  show integrableIntegralDef _ _ = integrableIntegralDef _ _
  simp only [integrableIntegralDef, convex_measure_eq_lem_3084]

theorem convex_measure_eq_lem_2162 (s : ℝ) (F G : Chain2 L) :
    dist (F.shift s) G ^ 2 = dist F G ^ 2 + 2 * s * (F.convex_measure_eq_lem_7024 - G.convex_measure_eq_lem_7024) + s ^ 2 * ConvexMeasureNs1242.rank L :=
  convex_measure_eq_lem_3490 s F G

theorem integral_eq_lem_338 (F H : Chain2 L) : dist F H ^ 2 / 2 =
    (∫ β in Set.Ioi (0:ℝ), (val H.pt - val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt))) +
    ∫ β in Set.Iic (0:ℝ), (val (ConvexMeasureNs1242.shift β F.pt) - val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt)) := by
  have e : ∀ r, coeffAbsSumDef F H r =
      val (ConvexMeasureNs1242.shift (-r) F.pt) - val (H.pt ⊓ ConvexMeasureNs1242.shift (-r) F.pt) := fun r => by
    rw [coeffAbsSumDef, ← ConvexMeasureNs1242.convex_measure_le_lem_1800 (-r), ConvexMeasureNs1242.convex_measure_eq_lem_4456, ConvexMeasureNs2062.rel, inf_comm]
  rw [show dist F H = integrableIntegralDef F H from rfl, integral_eq_lem_396,
    integral_add (integrable_lt_lem_8 F H) (integrable_lt_lem_8 H F)]
  simp only [e]
  rw [integral_comp_neg_Ioi (f := fun β => val (ConvexMeasureNs1242.shift β F.pt) -
    val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt)), neg_zero]
  simp only [coeffAbsSumDef, ConvexMeasureNs2062.rel]
  ring

theorem convex_measure_le_lem_4300 {F G : Chain2 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : F.pt ≤ ConvexMeasureNs1242.shift δ G.pt)
    (h₂ : G.pt ≤ ConvexMeasureNs1242.shift δ F.pt) : dist F G ≤ δ * √(ConvexMeasureNs1242.rank L) :=
  convex_measure_le_lem_3884 hδ (ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 h₁) (ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 h₂)

variable {L' : Type*} [Lattice L'] [ConvexMeasureNs1242 L']

theorem convex_measure_eq_lem_2126 (f : L → L') (hi core_arithmetic_eq_lem_15176 hs hb) : Isometry (convexMeasureDef_6 f hi core_arithmetic_eq_lem_15176 hs hb) :=
  Isometry.of_dist_eq fun F G => by
    have e : ∀ (A B : Chain2 L) r,
        coeffAbsSumDef (convexMeasureDef_6 f hi core_arithmetic_eq_lem_15176 hs hb A) (convexMeasureDef_6 f hi core_arithmetic_eq_lem_15176 hs hb B) r = coeffAbsSumDef A B r := fun A B r => by
      simp only [coeffAbsSumDef, convexMeasureDef_6, ConvexMeasureNs2062.rel, ← hs, ← hi, core_arithmetic_eq_lem_15176]
    show integrableIntegralDef _ _ = integrableIntegralDef _ _
    simp only [integrableIntegralDef, e]
end Chain2

end PlacedTensorLiouville
