module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMem
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableAbsIntegral
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart7
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureExistsPart4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]
open CoreArithmeticNs3666
theorem convex_measure_le_lem_2362 (x y : FilteredRingGrading L) : x ⊞₂ y = core_arithmetic_prop_lem_8 x y := by
  have left : dist x (tensorLiouvilleDef_6 (1 / 2) (core_arithmetic_prop_lem_8 x y)) ≤ 1 / 2 * dist x y := (ConvexMeasureNs2082.convex_measure_eq_lem_1414 x y).le
  have right : dist (tensorLiouvilleDef_6 (1 / 2) (core_arithmetic_prop_lem_8 x y)) y ≤ (1 - 1 / 2) * dist x y := by
    rw [dist_comm, convex_measure_eq_zero_lem_14, ConvexMeasureNs2082.convex_measure_eq_lem_1414, dist_comm]; linarith
  rw [box, CoreArithmeticNs176.mid, ← CoreArithmeticNs176.convex_measure_eq_lem_4812 (by norm_num) left right, ← convex_measure_eq_lem_14, ← mul_smul]
  norm_num
theorem convex_measure_prop_lem_1492 (x y : FilteredRingGrading L) (c : ℝ) : (x ⊞₂ y).step c =
    ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by rw [convex_measure_le_lem_2362, core_arithmetic_eq_of_sum_lem_30]
theorem integral_eq_lem_164 (x y : FilteredRingGrading L) : tensorLiouvilleDef_126 x y = ∫ p, p.1 * p.2 ∂complex_analytic_eq_lem_698 x y := by
  rw [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, convex_measure_eq_lem_136, ConvexMeasureNs2082.convex_measure_eq_lem_5044, ConvexMeasureNs2082.convex_measure_eq_lem_5044, ConvexMeasureNs2082.integral_eq_lem_264, ← integralDef_34]
  ring
theorem convex_measure_eq_zero_lem_898 (x y : FilteredRingGrading L) : (x ⊞₂ y).schemes_curves_eq_lem_2 = (complex_analytic_eq_lem_698 x y).map fun p => p.1 + p.2 := by
  rw [convex_measure_le_lem_2362, convex_measure_eq_lem_6668]
theorem convex_measure_le_lem_4060 (deg : L → ℝ) (h0 : deg ⊥ = 0) (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    {x y : FilteredRingGrading L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    integralDef_30 deg x + integralDef_30 deg y ≤ integralDef_30 deg (x ⊞₂ y) := by
  rw [convex_measure_le_lem_2362]
  exact convex_measure_le_lem_2508 deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) fun _ => trivial
theorem abs_integral_eq_lem_10 (A : ℝ≥0) : LipschitzWith 1 (convex_measure_le_lem_8 A : FilteredRingGrading L → FilteredRingGrading L) := ConvexMeasureNs2082.abs_integral_eq_lem_10 A
theorem measurable_abs_integral_le_lem_2 (A : ℝ≥0) (x : FilteredRingGrading L) : dist x (x.convex_measure_le_lem_8 A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.schemes_curves_eq_lem_2 :=
  ConvexMeasureNs2082.measurable_abs_integral_le_lem_2 A x
theorem convex_measure_le_lem_3330 {δ θ : ℝ} (hδ : 0 < δ) (x : FilteredRingGrading L) : dist x (x.convex_measure_prop_lem δ θ hδ) ≤ δ * √(mass_2 L) :=
  ConvexMeasureNs2082.convex_measure_le_lem_3330 hδ x
theorem convex_measure_le_lem_1578 (deg : L → ℝ) (P : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ P, ∀ b ∈ P, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : FilteredRingGrading L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hx' : ∀ a, x.step a ∈ P)
    (hy' : ∀ a, y.step a ∈ P) :
    integralDef_30 deg x + integralDef_30 deg y ≤ integralDef_30 deg (x ⊞₂ y) ∧ ∀ a, (x ⊞₂ y).step a ∈ P := by
  rw [convex_measure_le_lem_2362]
  exact ⟨convex_measure_le_lem_2508 deg P h0 sup hx hy hx' hy', convex_measure_mem_lem_342 hx hx' hy'⟩
theorem matrix_linear_subset_lem_60 {x x' y y' : FilteredRingGrading L} (h : x ≤ x') (h' : y ≤ y') : x ⊞₂ y ≤ x' ⊞₂ y' := by
  rw [convex_measure_le_lem_2362, convex_measure_le_lem_2362]; exact ConvexMeasureNs2082.convex_measure_le_lem_30 h h'
theorem measurable_eq_lem_184 (x y : FilteredRingGrading L) : complex_analytic_eq_lem_698 x (x ⊞₂ y) = (complex_analytic_eq_lem_698 x y).map fun p => (p.1, p.1 + p.2) := by
  rw [convex_measure_le_lem_2362, convex_measure_eq_lem_6124]
theorem convex_measure_eq_lem_4738 (x : FilteredRingGrading L) (c : ℝ) : x ⊞₂ const c = x.convex_measure_eq_lem_126 c := by rw [convex_measure_le_lem_2362, ConvexMeasureNs2082.abs_eq_lem_26]
theorem convex_measure_eq_lem_6664 (x y : FilteredRingGrading L) (c : ℝ) : x.convex_measure_eq_lem_126 c ⊞₂ y = (x ⊞₂ y).convex_measure_eq_lem_126 c := by
  rw [convex_measure_le_lem_2362, convex_measure_le_lem_2362, ConvexMeasureNs2082.convex_measure_eq_lem_6144]
theorem convex_measure_eq_lem_4556 (φ ψ : ℝ → ℝ) (hφ : ConvexMeasureNs412 φ) (hψ : ConvexMeasureNs412 ψ) (h : ConvexMeasureNs412 (φ + ψ)) (x : FilteredRingGrading L) :
    comp φ hφ x ⊞₂ comp ψ hψ x = comp (φ + ψ) h x := by rw [convex_measure_le_lem_2362, ConvexMeasureNs2082.convex_measure_eq_lem_412]
theorem convex_measure_eq_lem_4350 (φ ψ : ℝ → ℝ) (hφ : ConvexMeasureNs412 φ) (hψ : ConvexMeasureNs412 ψ) (h : ConvexMeasureNs412 (φ + ψ)) (V x : FilteredRingGrading L) :
    comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ x) = comp (φ + ψ) h V ⊞₂ x := by
  rw [convex_measure_le_lem_2362, convex_measure_le_lem_2362, convex_measure_le_lem_2362, ConvexMeasureNs2082.convex_measure_eq_lem_2748]
theorem convex_measure_eq_lem_92 (h : ConvexMeasureNs412 id) (x : FilteredRingGrading L) : comp id h x = x := ConvexMeasureNs2082.convex_measure_eq_lem_92 h x
theorem convex_measure_eq_lem_1244 (t : ℝ≥0) (h : ConvexMeasureNs412 fun a => t * a) (x : FilteredRingGrading L) : t • x = comp _ h x := ConvexMeasureNs2082.abs_lt_lem_544 t h x
theorem convex_measure_eq_lem_6086 (A : ℝ≥0) (h : ConvexMeasureNs412 fun a => max (-A) (min A a)) (x : FilteredRingGrading L) : convex_measure_le_lem_8 A x = comp _ h x :=
  ConvexMeasureNs2082.convex_measure_eq_lem_6086 A h x
theorem integral_eq_lem_262 (φ ψ : ℝ → ℝ) (hφ : ConvexMeasureNs412 φ) (hψ : ConvexMeasureNs412 ψ) (x : FilteredRingGrading L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.schemes_curves_eq_lem_2 := ConvexMeasureNs2082.integral_eq_lem_262 φ ψ hφ hψ x
theorem convex_measure_prop_lem_1816 {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : FilteredRingGrading L → FilteredRingGrading L) := ConvexMeasureNs2082.convex_measure_prop_lem_1816 h hK
theorem tendsto_abs_integral_eq_lem (x : FilteredRingGrading L) : Tendsto (fun A : ℝ≥0 => convex_measure_le_lem_8 A x) atTop (𝓝 x) := ConvexMeasureNs2082.tendsto_abs_integral_eq_lem x
theorem convex_measure_le_lem_1622 {x y : FilteredRingGrading L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.convex_measure_eq_lem_126 δ) (h₂ : y ≤ x.convex_measure_eq_lem_126 δ) :
    dist x y ≤ δ * √(mass_2 L) := ConvexMeasureNs2082.convex_measure_le_lem_1622 hδ h₁ h₂
theorem closed_abs_eq_zero_lem : IsClosed {p : FilteredRingGrading L × FilteredRingGrading L | p.1 ≤ p.2} := ConvexMeasureNs2082.closed_abs_eq_zero_lem
theorem closed_abs_mem_lem_2 {S : Set L} (hS : ConvexMeasureNs2062.core_arithmetic_eq_lem_154 S ⊆ S) : IsClosed {x : FilteredRingGrading L | ∀ a, x.step a ∈ S} :=
  ConvexMeasureNs2082.closed_abs_mem_lem_2 hS
end FilteredRingGrading

end PlacedTensorLiouville
