module

public import Proofs.ConvexMeasure.HeightsConvexMeasureExp
public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart6
import Proofs.ConvexMeasure.ConvexMeasureNs676AbelianHeightsExists
import Proofs.ConvexMeasure.ConvexMeasureNs676ConvexMeasureExists

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

namespace ConvexMeasureNs908
variable {R : ConvexMeasureNs2052} {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c) {σ : Type} [Fintype σ]

theorem convex_measure_le_lem_1968 {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.matrix_linear_le_lem_4 (z α))
    {ε : ℝ} (hε : 0 < ε) : ∃ τ : W.toConvexMeasureNs1562.ConvexMeasureNs, τ.bound ≤ ε ∧
      ∀ x, tensorLiouvilleDef_126 x (W.K Z (convexMeasureDef_292 o t)) - ε * norm_integral_eq_of_measurable_lem x ≤ τ.wittSubspaceDef_534 x := by
  set M := norm_integral_eq_of_measurable_lem (W.K Z (convexMeasureDef_292 o t))
  have hM : 0 ≤ M := dist_nonneg
  obtain ⟨v, core_arithmetic_eq_lem_15176, hv₁, hv₂⟩ := ConvexMeasureNs676.convex_measure_le_lem_2122 M (5 * (M + 2 * (ε / 4))) (half_pos hε)
  obtain ⟨τ, count, prop_fld_466, wittSubspaceDef_534⟩ := ConvexMeasureNs676.polynomial_rings_exists_of_coprime_lem_6 W h o ht (e := ε / 4) (by positivity) core_arithmetic_eq_lem_15176
  refine ⟨τ, ?_, fun x => le_trans ?_ (wittSubspaceDef_534 x)⟩
  · calc τ.bound = 5 * (M + 2 * (ε / 4)) * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) := by
          rw [ConvexMeasureNs1562.ConvexMeasureNs.bound, prop_fld_466]
          ring
      _ ≤ 5 * (M + 2 * (ε / 4)) * v ^ (1 / 4 : ℝ) := by
          gcongr 5 * _ * ?_
          exact ConvexMeasureNs676.convex_measure_le_lem_1762 τ.m.cast_nonneg core_arithmetic_eq_lem_15176 count
      _ ≤ ε := by linarith
  · gcongr
    linarith

theorem convex_measure_le_lem_2740 {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.matrix_linear_le_lem_4 (z α))
    (x : W.X) : tensorLiouvilleDef_126 x (W.K Z (convexMeasureDef_292 o t)) ≤ W.D x := by
  have hx : 0 ≤ norm_integral_eq_of_measurable_lem x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, bound, wittSubspaceDef_534⟩ := W.convex_measure_le_lem_1968 h o ht (ε := δ / (2 * norm_integral_eq_of_measurable_lem x + 1)) (by positivity)
  have small : δ / (2 * norm_integral_eq_of_measurable_lem x + 1) * (2 * norm_integral_eq_of_measurable_lem x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.prop_fld_814 τ x, wittSubspaceDef_534 x, mul_le_mul_of_nonneg_right bound hx]

end ConvexMeasureNs908
end PlacedTensorLiouville.Heights
