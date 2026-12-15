module

public import Proofs.ConvexMeasure.HeightsConvexMeasureExpPart2
public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart16
import Proofs.ConvexMeasure.ConvexMeasureNs676AbelianHeightsExistsPart2
import Proofs.ConvexMeasure.ConvexMeasureNs676ConvexMeasureExistsPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

namespace ConvexMeasureNs908
variable {R : ConvexMeasureNs2052} {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c) {σ : Type} [Fintype σ]

theorem convex_measure_le_lem_1968 {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (o : σ → Fin R.n)
    {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.matrix_linear_le_lem_4 (z α))
    {ε : ℝ} (hε : 0 < ε) : ∃ τ : W.toConvexMeasureNs1562.ConvexMeasureNs, τ.bound ≤ ε ∧
      ∀ x, tensorLiouvilleDef_126 x (W.K Z (convexMeasureDef_292 o t)) - ε * norm_integral_eq_of_measurable_lem x ≤ τ.wittSubspaceDef_534 x := by
  set N := norm_integral_eq_of_measurable_lem (W.K Z (convexMeasureDef_292 o t))
  have hN : 0 ≤ N := dist_nonneg
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_card_hyp_180, h_det_lt_hyp_2⟩ := ConvexMeasureNs676.convex_measure_le_lem_2122 N (5 * (N + ε / 2)) (half_pos hε)
  obtain ⟨τ, hm, prop_fld_466, hg⟩ := ConvexMeasureNs676.polynomial_rings_exists_of_coprime_lem_6 W h o ht (by positivity : 0 < ε / 4) core_arithmetic_eq_lem_15176
  have h_cont_hyp_126 := ConvexMeasureNs676.convex_measure_le_lem_1762 (Nat.cast_nonneg τ.m) core_arithmetic_eq_lem_15176 hm
  refine ⟨τ, ?_, fun x => (hg x).trans' ?_⟩
  · rw [ConvexMeasureNs1562.ConvexMeasureNs.bound, prop_fld_466]
    nlinarith [mul_le_mul_of_nonneg_right h_cont_hyp_126 (by positivity : 0 ≤ 5 * (N + ε / 2))]
  · nlinarith [mul_le_mul_of_nonneg_right h_card_hyp_180 (dist_nonneg : 0 ≤ norm_integral_eq_of_measurable_lem x)]

theorem convex_measure_le_lem_2740 {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, 0 < t α ∧ t α ≤ R.matrix_linear_le_lem_4 (z α))
    (x : W.X) : tensorLiouvilleDef_126 x (W.K Z (convexMeasureDef_292 o t)) ≤ W.D x := by
  have hx : 0 ≤ norm_integral_eq_of_measurable_lem x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, hb, hg⟩ := W.convex_measure_le_lem_1968 h o ht (ε := δ / (2 * (norm_integral_eq_of_measurable_lem x + 1))) (by positivity)
  have := W.prop_fld_814 τ x
  have : δ / (2 * (norm_integral_eq_of_measurable_lem x + 1)) * norm_integral_eq_of_measurable_lem x ≤ δ / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  nlinarith [hg x, mul_le_mul_of_nonneg_right hb hx]

end ConvexMeasureNs908
end PlacedTensorLiouville.Heights
