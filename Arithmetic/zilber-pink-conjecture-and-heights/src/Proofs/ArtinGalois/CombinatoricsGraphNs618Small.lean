module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs50

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace ConvexMeasureReductionNs
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem small (p : CoreArithmeticNs226 L) (y : h.W.M.F) (n : (h.A.res p.1.P).M.F) (hn : ConvexMeasureConeNs14 n) :
    norm_integral_eq_of_measurable_lem (absDef_564 y) ≤ dist (h.primeDef_126 p y) n := by
  have hK := closed_abs_eq_lem (X := h.W.M.F)
  have hK' := closed_abs_eq_lem (X := (h.A.res p.1.P).M.F)
  have hpc := convex_measure_le_of_closed_lem hK.1 hK.2 y
  have hθ : ConvexMeasureConeNs18 (absDef_564 y) := hpc.1
  have hinv : ConvexMeasureConeNs18 (h.primeDef_126 p (absDef_564 y)) := fun g => by
    rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ← h.convex_measure_eq_lem_7158, ← ConvexMeasureNs210.convex_measure_eq_lem_14, hθ g]
  have hny := (h.convex_measure_eq_lem_1674 p y).2
  have h_norm_hyp_72 := (h.convex_measure_eq_lem_1674 p (absDef_564 y)).2
  have hd := h.convex_measure_le_lem_2554 p y (absDef_564 y)
  have h2 : tensorLiouvilleDef_126 y (absDef_564 y) ≤ tensorLiouvilleDef_126 (h.primeDef_126 p y) (h.primeDef_126 p (absDef_564 y)) := by
    unfold tensorLiouvilleDef_126
    rw [hny, h_norm_hyp_72]
    have := pow_le_pow_left₀ dist_nonneg hd 2
    linarith
  have h1 : tensorLiouvilleDef_126 y (absDef_564 y) = norm_integral_eq_of_measurable_lem (absDef_564 y) ^ 2 := hpc.2.1
  have h_cont_hyp_62 := convex_measure_le_of_closed_lem hK'.1 hK'.2 (h.primeDef_126 p y)
  have h3 : tensorLiouvilleDef_126 (h.primeDef_126 p y) (h.primeDef_126 p (absDef_564 y)) ≤ tensorLiouvilleDef_126 (absDef_564 (h.primeDef_126 p y)) (h.primeDef_126 p (absDef_564 y)) :=
    h_cont_hyp_62.2.2.1 _ hinv
  have h4 : ∀ a b : (h.A.res p.1.P).M.F, tensorLiouvilleDef_126 a b ≤ norm_integral_eq_of_measurable_lem a * norm_integral_eq_of_measurable_lem b := fun a b => by
    have hab : |norm_integral_eq_of_measurable_lem a - norm_integral_eq_of_measurable_lem b| ≤ dist a b := abs_dist_sub_le a b 0
    have hsq : (norm_integral_eq_of_measurable_lem a - norm_integral_eq_of_measurable_lem b) ^ 2 ≤ dist a b ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    unfold tensorLiouvilleDef_126
    nlinarith
  have h5 : norm_integral_eq_of_measurable_lem (absDef_564 (h.primeDef_126 p y)) ≤ dist (h.primeDef_126 p y) n := by
    have core_arithmetic_le_lem_1142 : absDef_564 n = 0 := (convex_measure_iff_lem_368 n).1 hn
    have hl := (CoreArithmeticNs176.convex_measure_exists_lem_332 (hK'.1.convex_measure_eq_of_closed_lem hK'.2)).dist_le_mul (h.primeDef_126 p y) n
    simp only [NNReal.coe_one, one_mul] at hl
    calc norm_integral_eq_of_measurable_lem (absDef_564 (h.primeDef_126 p y)) = dist (absDef_564 (h.primeDef_126 p y)) (absDef_564 n) := by rw [core_arithmetic_le_lem_1142]; rfl
      _ ≤ dist (h.primeDef_126 p y) n := hl
  have ha : 0 ≤ norm_integral_eq_of_measurable_lem (absDef_564 y) := dist_nonneg
  have hb : 0 ≤ norm_integral_eq_of_measurable_lem (absDef_564 (h.primeDef_126 p y)) := dist_nonneg
  have h_eq_hyp_1326 : norm_integral_eq_of_measurable_lem (absDef_564 y) ^ 2 ≤ norm_integral_eq_of_measurable_lem (absDef_564 (h.primeDef_126 p y)) * norm_integral_eq_of_measurable_lem (absDef_564 y) := by
    have := h4 (absDef_564 (h.primeDef_126 p y)) (h.primeDef_126 p (absDef_564 y))
    rw [h_norm_hyp_72] at this
    linarith
  have hle : norm_integral_eq_of_measurable_lem (absDef_564 y) ≤ norm_integral_eq_of_measurable_lem (absDef_564 (h.primeDef_126 p y)) := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact hle.trans h5

end ConvexMeasureReductionNs

end AnalyticZeroFree.Field
