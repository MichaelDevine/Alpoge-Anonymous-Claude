module
public import Proofs.TensorLiouville.PlaquetteModelsTensorLiouvilleEqPart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open Fintype (card)
noncomputable section

lemma core_arithmetic_le_lem_4360 {D D' : ℕ} (h0 : 0 < D) (h : D ≤ D') (w : ConvexMeasureNs1494) : norm_integral_eq_of_measurable_lem D' w ≤ norm_integral_eq_of_measurable_lem D w := by
  unfold norm_integral_eq_of_measurable_lem
  refine Finset.sum_le_sum fun e _ => ?_
  have hD : (0 : ℝ) < D := by exact_mod_cast h0
  have h_eq_hyp_594 : (D : ℝ) ≤ D' := by exact_mod_cast h
  dsimp only
  gcongr
  · norm_num
lemma CoreArithmeticNs1322.norm_sum_le_lem {D D' i : ℕ} {p : TensorLiouvilleNs32} {I : Prop} {g : tensorLiouvilleDef_140 → ConvexMeasureNs1494} (H : CoreArithmeticNs1322 D i p I g) (h0 : 0 < D) (h : D ≤ D') :
    CoreArithmeticNs1322 D' i p I g :=
  ⟨H.tensor_liouville_eq_lem, H.sum, H.small, H.pole, H.div, fun s => (core_arithmetic_le_lem_4360 h0 h _).trans (H.norm s)⟩

end
end PlacedTensorLiouville.PlaquetteModels
