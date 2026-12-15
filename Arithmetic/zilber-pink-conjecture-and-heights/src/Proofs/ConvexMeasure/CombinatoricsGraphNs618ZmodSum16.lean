module
public import Proofs.ConvexMeasure.ConvexMeasureNs198TwoConvexMeasureNs90
public import Proofs.ConvexMeasure.IndepFramesSurjective
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs1614
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs524

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] (D : ConvexMeasureNs90 W)

theorem zmod_prop_of_sum_lem_16 {e f : towerBound → ZMod p} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e f)) :
    ∃ B : ConvexMeasureNs198 p W.M, B.m = D.m ∧ ∀ γ (d : ArtinGaloisStruct14 p), ConvexMeasureNs1140 p γ → d ≠ 0 → IsSuppSubsetPred2 p 2 d →
      B.F γ d = D.zmod_eq_of_measurable_lem_2 γ fun ω => ∑ α : Fin 2, d α * (![e, f] : Fin 2 → towerBound → ZMod p) α ω := by
  have hE : MatrixLinearNs1134 fun ω α => (![e, f] : Fin 2 → towerBound → ZMod p) α ω := prime_integral_eq_lem.2 he
  obtain ⟨MatrixLinearNs2220, h_sum_hyp_130⟩ := MatrixLinearNs1134.matrix_linear_eq_lem_10900 hE
  obtain ⟨B, hm, hF, -⟩ := D.sum_zmod_ne_zero_lem_4 hE h_sum_hyp_130
  exact ⟨B, hm, hF⟩

end AnalyticZeroFree.Cone.ConvexMeasureNs1614
