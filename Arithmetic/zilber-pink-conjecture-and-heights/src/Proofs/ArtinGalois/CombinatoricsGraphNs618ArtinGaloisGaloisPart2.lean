module
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart8

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field

theorem CoreArithmeticNs134.artin_galois_prop_of_galois_lem_18 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {artinGaloisDef_1328 : ℝ} {m0 : ℕ}
    (hL : CoreArithmeticNs134 h artinGaloisDef_1328 m0) (τ : L ≃ₐ[ℚ] L) : MatrixLinearBoxNs (h.matrix_linear_eq_of_mvpoly_poly_lem τ) artinGaloisDef_1328 := by
  exact
    { one_le := le_trans (by norm_num) hL.hundred
      card_le := hL.convex_measure_le_lem_1108
      cover := hL.cover τ
      sum_le_lem_1390 := fun a j => (hL.house τ a).1 j
      inf_place_exp_le_lem_6 := fun a => (hL.house τ a).2 }

end AnalyticZeroFree.Field
