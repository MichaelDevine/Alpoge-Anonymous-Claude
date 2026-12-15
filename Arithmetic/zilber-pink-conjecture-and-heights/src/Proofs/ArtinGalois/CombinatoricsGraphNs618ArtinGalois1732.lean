module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart84

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs854
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem artin_galois_prop_lem_1732 (I : Finset CombinatoricsGraphNs16) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ)
    (hS : CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F I) κ S) :
    CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.A.F I) (κ × h.D) (h.e κ S) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, hxI, rfl⟩ := hU
    rw [h.prop_fld_1536 x a hx, h.matrix_linear_eq_lem_2918]
    exact CoreArithmeticNs170.ConvexMeasureNs104.coreArithmeticDef_34 fun _ => CoreArithmeticNs170.ConvexMeasureNs104.gen ⟨x, a, hx, hxI, rfl⟩
  | bot ι => rw [map_bot]; exact CoreArithmeticNs170.ConvexMeasureNs104.bot _
  | inf _ _ h_step_hyp_39254 h_step_hyp_59888 => rw [map_inf]; exact CoreArithmeticNs170.ConvexMeasureNs104.inf h_step_hyp_39254 h_step_hyp_59888
  | sup _ _ h_step_hyp_39254 h_step_hyp_59888 => rw [map_sup]; exact CoreArithmeticNs170.ConvexMeasureNs104.sup h_step_hyp_39254 h_step_hyp_59888
  | map t _ ih => rw [h.e_map]; exact CoreArithmeticNs170.ConvexMeasureNs104.map _ ih
  | comap t _ ih => rw [h.matrix_fld_14]; exact CoreArithmeticNs170.ConvexMeasureNs104.comap _ ih

end AnalyticZeroFree.Field.ArtinGaloisNs854
