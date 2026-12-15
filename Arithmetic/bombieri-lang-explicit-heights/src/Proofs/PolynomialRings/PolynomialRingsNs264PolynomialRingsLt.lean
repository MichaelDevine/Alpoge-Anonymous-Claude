module
public import Proofs.WittSubspace.PolynomialRingsNs264CoreArithmetic2072
public import Proofs.MatrixLinear.AbelianHeightsNs390HelpersArtinGalois1890
public import Proofs.AbelianHeights.AbelianHeightsNs390LogHeightDiscrPart2
public import Proofs.AbelianHeights.AbelianHeightsNs390LogHeightDiscr

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264
open MvPolynomial AbelianHeightsNs390

theorem polynomial_rings_lt_lem_84 : AbelianHeightsNs390 := by
  intro G G' hL h_eq_hyp_746 h_step_hyp_44320 h_step_hyp_44400
  refine ⟨fun h_step_hyp_24588 => ?_, fun h_step_hyp_24588 => ?_⟩ <;>
  · intro g P T m k N f p q hB hF _ hq F _ _ y hy
    obtain ⟨b, δ, hδ, hD, h_step_hyp_5298⟩ := matrix_linear_eq_lem_13742 P T hB.1
    have hq' : ∀ i, q * δ ^ m * (f i / δ ^ m) = aeval P.x (p i) := fun i => by
      rw [← hq i]
      field_simp
    first
      | exact abelian_heights_prop_of_mvpoly_poly_lem_42 hL h_eq_hyp_746 h_step_hyp_44320 h_step_hyp_44400 h_step_hyp_24588 g (matrixLinearDef_160 P b) T m k N _ p _ hD
          (matrix_linear_eq_lem_6762 h_step_hyp_5298 hB) (matrix_linear_eq_lem_7832 h_step_hyp_5298 hF) hq' F y hy
      | exact abelian_heights_prop_of_mvpoly_poly_lem_12 hL h_eq_hyp_746 h_step_hyp_44320 h_step_hyp_44400 h_step_hyp_24588 g (matrixLinearDef_160 P b) T m k N _ p _
          hD
          (matrix_linear_eq_lem_6762 h_step_hyp_5298 hB) (matrix_linear_eq_lem_7832 h_step_hyp_5298 hF) hq' F y hy

end Arithmetic2.PolynomialRingsNs264
