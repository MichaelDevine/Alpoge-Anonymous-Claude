module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart9
public import Proofs.MatrixLinear.CorollariesMatrixLinear1120
public import Proofs.AbelianHeights.CorollariesMatrixLinearNs2686

@[expose] public section

namespace Corollaries

theorem abelian_heights_prop_lem_604 {F : Type} [Field F] (W : WeierstrassCurve F)
    (hj : ¬ IsIntegral ℤ (jInv W)) : IsAbelianHeightsExistsPred52 W := by
  intro σ L hL α hα
  by_contra hn
  obtain ⟨τ, μ, hμ, h_step_hyp_7594⟩ := matrix_linear_exists_lem_754 L
  have hα' : ∀ ω ∈ (matrixLinearDef_820 τ μ hμ).lattice, α * ω ∈ (matrixLinearDef_820 τ μ hμ).lattice := by
    rw [← h_step_hyp_7594]
    exact hα
  have hint : IsIntegral ℤ (discrMatrixDef τ) :=
    matrix_linear_prop_lem_1120 hμ (fun n h => hn ⟨n, h⟩) hα'
  have heq : σ (jInv W) = discrMatrixDef τ := by
    rw [← abelian_heights_eq_lem_384 hL hμ h_step_hyp_7594, jInv, map_div₀, map_pow,
      WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  rw [← heq] at hint
  exact hj ((isIntegral_algHom_iff σ.toIntAlgHom σ.injective).1 hint)

end Corollaries
