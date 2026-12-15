import Proofs.MatrixLinear.UniformBoundsMvpolyPolyStruct118
import Proofs.PolynomialRings.MatrixLinearNs176ExistsMvpolyPoly
import Proofs.PolynomialRings.PolynomialRingsNs552DetSumExists
set_option autoImplicit false
namespace UniformBounds.PolynomialRingsNs552
theorem den (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) : UniformBounds.MvpolyPolyStruct118 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ fr σ ι _ _ _ z D x m c g fg polynomial_rings_iff_lem_218 tac_step_4
  have t := matrix_det_card_le_lem_12 j polynomial_rings_iff_lem_218.tb fr.2
  obtain ⟨D₀, d0, -⟩ := (matrixLinearDef_1116 k K fg σ z t).1
  refine matrix_linear_prop_of_matrix_lem j t fg polynomial_rings_iff_lem_218.tb polynomial_rings_iff_lem_218.fg fr.1 g fun O o a b abs_ne_zero_lem_140 => ?_
  obtain ⟨u, hu, e⟩ := tac_step_4 O ⟨o, a⟩
  have h1 : ht (j ∘ x) O ≤ 1 := max_le le_rfl (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (b (x i)))
  have h2 : O.valuation (MatrixLinearNs2160.MatrixLinearNs718.J.IsDerivExistsPred14 D u) ≤ 1 := matrixLinearDef_510 O _ fun p q => abs_ne_zero_lem_140 (D p) (fun y => ⟨_, (UniformBounds.MatrixLinearNs176.val_mem_lem j t d0.dual polynomial_rings_iff_lem_218.dual p y).symm⟩) _ (hu q)
  exact (O.valuation_le_one_iff _).1 (e.trans (mul_le_one' (pow_le_one' h1 c) (pow_le_one' h2 m)))
end UniformBounds.PolynomialRingsNs552
