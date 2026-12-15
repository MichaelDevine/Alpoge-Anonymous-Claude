import Proofs.MatrixLinear.MatrixLinearNs1698ArtinGaloisNs636
import Proofs.CoreArithmetic.NMatrixCoeffMatrix
import Proofs.CombinatoricsGraph.GCombinatoricsGraphEq
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open MatrixLinearNs2372
theorem core_arithmetic_eq_lem_6244 : coreArithmeticDef_964 := fun g R₀ hR hg => by
  have := N.abelian_heights_lt_lem_88 g
  refine ⟨1 / N.zmodZmodDef g, ?_, by positivity, fun τ h => (N.core_arithmetic_eq_lem_16776 τ h).imp fun _ => N.core_arithmetic_eq_lem_8840⟩
  rw [one_div, inv_inv]
  exact_mod_cast (Nat.le_mul_of_pos_left _ (by norm_num)).trans (CoreArithmeticNs1418.G.abs_le_lem_1282 hR hg)
end OptimalSubvarieties.MatrixLinearNs1698
