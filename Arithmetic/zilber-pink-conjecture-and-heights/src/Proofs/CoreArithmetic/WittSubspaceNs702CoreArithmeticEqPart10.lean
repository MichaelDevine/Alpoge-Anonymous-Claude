import Proofs.CoreArithmetic.WittSubspaceNs702CoreArithmeticNs1026
import Proofs.ConvexMeasure.WittSubspaceNs702ConvexMeasure1048

open Filter
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm

theorem core_arithmetic_eq_lem_8852 (comm : CoreArithmeticNs1026) (polynomial_rings_prop_lem_2038 : IsZmodLePred8) (coreArithmeticDef_826 : MatrixLinearNs1038) : IsZmodLePred6 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c t IsArtinGaloisEqPred2082 N N' hc h_step_hyp_26672 hunif h_le_hyp_1094 h_tot_deg_le_hyp_6 h_le_hyp_6818 h_step_hyp_33090
  obtain ⟨c', hc'⟩ := coreArithmeticDef_826 p W Dg S U lam m hU hI ok o ho ι c IsArtinGaloisEqPred2082 N' hc h_step_hyp_26672 hunif h_le_hyp_6818 h_step_hyp_33090
  have hC := comm p W Dg S U lam m hU hI ok o ho ι N N' h_le_hyp_1094 h_tot_deg_le_hyp_6 h_le_hyp_6818 h_step_hyp_33090
  have hk := polynomial_rings_prop_lem_2038 p W Dg S U lam m hU hI ok o ho ι c IsArtinGaloisEqPred2082 N N' hc h_step_hyp_26672 hunif h_le_hyp_1094 h_tot_deg_le_hyp_6 h_le_hyp_6818 h_step_hyp_33090
  refine ⟨c' + c', hc'.mono fun D hD => ?_⟩
  have e : wittSubspaceDef_788 D t⁻¹ = (wittSubspaceDef_788 D t)⁻¹ := by simp [wittSubspaceDef_788]
  rw [e]
  exact ConvexMeasureNs1994.convex_measure_prop_lem_1048 (Fact.out : p.Prime).ne_zero hC hk hD (wittSubspaceDef_788 D t)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
