import Proofs.CoreArithmetic.CoreArithmeticNs3490PrimeExistsPred172

noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.AllDegreesForm

theorem core_arithmetic_eq_lem_24878 (hF : IsPrimeExistsPred172) (hL : WittSubspaceNs1210) : IsPrimeExistsPred44 := by
  intro p _ ι _ _ dep
  obtain ⟨c, hc⟩ := witt_subspace_exists_lem_58 (p := p)
  obtain ⟨π, hπ, h_integral_hyp_32⟩ := hF p dep c hc
  refine ⟨π, prodDef_148 p dep c (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p), wittProdDef dep c (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p), hπ, h_integral_hyp_32, ?_⟩
  intro A _ _ D t ht h_eq_hyp_4572
  obtain ⟨ϱ, ν, hl, matrix_linear_mem_lem_1702⟩ := hL p dep (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) c hc A D t ht h_eq_hyp_4572
  exact ⟨ϱ, ν, hl, fun x y hxy => matrix_linear_mem_lem_1702 x y hxy⟩

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
