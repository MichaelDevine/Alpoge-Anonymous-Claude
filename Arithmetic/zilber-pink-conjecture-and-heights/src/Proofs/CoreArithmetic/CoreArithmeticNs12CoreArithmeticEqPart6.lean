import Proofs.WittSubspace.CoreArithmeticNs12WittSubspaceStruct130

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650

theorem core_arithmetic_eq_lem_9050 : WittSubspaceStruct130 := by
  intro L _ x y h
  obtain ⟨hxy, hyx⟩ := h
  ext a
  have h₁ := hxy a
  have h₂ := hyx a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
