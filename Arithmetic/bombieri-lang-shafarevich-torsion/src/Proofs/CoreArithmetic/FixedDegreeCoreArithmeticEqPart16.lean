import Proofs.WittSubspace.FixedDegreeSubmoduleStruct22

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66

theorem core_arithmetic_eq_lem_458 : IsPrimeLePred114 := by
  intro p _ m K ι _ _ Q D k k' e ε N hk hQ
  obtain ⟨R, hR, sumDef_264⟩ := hQ
  refine ⟨R, supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hR a ha).trans (by exact_mod_cast hk), sumDef_264⟩

end Arithmetic2.FixedDegree
