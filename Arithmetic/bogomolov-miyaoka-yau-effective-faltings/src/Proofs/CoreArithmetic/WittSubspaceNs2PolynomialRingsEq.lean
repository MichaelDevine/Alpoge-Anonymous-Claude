import Proofs.CoreArithmetic.WittSubspaceNs2CoreArithmeticEqPart4

namespace Arithmetic2.Parshin.WittSubspaceNs2

theorem polynomial_rings_eq_lem_56 (h1 : WittSubspaceNs926) (h2 : WittSubspaceNs1114) (h3 : IsWittSubspaceEqPred514) (h4 : IsWittSubspaceEqPred762) (h5 : IsCoreArithmeticEqPred1626) (p : WittSubspaceNs188)
    (m : WittSubspaceStruct314) (f : IsContMatrixAbsExistsPred2) (c : Core) (d : IsDerivSumExistsPred4) :
    (SchemesCurvesGaloisNs → IsAbelianHeightsExistsPred270) ∧ (IsMvpolyPolyExistsPred216 → IsFinPlaceFinrankExistsPred16) :=
  have mvpolyPolyDef_182 := h3 (h2 p m.split (h1 d)) m.polynomial_rings_le_lem_78 m.coords
  ⟨h4 p mvpolyPolyDef_182 f c, h5 p mvpolyPolyDef_182 f c⟩

end Arithmetic2.Parshin.WittSubspaceNs2
