import Proofs.WittSubspace.FixedDegreeDefsFinPlace6

namespace Arithmetic2.FixedDegree

theorem core_arithmetic_prop_lem_2568 (hA : FinPlaceStruct4) (hP : WittSubspaceNs984)
    (hU : WittSubspaceNs542) (hB : WittSubspaceNs288) (hE : WittSubspaceNs638)
    (h_ne_zero_hyp_538 : WittSubspaceNs1186) (h_ideal_hyp_96 : IsWittSubspaceEqPred1522) (hIM : MatrixLinearNs632)
    (zmodDef_324 : CoreArithmeticNs3836) (h_step_hyp_53104 : WittSubspaceNs500) (h_finrank_le_hyp_28 : IsWittSubspaceEqPred334) :
    FinPlaceMatrixDetStruct2 :=
  h_finrank_le_hyp_28 (h_step_hyp_53104 hIM zmodDef_324) (h_ideal_hyp_96 hA (h_ne_zero_hyp_538 hP hU hB hE))

theorem core_arithmetic_prop_lem_2032 (hF : InfPlaceMatrixDetStruct) (hB : IsWittSubspaceEqPred406) :
    MatrixLinearBoxNs2 :=
  fun _ => hB hF

end Arithmetic2.FixedDegree
