module
public import Proofs.WittSubspace.CoreArithmeticNs156WittSubspaceNs630
public import Proofs.WittSubspace.CoreArithmeticNs156WittSubspaceNs616Part2

@[expose] public section

namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

theorem core_arithmetic_prop_lem_662 (hA : IsWittSubspaceEqPred264) (hC : MatrixLinearNs2590)
    (h_step_hyp_36448 : ∀ q l : ℕ, IsWittMatrixPrimeExistsPred 2 q (wittSubspaceDef_688 q) (wittSubspaceDef_748 q l) l)
    (h_step_hyp_41886 : ∀ S N : ℕ, IsMvpolyPolyPrimeExistsPred28 S N ((fun N : ℕ => (N + 1) * N)^[S] N)) (q : ℕ) :
    IsPrimeEqPred40 q (wittSubspaceDef_768 q) (wittSubspaceDef_748 q) (mvpolyPolyDef_960 q) := fun l =>
  hC q (wittSubspaceDef_688 q + 2) (wittSubspaceDef_748 q l) l (mvpolyPolyDef_960 q l) (hA q (wittSubspaceDef_688 q) (wittSubspaceDef_748 q l) l (h_step_hyp_36448 q l))
    (h_step_hyp_41886 _ _)

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
