module
public import Proofs.AbelianHeights.MatrixAbsMatrix
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

def IsCoreArithmeticLtPred54 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), IsMvpolyPolyMatrixExistsPred18 g M hM → IsMvpolyPolyMatrixExistsPred8 g M hM

end Arithmetic2.AbelianHeights
