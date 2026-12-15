module
public import Proofs.SchemesCurves.AbelianHeightsDiffMatrixEq
public import Proofs.MatrixLinear.AbelianHeightsMatrixMatrix128

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial

def IsPolynomialRingsEqPred1174 : Prop :=
  IsLinIndepMatrixDerivLePred → IsMatrixDetDerivExistsPred

def IsPolynomialRingsEqPred1364 : Prop :=
  IsMvpolyPolyMatrixExistsPred166 → IsMvpolyPolyMatrixExistsPred12

def IsPolynomialRingsEqPred958 : Prop :=
  IsLinIndepMatrixDerivLtPred → IsMatrixDetDerivExistsPred

end Arithmetic2.AbelianHeights
