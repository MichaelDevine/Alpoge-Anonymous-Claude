module
public import Proofs.WittSubspace.CoreCoreArithmeticInj
public import Proofs.WittSubspace.IsValidWittAuxiliaryPolyPolynomialRingsLemmas
public import Proofs.CoreArithmetic.CoreAbsSumEq
public import Proofs.WittSubspace.WittSubspaceNs42MatrixLinearNs166

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Core


def IsCoreArithmeticEqPred1274 : Prop := MatrixLinearNs1980 → IsLogHeightNatDegExistsPred2

def IsPrimeEqPred46 : Prop :=
  (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.WittSubspaceNs392 p K) → IsLogHeightNatDegExistsPred2 → IsLogHeightSeparableExistsPred

def CoreArithmeticNs2750 : Prop := IsLogHeightSeparableExistsPred → AbcStatement.IsCoreArithmeticExistsPred98

end Arithmetic2.WittSubspaceWeightNs10.Core
