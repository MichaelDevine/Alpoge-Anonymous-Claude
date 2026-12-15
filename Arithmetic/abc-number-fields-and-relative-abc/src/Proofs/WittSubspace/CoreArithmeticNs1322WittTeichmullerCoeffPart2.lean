import Proofs.CoreArithmetic.Arithmetic2CardLePred122Part2
import Proofs.CoreArithmetic.AbcStatementSharpInequalityAtPart3
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart3
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def wittTeichmullerCoeffDef_6 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
