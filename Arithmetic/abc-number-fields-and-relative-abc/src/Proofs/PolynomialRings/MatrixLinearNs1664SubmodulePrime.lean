import Mathlib
import Proofs.PolynomialRings.PolynomialRingsNs1992PolynomialRings1092Part3
import Proofs.WittSubspace.WittSubspaceNs404Matrix228
import Foundations.TensorSpectrum.WittJetPolynomialsMatrixLinearLe
import Foundations.TensorSpectrum.WittJetPolynomialsProdEqSum
import Foundations.WittJets.WittJetPolynomialsWittSubspace328
import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart3
import Proofs.AbelianHeights.AbcStatementNaturalRadicalPart3

open MvPolynomial
open scoped BigOperators
noncomputable section
namespace Arithmetic2.MatrixLinearNs1664
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

def submodulePrimeDef (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

def IsLogCoprimeLePred2 (j B : ℕ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → B ≤
    Real.log c →
  (1 - 1 / j) * Real.log c < Real.log (AbcStatement.naturalRadical (a * b * c))

end Arithmetic2.MatrixLinearNs1664
