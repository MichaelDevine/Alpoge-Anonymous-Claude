import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.ArtinGaloisNs2408AlgebraicNumbers
import Proofs.PolynomialRings.ArtinGaloisNs2408MvpolyPolyNat
import Proofs.ArtinGalois.PolynomialRingsNsConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticUnitPart49
import Proofs.PolynomialRings.ArtinGaloisNs1976ProdEqZero
import Proofs.MatrixLinear.ArtinGaloisNs3042MatrixLinearNe
import Proofs.PolynomialRings.ArtinGaloisNs3042PolynomialRingsEqPart2
import Proofs.WittSubspace.PolynomialRingsNsPrimeNormIntegralEq
import Proofs.PolynomialRings.PolynomialRingsNs1286ArtinGaloisPred110
set_option autoImplicit false
open Polynomial Filter IntermediateField PolynomialRingsNs
open scoped ENNReal
noncomputable section
namespace ArtinGaloisNs2408

def log_height_finrank_eq_lem (a : AlgebraicNumbers) : ℝ := ArtinGaloisNs3042.affineHeight ![1, a]

def ArtinGaloisNs1938 : Prop := ∀ (E L : Type) [Field E] [Algebra AlgebraicNumbers E] [MatrixLinearNs232 AlgebraicNumbers E] [Field L] [Algebra AlgebraicNumbers L] [MatrixLinearNs232 AlgebraicNumbers L]
  (φ : E →ₐ[AlgebraicNumbers] L) (w : Place AlgebraicNumbers L),
  (∀ s : Set L, φ.fieldRange ⊔ adjoin AlgebraicNumbers s = ⊤ → (∀ a ∈ s, ∀ n : ℤ, ∃ b, w.ArtinGaloisNs3068 (a - φ b) n) → IsArtinGaloisLtPred2 φ w = 1) ∧
  (IsArtinGaloisLtPred2 φ w = 1 → ∀ (a : L) (n : ℤ), ∃ b, w.ArtinGaloisNs3068 (a - φ b) n) ∧
  ∀ (F : AlgebraicNumbers[X]) (x x' : L), 1 ≤ F.natDegree → aeval x F = aeval x' F → adjoin AlgebraicNumbers {x, x'} = ⊤ → w.nat_deg_exists_lem x < 0 → w.nat_deg_exists_lem x = -1

end ArtinGaloisNs2408
