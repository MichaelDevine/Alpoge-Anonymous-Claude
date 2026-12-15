import Proofs.ArtinGalois.ArtinGaloisNs3042EqMvpolyPoly
import Proofs.MatrixLinear.ArtinGaloisNs3042PolyCoeffExists
import Proofs.ArtinGalois.ArtinGaloisNs3042MvpolyPolyExists
import Proofs.ArtinGalois.ArtinGaloisNs3042ArtinGaloisNs1476
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial IntermediateField Filter PolynomialRingsNs ENNReal
noncomputable section

namespace ArtinGaloisNs1476
variable {S : WittSubspaceNs1120 ArtinGaloisStruct462} {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (T : ArtinGaloisNs1476 S Ω)
end ArtinGaloisNs1476

structure TowerConstants (S : WittSubspaceNs1120 ArtinGaloisStruct462) (x : S.ι → ArtinGaloisStruct462) (σ : CoreArithmeticNs3364) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] extends ArtinGaloisNs1476 S Ω where
  n : σ.I → ℕ
  cmp : σ.SchemesCurvesNs522 S.d n
  e : σ.ArtinGaloisNs1088 Ω
  mem : ∀ u i, w u i ∈ e.O
  val : ∀ u i, e.val (w u i) = σ.abelian_heights_le_lem_94 S x (fun j => n j - u) i
  faithful : ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → aeval (σ.abelian_heights_le_lem_94 S x n) P = 0 → aeval (w 0) P = 0
  small : ∀ z ∈ Z, σ.ConvexMeasurePermNs (e.val z)

end
end ArtinGaloisNs3042
