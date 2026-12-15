import Proofs.ArtinGalois.XMatrixLinearPred94
import Proofs.CoreArithmetic.PolynomialRingsNs78CoreArithmeticNs2530
import Proofs.ArtinGalois.CoreArithmeticNs3352ArtinGaloisExists

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.X
open PureShimura
variable (F : ℕ → ℕ) (S : WittSubspaceNs1120)
def CoreArithmeticNs1856 := IsMatrixLinearPropPred94 F PolynomialRingsNs78.coreArithmeticDef_488
def CoreArithmeticNs3754 : Prop := ∀ D n R, MatrixLinearNs1292.ArtinGaloisNs72 R D → D.n ≤ n → n ≤ R → PolynomialRingsNs78.CoreArithmeticNs3754 S D n (F R)
def coreArithmeticDef_360 := IsArtinGaloisIffPred72 F (PolynomialRingsNs78.IsLogExistsPred48 S)
def IsCoreArithmeticEqPred1204 : Prop := ∀ D R, ArtinGaloisNs818 D R → Top.IsMvpolyPolyMvpolyExistsPred18 D → CoreArithmeticNs3740.ArtinGaloisNs72 D → MatrixLinearNs1292.ArtinGaloisNs72 (F R) D
def IsConvexMeasureEqPred224 : Prop := ∀ D R (r₀ : ℕ) [Fact r₀.Prime], ArtinGaloisNs818 D R → Top.IsMvpolyPolyMvpolyExistsPred18 D → 2 < r₀ → r₀ ≤ R → CoreArithmeticNs3352.CoreArithmeticNs96 S D (F R) r₀
end PureShimuraBounds.X
