import Proofs.PolynomialRings.MatrixLinearNs44CutOutIn
import Proofs.MatrixLinear.MatrixLinearNs44ConvexMeasureNs1330

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44
open PureShimura.AbelianHeightsNs16
open PureShimura.CombinatoricsGraphNs1064 (AbelianHeightsNs314)

def IsCoreArithmeticLePred84 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ U y X, D.ConvexMeasureNs1540 U y → D.finrankDef_12 U y ≤ D.sd y → MatrixLinearNs806.MatrixLinearNs1724 U X → MatrixLinearNs806.MatrixLinearNs1724 (D.submoduleDef_14 y) ((X + 2) ^ c)
def IsCoreArithmeticEqPred1472 : Prop := F.MatrixLinearNs992 → F.MatrixLinearNs2856 → F.PolynomialRingsNs1912 → F.ArtinGaloisNs2432 → MatrixLinearNs806.IsMvpolyPolyExistsPred266 → MatrixLinearNs806.IsMatrixLinearExistsPred296 → IsCoreArithmeticLePred84
def IsInjExistsPred36 : Prop := ∀ (D : PolynomialRingsNs280) Γ, SchemesCurvesGaloisNs D.L D.y₀ Γ →
  ∃ (r k : ℕ) (u : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), SchemesCurvesNs954 D Γ k u ∧ ∀ i, AbelianHeightsNs314 D k fun y => u y i
def IsCoreArithmeticEqPred678 : Prop := ConvexMeasureNs1330 → IsMatrixLinearExistsPred626 → IsInjExistsPred36

end PureShimura.MatrixLinearNs44
