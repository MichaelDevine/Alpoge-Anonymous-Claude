import Proofs.PolynomialRings.PolynomialRingsNs966ConvexMeasureNs2086
import Proofs.WittSubspace.PolynomialRingsNs966WittSubspaceNs38

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966
open NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm MatrixLinearNs110

variable (G G' : ℕ → ℕ)

def IsLogHeightDiscrFinrankLePred8 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (g d : ℕ) (X : ConvexMeasureNs2086 d), X.ConvexMeasureNs1988 g X.y →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (d + 2) → F), Function.Injective y → Specialises X.y y →
    Exceptional (e g (finrank ℚ F)) (y ∘ X.T) ∨ (1 - 2 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
      primeSum (IsFinPlaceAbsExistsPred y) / finrank ℚ F + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def IsAbelianHeightsEqPred20 : Prop := IsLogHeightDiscrFinrankLePred8 (fun g r => G (g + r)) fun g r L => L / r + G (g + r)

def IsLogEqPred : Prop := IsLogHeightDiscrFinrankLePred8 (fun g _ => G g) fun g r L => G g * (L / r + (1 + Real.log r) ^ G g)

def PolynomialRingsNs70 : Prop := ∀ (g d : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin (d + 2) → F), d + 2 ≤ g →
  Function.Injective y → y 0 = 0 → y 1 = 1 → ∃ (s : ℕ) (X : ConvexMeasureNs2086 d), g ≤ s ∧ G^[9] s ≤ G' g ∧ X.ConvexMeasureNs1988 s X.y ∧
    Specialises X.y y ∧ ¬ Exceptional (G^[9] s) (y ∘ X.T)

def IsAnalyticExistsPred4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (y : Fin d → F), Function.Injective y →
  diffHeight y = 0 ∨ ∃ (d' : ℕ) (y' : Fin (d' + 2) → F), d = d' + 2 ∧ Function.Injective y' ∧ y' 0 = 0 ∧ y' 1 = 1 ∧
    IsFinPlaceAbsExistsPred y' = IsFinPlaceAbsExistsPred y ∧ diffHeight y ≤ logHeight y' + finrank ℚ F

def AbelianHeightsNs386 : Prop := ArtinGaloisMainNs4 → PolynomialRingsNs2248 → MatrixLinearNs2526.PolynomialRingsStruct130 → MatrixLinearNs2526.PolynomialRingsStruct226 →
  ∀ G, CoreArithmeticNs3170 G → PolynomialRingsNs10.CoreArithmeticNs134 G → PolynomialRingsNs70 G (jump G)
def IsAbelianHeightsEqPred872 : Prop := FinPlaceInjStruct4 → IsAnalyticExistsPred4 → ∀ G G₁ G', CoreArithmeticNs3170 G → Lift G₁ G' → PolynomialRingsNs70 G G₁ →
  IsAbelianHeightsEqPred20 G → WittSubspaceNs38 DiscrFinrankLogStruct36 G'
def IsAbelianHeightsEqPred488 : Prop := FinPlaceInjStruct4 → IsAnalyticExistsPred4 → ∀ G G₁ G', CoreArithmeticNs3170 G → Lift G₁ G' → PolynomialRingsNs70 G G₁ →
  IsLogEqPred G → WittSubspaceNs38 (fun d _ => DiscrFinrankLogStruct16 d) G'

end Arithmetic2.MilnorWood.PolynomialRingsNs966
