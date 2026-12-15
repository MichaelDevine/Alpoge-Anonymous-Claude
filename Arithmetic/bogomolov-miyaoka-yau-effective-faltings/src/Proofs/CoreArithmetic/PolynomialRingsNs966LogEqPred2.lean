import Proofs.AbelianHeights.PolynomialRingsNs966LogHeightDiscr
import Proofs.CoreArithmetic.DivisorialModelsPolynomialRingsStruct232

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

def IsLogEqPred2 (G : ℕ → ℕ) : Prop :=
  DivisorialModels.WittSubspaceNs612 (fun g _ => G g) fun g _ d L => G g * (L / d + (1 + Real.log d) ^ G g)

def IsCoreArithmeticEqPred1292 : Prop := MatrixLinearNs2526.PolynomialRingsStruct130 → MatrixLinearNs2526.PolynomialRingsStruct226 → CompleteVarieties.CoreArithmeticNs2554.IsMvpolyPolyEqPred96 → ∀ G G',
  Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → NcardAbsStruct10 G → HeightTransfer.IsAbsMemPred12 G → PolynomialRingsNs858.IsCardExistsPred66 G → IsPolynomialRingsExistsPred108 G'

def IsCoreArithmeticLePred178 : Prop := WittSubspaceNs1084.IsFinrankAbsSumExistsPred2 → MatrixLinearNs110.FinPlaceInjStruct4 → ∀ G₀ G G' : ℕ → ℕ, (∀ b, G₀ b ≤ G b) →
  Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsPolynomialRingsExistsPred382 G →
    (DivisorialModels.IsMvpolyPolyLogHeightLePred6 G₀ → IsAbelianHeightsEqPred20 G') ∧ (IsLogEqPred2 G₀ → IsLogEqPred G')

end Arithmetic2.MilnorWood.PolynomialRingsNs966
