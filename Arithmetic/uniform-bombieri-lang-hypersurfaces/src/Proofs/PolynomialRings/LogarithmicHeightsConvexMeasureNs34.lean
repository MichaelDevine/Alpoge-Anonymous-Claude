import Proofs.AbelianHeights.LogarithmicHeightsMvpolyPolyEq
import Proofs.PolynomialRings.SearchHeightsMatrixDetDeriv

noncomputable section

namespace Arithmetic2.LogarithmicHeights

open MvPolynomial V.SchemeSetting V.EffectiveForm HeightTransfer

def ConvexMeasureNs34 : Prop := ∃ (g : ℕ) (Y : ConvexMeasureIncNs 1), Y.n = 1 ∧ Data2 (M := 1) g ![X 0 * X 1 * (X 1 - X 0)] (fun _ => 3) ![] ∧
  Y.PolynomialRingsNs10 g ∧ aeval Y.x (X 0 * X 1 * (X 1 - X 0) : MvPolynomial (Fin 2) ℤ) ≠ 0 ∧
  IsMvpolyPolyEqPred118 Y ![X 0 * X 1 * (X 1 - X 0)] 3 ∧ ∀ (F : Type) [Field F] (t : F), Specialises Y.x ![1, t]

def IsMatrixLinearEqPred2012 : Prop := SearchHeights.AbelianHeightsStruct226 → ConvexMeasureNs34

end Arithmetic2.LogarithmicHeights
