module
public import Proofs.ArtinGalois.DualMatrixLinearNs2650
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open Neron

def ArtinGaloisNs1564 : Prop := IsArtinGaloisPropPred34 fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : AbelianHeightsNs168 L K g), m.Regular2 →
  CombinatoricsGraphNs90 (ψ m.coeff) (fun j => ψ (m.coord j)) → m.mvpolyPolyIdealDef_80 ≠ ⊥

def IsCoreArithmeticEqPred2196 : Prop := MatrixLinearRelationsNs → SchemesCurvesNs386 → ArtinGaloisNs1014 → AbelianHeightsValuesNs2 → ArtinGaloisNs1702 → ArtinGaloisNs1564

def IsCoreArithmeticEqPred1774 : Prop := ArtinGaloisNs1014 → PolynomialRingsModelNs → CoreArithmeticNs3562 → ArtinGaloisNs34 → ConvexMeasurePermNs → ArtinGaloisNs1564 → IsFinrankLePred60 →
  ∀ R C C', IsPrimeSpectrumMatrixSumExistsPred R C → IsFinrankLePred6 C' → MatrixLinearNs2650

end Arithmetic2.AbelianHeights.Dual
