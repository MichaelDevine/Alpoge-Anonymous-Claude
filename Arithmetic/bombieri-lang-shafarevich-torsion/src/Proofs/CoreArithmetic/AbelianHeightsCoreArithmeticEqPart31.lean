module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyStruct100

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

def IsCoreArithmeticEqPred2274 : Prop :=
  ∀ T C : ℕ → ℕ, MvpolyPolyTotDegStruct22 T C →
    PrimeStruct84 (polynomialRingsDef_720 T) (polynomialRingsDef_484 T C)
      (fun _ _ => 0)

end Arithmetic2.AbelianHeights
