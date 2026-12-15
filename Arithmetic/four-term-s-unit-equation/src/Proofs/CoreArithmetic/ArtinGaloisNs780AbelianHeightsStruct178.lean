import Proofs.SchemesCurves.ArtinGaloisNs780AbsSumNe

namespace Arithmetic2.ArtinGaloisNs780
open Arithmetic2.ArtinGaloisNs304

def AbelianHeightsStruct178 : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L] (a : Fin 4 → L), MatrixLinearNs232 ℂ L → genus ℂ L ≤ 1 →
  a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 → (¬ ∃ (g : L) (c : Fin 4 → ℂ), ∀ i, a i = algebraMap ℂ L (c i) * g) →
  a 0 ^ 8 = a 1 ^ 8 ∨ a 0 ^ 8 = a 2 ^ 8 ∨ a 0 ^ 8 + a 3 ^ 8 = 0 ∨ IsPolynomialRingsEqPred1046 (sum_eq_lem_2612 a)

def IsCoreArithmeticEqPred1414 : Prop := IsInjNatDegEqPred → IsSchemesCurvesEqPred318 → ArtinGaloisNs1284.MatrixLinearNs758 → ArtinGaloisNs1284.ArtinGaloisStruct166 → CoreArithmeticNs1526 → AbelianHeightsStruct178

end Arithmetic2.ArtinGaloisNs780
