import Proofs.PolynomialRings.PolynomialRingsNs52PolynomialRings1138Part2

section

namespace ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
open PolynomialRingsNs1930.WittSubspaceNs138 PolynomialRingsNs1930.AbelianHeightsNs338

def coreArithmeticDef_1274 (a g : ℕ) : ℕ := (a + g + 2) ^ (6 * a + 50)

def CoreArithmeticNs3886 : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + polynomialRingsDef_1138 N s' W ≤ coreArithmeticDef_1274 a g ∧ polynomialRingsDef_146 N g W D l' ≤ coreArithmeticDef_1274 a g ∧
    2 * (polynomialRingsDef_462 N g W D l' + 1) * (polynomialRingsDef_1138 N s' W * polynomialRingsDef_146 N g W D l' + 1) ≤ coreArithmeticDef_1274 a g ∧
    polynomialRingsDef_552 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ coreArithmeticDef_1274 a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤
        coreArithmeticDef_1274 a g ∧
    coreArithmeticDef_1274 a g ≤ coreArithmeticDef_1626 a g

def AbelianHeightsNs466 : Prop := PolynomialRingsStruct242 → MatrixLinearNs1410 → MatrixLinearNs2304 → CombinatoricsGraphNs156 →
  IsMvpolyPolyIdealEqPred30 → CoreArithmeticNs3886 → IsWittSubspaceEqPred100

end ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
