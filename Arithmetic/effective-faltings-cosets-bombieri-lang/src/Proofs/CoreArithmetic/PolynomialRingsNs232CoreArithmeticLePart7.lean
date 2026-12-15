import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmetic1816

namespace Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82 Arithmetic2.E.CoreArithmeticNs3956

def IsCoreArithmeticLePred172 : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * coreArithmeticDef_2128 q t ≤ 2 ^ (coreArithmeticDef_1282 d q t + 6)

def IsSchemesCurvesPropPred32 : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * coreArithmeticDef_2128 q t ≤ 2 ^ (coreArithmeticDef_1282 d q t + 6) →
  Below 1 (coreArithmeticDef_1282 d q t) 40 (coreArithmeticDef_1082 q t + 1)

def CoreArithmeticNs3996 : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * coreArithmeticDef_2128 q t ≤ 2 ^ (coreArithmeticDef_1282 d q t + 6) →
  Below 1 (coreArithmeticDef_1282 d q t) 40 (coreArithmeticDef_1082 q t + 1) → Below 1 (coreArithmeticDef_1282 d q t) 100 (polynomialRingsDef_208 d q t)

def IsCoreArithmeticLePred240 : Prop := ∀ d q t : ℕ, 3 ≤ q → Below 1 (coreArithmeticDef_1282 d q t) 100 (polynomialRingsDef_208 d q t) →
  Below 7 (coreArithmeticDef_1282 d q t) 300 (coreArithmeticDef_2246 d q t)

def CoreArithmeticNs2136 : Prop := ∀ d q t : ℕ, coreArithmeticDef_1282 d q t + 300 ≤ d + 50 * (q + 6) ^ 2 * (t + 2)

def CoreArithmeticNs1762 : Prop := ∀ (d q : ℕ) (δ A A' : ℝ), A ≤ A' → MvpolyPolyFinrankStruct38 d q δ A → MvpolyPolyFinrankStruct38 d q δ A'

end Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
