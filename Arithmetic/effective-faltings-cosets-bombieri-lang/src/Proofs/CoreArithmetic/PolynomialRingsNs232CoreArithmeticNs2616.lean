import Proofs.CoreArithmetic.PolynomialRingsNs232PolynomialRings356
import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLePart7

namespace Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82 Arithmetic2.E.CoreArithmeticNs3956 Arithmetic2.TowerConstants

def CoreArithmeticNs2616 : Prop := ∀ B : ℕ → ℕ → ℕ, IsCoreArithmeticPropPred82 PolynomialRingsNs32 B → ∀ d q t : ℕ, 3 ≤ q →
  MvpolyPolyFinrankStruct38 d q (1 / (t + 1)) (coreArithmeticDef_658 B d q t)

def CoreArithmeticNs3262 : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * coreArithmeticDef_2128 q t ≤ 2 ^ (coreArithmeticDef_1282 d q t + 6) →
  polynomialRingsDef_356 d q t ^ 4 ≤ 2 ^ (4 * coreArithmeticDef_1282 d q t + 40)

def CoreArithmeticNs3044 : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * coreArithmeticDef_2128 q t ≤ 2 ^ (coreArithmeticDef_1282 d q t + 6) →
  polynomialRingsDef_356 d q t ^ 4 ≤ 2 ^ (4 * coreArithmeticDef_1282 d q t + 40) → Below 1 (coreArithmeticDef_1282 d q t) 100 (polynomialRingsDef_208 d q t) →
  Below 1 (4 * coreArithmeticDef_1282 d q t + 130) 160 (coreArithmeticDef_658 coreArithmeticDef_2280 d q t)

end Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
