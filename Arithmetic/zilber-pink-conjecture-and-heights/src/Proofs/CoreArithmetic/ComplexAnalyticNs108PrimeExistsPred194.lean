import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.ArtinGalois.ComplexAnalyticNs108PrimeLt
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10 ArtinGaloisNs846 PolynomialRingsNs56)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsPrimeExistsPred194 : Prop := ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 0 R₀ ∧
  ∀ Y CoreArithmeticNs1070 : ℕ, 2 ≤ Y → 0 < CoreArithmeticNs1070 → CoreArithmeticNs1070 ≤ 2 ^ Y → ∃ l : ℕ, l.Prime ∧ Y < l ∧ l ≤ Y ^ c ∧ ¬ l ∣ CoreArithmeticNs1070
def IsDiscrFinrankLogExistsPred32 : Prop := ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 0 R₀ ∧
  ∀ (k : Type) [Field k] [NumberField k], Real.log |(NumberField.discr k : ℝ)| ≤
  (Module.finrank ℚ k : ℝ) ^ c * ∑ p ∈ (NumberField.discr k).natAbs.primeFactors, Real.log p

end MatrixLinearNs2372.ComplexAnalyticNs108
