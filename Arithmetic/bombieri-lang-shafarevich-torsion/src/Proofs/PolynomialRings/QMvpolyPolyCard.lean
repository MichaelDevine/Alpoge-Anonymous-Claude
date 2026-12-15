import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsStruct336

set_option autoImplicit false
namespace CoreArithmeticNs1418.Q
open MvPolynomial MatrixLinearNs2372 MatrixLinearNs2372.CurveReduction

def MvpolyPolyCardStruct40 : Prop := ∀ (κ ι : Type) [Fintype κ] (S : κ → ℂ) (j : ι → κ) (R : ℕ), ContainsSpecialLinear R → Fintype.card κ ≤ R →
  AlgebraicIndependent ℚ (S ∘ j) →
  (∀ i, ∃ P : MvPolynomial (Option ι) ℤ, P ≠ 0 ∧ MatrixLinearNs1270 P R (2 ^ R) ∧ aeval (fun o => S (o.elim i j)) P = 0) →
  ∃ 𝓔 : Finset (MvPolynomial κ ℤ), (∀ f ∈ 𝓔, MatrixLinearNs1270 f (E 5 R) (2 ^ E 5 R) ∧ aeval S f = 0) ∧
    ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∀ f : MvPolynomial κ ℤ, aeval S f = 0 → aeval x f = 0
def artin_galois_eq_lem_1176 : Prop := ComplexAnalyticNs108.IsMvpolyPolyExistsPred210 → MvpolyPolyCardStruct40 → IsAbelianHeightsEqPred796

end CoreArithmeticNs1418.Q
