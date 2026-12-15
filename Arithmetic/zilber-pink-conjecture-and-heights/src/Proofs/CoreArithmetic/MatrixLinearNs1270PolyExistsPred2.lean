import Proofs.MatrixLinear.BinaryPolynomialCoreArithmeticNs226

set_option autoImplicit false
namespace PureShimura.MatrixLinearNs1270
open PureShimura.BinaryPolynomial
def IsPolyValExistsPred2 : Prop := ∀ (r q : ℕ) (a : ℂ) (O : ValuationSubring ℂ), IsAlgebraic ℚ a → a ≠ 0 → ArtinGaloisNs1938 r a → q.Prime → ¬ q ∣ r →
  O.valuation (q : ℂ) < 1 → ∃ t : ℤ, O.valuation a = O.valuation (q : ℂ) ^ t
def IsCoreArithmeticEqPred2504 : Prop := ∀ (S : WittSubspaceNs1120) (D : PolynomialRingsNs280) (g : ℕ) U ρ σ y u (τ : MatrixLinearNs2372.ArtinGaloisNs1088 g) v, Real D U ρ y τ → (S.C D).SchemesCurvesNs244 σ y y u →
  MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ v → MatrixLinearNs2372.TensorLiouvilleNs68 3 (v 3) 1 → WittSubspaceMainNs U ρ u v
end PureShimura.MatrixLinearNs1270
