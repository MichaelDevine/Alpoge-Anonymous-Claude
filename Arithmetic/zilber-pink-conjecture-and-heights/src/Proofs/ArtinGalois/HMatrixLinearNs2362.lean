import Proofs.PolynomialRings.HMvpolyPolyStruct158

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.H
open MvPolynomial W V K
open LinearRecurrenceNs124 (MvpolyPolyStruct30)

def MatrixLinearNs2362 (e c : ℕ) : Prop := ∀ (r Q Q₁ w ν : ℕ) (B : ℝ) (t x : Fin e → ℂ) δ (b : Fin r → ℂ) (F : Subfield ℂ) (E : IntermediateField F ℂ)
  (q : Fin e → MvPolynomial (Fin e) MvpolyPolyStruct30) (g : ℂ), Dual t δ → F = mvpolyPolyDef_32 t ⊔ .closure (.range b) → (∀ i, ArtinGaloisNs2632 Q t (b i)) → FiniteDimensional F E →
  IsGalois F E → Module.finrank F E ∣ ν → (∀ j, x j ∈ E ∧ ArtinGaloisNs2632 Q₁ t (x j) ∧ complexAnalyticDef_58 x (q j) ≠ 0 ∧ (q j).totalDegree ≤ Q ∧
    ∀ i, j < i → (q j).degreeOf i = 0) → MatrixLinearNs1324 q x B w g →
    (∀ O, CoreArithmeticNs3740.PolynomialRingsNs234 t O → ((ν * Q.factorial ^ (r + 1)) ^ (e * w) : ℕ) * (g * (Matrix.of fun i j => δ i (x j)).det ^ w) ∈ O) ∧
      ConvexMeasureNs2124 t 2 (Real.exp B * (Q + Q₁ + 2) ^ (c * w)) (g * (Matrix.of fun i j => δ i (x j)).det ^ w)

end PureShimura.PolynomialRingsNs1568.H
