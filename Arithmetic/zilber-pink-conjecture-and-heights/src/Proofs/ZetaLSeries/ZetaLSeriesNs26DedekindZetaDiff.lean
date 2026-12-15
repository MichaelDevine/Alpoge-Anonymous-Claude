import Mathlib

set_option autoImplicit false
namespace ZetaLSeriesNs26
open NumberField

def IsDedekindZetaDiffOnDiffExistsPred : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ (K : Type) [Field K] [NumberField K], ∃ f : ℂ → ℂ,
  DifferentiableOn ℂ f {s | 1 - δ < s.re} ∧ (∀ s, 1 < s.re → f s = (s - 1) * NumberField.dedekindZeta K s) ∧
    ∀ s, 1 - δ < s.re → f s ≠ 0
def PolynomialRingsMapsNs : Prop := ∃ c : ℕ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (σ : L ≃ₐ[K] L) (r : ℕ), 0 < r → ∃ (p : ℕ) (Q : Ideal (𝓞 L)), p.Prime ∧ ¬ p ∣ r ∧ Q.IsMaximal ∧
    Ideal.absNorm (Q.under (𝓞 K)) = p ∧ IsArithFrobAt (𝓞 K) σ Q ∧
    (p : ℝ) ≤ (Module.finrank ℚ L + Real.log |(discr L : ℝ)| + Real.log r + 2) ^ c
structure CoreArithmeticNs2660 : Prop where
  schemesCurvesDef_654 : IsDedekindZetaDiffOnDiffExistsPred
  ch : PolynomialRingsMapsNs

end ZetaLSeriesNs26
