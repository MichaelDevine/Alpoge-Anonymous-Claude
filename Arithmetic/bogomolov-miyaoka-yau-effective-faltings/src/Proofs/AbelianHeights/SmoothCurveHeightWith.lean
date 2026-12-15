import Proofs.ArtinGalois.SmoothCurveArtinGaloisExists

noncomputable section
namespace Arithmetic2.SmoothCurve
open MilnorWood Module NumberField IsDedekindDomain
open scoped LaurentSeries

def HeightWith (g r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (C : SmoothCurve F) (x : C.CoreArithmeticNs62) (j : C.field →ₐ[F] F⸨X⸩) (S : Finset (HeightOneSpectrum (𝓞 F))),
  finrank ℚ F ≤ r → C.genus = g → IsArtinGaloisIffPred116 x j → C.IsPolyPrimeSpectrumIdealMemPred S → ∀ m : ℕ, 0 < m →
    FormsLe m (extend_2 (regularOff j) E) (m * finrank F E *
      (a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B))

def MatrixLinearNs1664 : Prop := (∀ n : ℕ, 0 < n → ∀ a < (1 : ℝ), ∀ b B, ¬ HeightWith (2 * n + 1 - n.gcd 4) 1 a b B) ∧
  ∀ g r : ℕ, 2 ≤ g → 2 ≤ r → ∀ b < (1 : ℝ), ∀ a B, ¬ HeightWith g r a b B

end Arithmetic2.SmoothCurve
