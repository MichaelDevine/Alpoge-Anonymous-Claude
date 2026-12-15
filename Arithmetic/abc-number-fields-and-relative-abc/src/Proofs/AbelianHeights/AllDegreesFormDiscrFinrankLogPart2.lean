import Proofs.AbelianHeights.AbcStatementNaturalRadicalPart3

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField IsDedekindDomain Module

def discrFinrankLogDef_4 (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def artinGaloisDef_10 (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  B * ((1 + Real.log (finrank ℚ F)) ^ B + discrFinrankLogDef_4 F)

def IsAbelianHeightsEqPred268 (A : ℕ → ℕ) : Prop := ∀ n d : ℕ, AbcStatement.ArtinGaloisNs1958 d (1 / (n + 1)) (A n)

def IsMvpolyPolyPrimeSpectrumLtPred {F : Type} [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : v.intValuation (MvPolynomial.eval ![a, b] G) < max (v.intValuation a)
        (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end Arithmetic2.AllDegreesForm
