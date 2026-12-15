import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928

namespace Deduction

open NumberField IsDedekindDomain

noncomputable section

def GaloisFinrankLogStruct (C : ℝ) : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
    (∀ a b : Gal(L/K), a * b = b * a) → ∀ (σ : Gal(L/K)) (x : ℝ), 2 ≤ x →
    |(IsPrimeSpectrumGaloisIdealNormLePred (primeSpectrumGaloisDef σ) x : ℝ) - cardNcardAbsDef σ * MatrixLinearNs1928 x| ≤
      C * cardNcardAbsDef σ * √x * (discrLogAbsDef L + Module.finrank ℚ L * Real.log x)

def GaloisIdealNormIdealStruct2 (C : ℝ) : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
    (∀ a b : Gal(L/K), a * b = b * a) → ∀ σ : Gal(L/K), 1 < Module.finrank ℚ L →
    ∃ v ∈ primeSpectrumGaloisDef σ, (Ideal.absNorm v.asIdeal).Prime ∧
      ¬ ((Ideal.absNorm v.asIdeal : ℤ) ∣ discr L) ∧
      (Ideal.absNorm v.asIdeal : ℝ) ≤ C * discrLogAbsDef L ^ 2

end

end Deduction
