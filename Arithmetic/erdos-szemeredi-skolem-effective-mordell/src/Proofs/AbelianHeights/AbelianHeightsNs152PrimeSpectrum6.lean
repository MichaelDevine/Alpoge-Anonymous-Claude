module
public import Proofs.CoreArithmetic.AbcStatementSharpInequalityAt

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs152

open NumberField IsDedekindDomain Real Module

open scoped Classical

variable {F : Type} [Field F] [NumberField F]

def valPrimeSpectrumDef_6 (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ := -WithZero.log (v.valuation F x)

def logNorm (v : HeightOneSpectrum (𝓞 F)) : ℝ := log (Ideal.absNorm v.asIdeal)

def valPrimeSpectrumDef_4 (a b c : ℝ) (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℝ :=
  max 0 ((if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then 1 else 0)
    - a * max 0 (valPrimeSpectrumDef_6 v x : ℝ) - b * max 0 (valPrimeSpectrumDef_6 v (x - 1) : ℝ) - c * max 0 (-(valPrimeSpectrumDef_6 v x) : ℝ))

def primeSpectrumFinrankSumDef_4 (a b c : ℝ) (x : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), valPrimeSpectrumDef_4 a b c v x * logNorm v) / finrank ℚ F

def IntegralAt (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  v.valuation F W.a₁ ≤ 1 ∧ v.valuation F W.a₂ ≤ 1 ∧ v.valuation F W.a₃ ≤ 1 ∧
    v.valuation F W.a₄ ≤ 1 ∧ v.valuation F W.a₆ ≤ 1

def ArtinGaloisNs3078 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, IntegralAt v (C • W) ∧ v.valuation F (C • W).Δ = 1

def IsPrimeSpectrumValPrimeSpectrumExistsPred (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, IntegralAt v (C • W) ∧
    v.valuation F (C • W).c₄ = 1 ∧ v.valuation F (C • W).Δ < 1

def condExp (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if ArtinGaloisNs3078 v W then 0 else if IsPrimeSpectrumValPrimeSpectrumExistsPred v W then 1 else 2

def primeSpectrumIdealNormIdealDef_4 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (if ArtinGaloisNs3078 v W then 0 else 1) * logNorm v) / finrank ℚ F

def primeSpectrumFinrankSumDef_2 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (condExp v W : ℝ) * logNorm v) / finrank ℚ F

def IsAbsPrimeSpectrumExistsPred (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ C : WeierstrassCurve.VariableChange F, IntegralAt v (C • W) ∧
    valPrimeSpectrumDef_6 v (C • W).Δ = n}

def primeSpectrumFinrankSumDef (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (IsAbsPrimeSpectrumExistsPred v W : ℝ) * logNorm v) / finrank ℚ F

end Arithmetic2.AbelianHeightsNs152
