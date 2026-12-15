module
public import Proofs.AbelianHeights.AbcStatementNaturalRadical

@[expose] public section

namespace WittSubspaceNs102

open NumberField IsDedekindDomain Real Module AbcStatement

variable {F : Type} [Field F] [NumberField F]

noncomputable def valPrimeSpectrumDef_6 (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ :=
  -WithZero.log (v.valuation F x)

noncomputable def idealNormIdealDiscrDef (S : Set (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def primeSpectrumDef_66 (n : ℕ) (j : F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ (valPrimeSpectrumDef_6 v j = 1 ∨ valPrimeSpectrumDef_6 v j = 2 ∨ valPrimeSpectrumDef_6 v (j - 1728) = 1)}

def primeSpectrumDef_38 (n M : ℕ) (j : F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ 0 < -valPrimeSpectrumDef_6 v j ∧ -valPrimeSpectrumDef_6 v j < M}

def IsFinPlaceLogHeightDiscrNeZeroPred (F : Type) [Field F] [NumberField F] (κ c : ℝ) : Prop :=
  ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ κ * logarithmicRadical x + c

end WittSubspaceNs102
