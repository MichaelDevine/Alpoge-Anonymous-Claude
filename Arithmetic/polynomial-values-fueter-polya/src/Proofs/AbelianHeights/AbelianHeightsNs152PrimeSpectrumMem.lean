module
public import Proofs.AbelianHeights.AbelianHeightsNs152PrimeSpectrumFin
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs152

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

private lemma prime_spectrum_mem_lem {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : valPrimeSpectrumDef_6 v x ≠ 0) :
    v ∈ HeightOneSpectrum.Support (𝓞 F) x ∪ HeightOneSpectrum.Support (𝓞 F) x⁻¹ := by
  have h1 : v.valuation F x ≠ 1 := by
    intro h1
    exact h (by simp [valPrimeSpectrumDef_6, h1])
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  simp only [HeightOneSpectrum.Support, Set.mem_union, Set.mem_ofPred_eq, map_inv₀]
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · exact Or.inr (one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, hlt⟩)
  · exact Or.inl hgt

theorem prime_spectrum_eq_lem_6 : PrimeSpectrumAbsStruct6 := by
  intro F _ _ x hx
  exact ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset
    fun _ core_arithmetic_eq_lem_15176 => prime_spectrum_mem_lem hx core_arithmetic_eq_lem_15176

end Arithmetic2.AbelianHeightsNs152
