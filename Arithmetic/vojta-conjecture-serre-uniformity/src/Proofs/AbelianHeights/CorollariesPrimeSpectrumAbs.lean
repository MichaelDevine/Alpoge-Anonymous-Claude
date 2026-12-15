module
public import Proofs.AbelianHeights.CorollariesLocalPrimeSpectrumPrimePart2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

theorem prime_spectrum_abs_ne_zero_lem_4 {L : Type} [Field L] [NumberField L] (x : L) :
    {v : HeightOneSpectrum (𝓞 L) | valPrimeSpectrumDef_6 v x ≠ 0}.Finite := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · convert Set.finite_empty
    ext v
    simp [valPrimeSpectrumDef_6]
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) x).union
    (HeightOneSpectrum.Support.finite (𝓞 L) x⁻¹)).subset ?_
  intro v core_arithmetic_eq_lem_15176
  simp only [Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176
  have h1 : v.valuation L x ≠ 1 := by
    intro h
    apply core_arithmetic_eq_lem_15176
    simp [valPrimeSpectrumDef_6, h]
  have h0 : v.valuation L x ≠ 0 := by simpa using hx
  rcases lt_or_gt_of_ne h1 with h | h
  · right
    change 1 < v.valuation L x⁻¹
    rw [map_inv₀]
    exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, h⟩
  · left
    exact h

end Corollaries
