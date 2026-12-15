module
public import Proofs.AbelianHeights.AbelianHeightsNs152PrimeSpectrumFin

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs152

open NumberField IsDedekindDomain Real

private lemma val_iff_lem_328 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    valPrimeSpectrumDef_6 v (0 : F) = 0 := by
  simp [valPrimeSpectrumDef_6]

private lemma fin_place_log_height_sum_le_lem {F : Type} [Field F] [NumberField F] (x : F) :
    (∑ᶠ w : FinitePlace F, log⁺ (w x)) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w x) :=
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) (posLog_nonneg)
  linarith

theorem prime_spectrum_fin_place_log_height_eq_zero_lem (h : PrimeSpectrumFinPlaceStruct) : PrimeSpectrumLogHeightSumStruct2 := by
  intro F _ _ x
  by_cases hx : x = 0
  · subst hx
    simp only [val_iff_lem_328, Int.cast_zero, neg_zero, max_self, zero_mul, finsum_zero]
    exact Height.zero_le_logHeight₁ _
  · calc (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(valPrimeSpectrumDef_6 v x : ℝ)) * logNorm v)
        = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
            log⁺ (FinitePlace.equivHeightOneSpectrum.symm v x) :=
          finsum_congr fun v ↦ (h F v x hx).symm
      _ = ∑ᶠ w : FinitePlace F, log⁺ (w x) :=
          finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w ↦ log⁺ (w x))
      _ ≤ Height.logHeight₁ x := fin_place_log_height_sum_le_lem x

end Arithmetic2.AbelianHeightsNs152
