module
public import Proofs.NumberField.NumberFieldPlaceFinrank9

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1866

open NumberField IsDedekindDomain Real

private lemma aux_eq_zero_lem_1383 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    aux_sym_7900 v (0 : F) = 0 := by
  simp [aux_sym_7900]

private lemma place_log_le_of_number_field_lem {F : Type} [Field F] [NumberField F] (x : F) :
    (∑ᶠ w : FinitePlace F, log⁺ (w x)) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w x) :=
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) (posLog_nonneg)
  linarith

theorem aux_lem_7579 (h : numberFieldPlaceDef_12) : numberFieldSumDef_10 := by
  intro F _ _ x
  by_cases hx : x = 0
  · subst hx
    simp only [aux_eq_zero_lem_1383, Int.cast_zero, neg_zero, max_self, zero_mul, finsum_zero]
    exact Height.zero_le_logHeight₁ _
  · calc (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(aux_sym_7900 v x : ℝ)) * aux_sym_4393 v)
        = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
            log⁺ (FinitePlace.equivHeightOneSpectrum.symm v x) :=
          finsum_congr fun v ↦ (h F v x hx).symm
      _ = ∑ᶠ w : FinitePlace F, log⁺ (w x) :=
          finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w ↦ log⁺ (w x))
      _ ≤ Height.logHeight₁ x := place_log_le_of_number_field_lem x

end aux_sym_5167.AuxNs1866
