module
public import Proofs.AbelianHeights.CorollariesTorsionPrimeSpectrumAbs
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField

private lemma abelian_heights_prop_of_ideal_prime_lem_8 (q : Ideal (𝓞 ℚ)) [q.IsPrime] :
    Algebra.IsUnramifiedAt ℤ q := by
  have : Algebra.FormallyUnramified ℤ (𝓞 ℚ) := Algebra.FormallyUnramified.of_surjective
    (Algebra.ofId ℤ (𝓞 ℚ)) (fun x => ⟨Rat.ringOfIntegersEquiv x, by
      apply Rat.ringOfIntegersEquiv.injective; simp⟩)
  exact Algebra.FormallyUnramified.comp ℤ (𝓞 ℚ) (Localization.AtPrime q)

theorem prime_spectrum_ideal_lt_of_discr_prime_lem {F : Type} [Field F] [NumberField F] {l : ℕ}
    (hl : l.Prime) (h : (l : ℤ) ∣ discr F) :
    ∃ P : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ P.asIdeal ∧
      1 < P.asIdeal.ramificationIdx (𝓞 ℚ) := by
  have hp : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  have h' := mt (not_dvd_discr_iff_forall_liesOver F (𝓞 F) hp).mpr (not_not.mpr h)
  push Not at h'
  obtain ⟨P, h_step_hyp_1450, hPl, h_val_hyp_196⟩ := h'
  have h_le_hyp_7330 : (l : 𝓞 F) ∈ P := by
    have : (l : ℤ) ∈ P.under ℤ := hPl.over ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.mem_comap] using this
  have coeff_ne_zero_of_val_lem : P ≠ ⊥ := fun hb => by
    rw [hb, Ideal.mem_bot, Nat.cast_eq_zero] at h_le_hyp_7330
    exact hl.ne_zero h_le_hyp_7330
  have he1 : P.ramificationIdx ℤ ≠ 1 := fun he => h_val_hyp_196 (Ideal.ramificationIdx_eq_one_iff.mp he)
  have he : 1 < P.ramificationIdx ℤ := by
    have := Ideal.ramificationIdx_pos P ℤ
    omega
  have : Algebra.IsUnramifiedAt ℤ (P.under (𝓞 ℚ)) := abelian_heights_prop_of_ideal_prime_lem_8 _
  have hq : (P.under (𝓞 ℚ)).ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one _ ℤ
  have ht := Ideal.ramificationIdx_tower (R := ℤ) (P.under (𝓞 ℚ)) P
  rw [hq, one_mul] at ht
  exact ⟨⟨P, h_step_hyp_1450.isPrime, coeff_ne_zero_of_val_lem⟩, h_le_hyp_7330, ht ▸ he⟩

end Corollaries.ConvexMeasureNs62
