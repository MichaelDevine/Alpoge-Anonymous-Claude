module

public import Proofs.Galois.GaloisNumberFieldTrace

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField

private theorem prime_of_number_field_ideal_lem {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (P : Ideal (𝓞 L)) [P.IsPrime] (hP : P ≠ ⊥) :
    Prime (P.under (𝓞 F)) :=
  Ideal.prime_of_isPrime (fun h => hP (Ideal.eq_bot_of_under_eq_bot h)) inferInstance

private theorem le_of_ideal_prime_lem_2 {A : Type} [CommRing A] [IsDedekindDomain A]
    {w K : Ideal A} (hw : Prime w) {j : ℕ} (hK : w ^ j ≤ K) : ∃ s ≤ j, K = w ^ s := by
  obtain ⟨s, hs, hKs⟩ := (dvd_prime_pow hw j).mp (Ideal.dvd_iff_le.mpr hK)
  exact ⟨s, hs, associated_iff_eq.mp hKs⟩

theorem aux_lem_2785 : numberFieldIdealAlgHomDef_4 := by
  intro F L _ _ _ _ _ P _ hP j m hdvd h_step_22107
  set f := algebraMap (𝓞 F) (𝓞 L)
  set w := P.under (𝓞 F) with hw
  obtain ⟨s, hs, hK⟩ := le_of_ideal_prime_lem_2 (prime_of_number_field_ideal_lem P hP)
    (le_sup_right : w ^ j ≤ (P ^ m).comap f ⊔ w ^ j)
  have aux_sym_5060 : (w ^ s).map f ≤ P ^ m := by
    rw [← hK, Ideal.map_sup]
    exact sup_le Ideal.map_comap_le (Ideal.dvd_iff_le.mp hdvd)
  rcases eq_or_lt_of_le hs with h | h
  · subst h
    rw [← hK]
    exact le_sup_left
  · exfalso
    refine h_step_22107 ?_
    have h1 : P ^ m ∣ (w ^ s).map f := Ideal.dvd_iff_le.mpr aux_sym_5060
    have h2 : P ∣ (w ^ (j - s)).map f := by
      rw [Ideal.dvd_iff_le, Ideal.map_pow]
      exact (Ideal.pow_le_self (by omega)).trans Ideal.map_comap_le
    calc P ^ (m + 1) = P ^ m * P := pow_succ _ _
      _ ∣ (w ^ s).map f * (w ^ (j - s)).map f := mul_dvd_mul h1 h2
      _ = (w ^ j).map f := by rw [← Ideal.map_mul, ← pow_add, Nat.add_sub_cancel' hs]

end aux_sym_5167.aux_sym_6953
