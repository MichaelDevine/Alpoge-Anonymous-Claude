module

public import Proofs.ArtinGalois.AbelianHeightsGaloisIdealDiscr

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField

private theorem prime_prop_of_ideal_lem_16 {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (P : Ideal (𝓞 L)) [P.IsPrime] (hP : P ≠ ⊥) :
    Prime (P.under (𝓞 F)) :=
  Ideal.prime_of_isPrime (fun h => hP (Ideal.eq_bot_of_under_eq_bot h)) inferInstance

private theorem core_arithmetic_exists_of_ideal_prime_lem {A : Type} [CommRing A] [IsDedekindDomain A]
    {w K : Ideal A} (hw : Prime w) {j : ℕ} (hK : w ^ j ≤ K) : ∃ s ≤ j, K = w ^ s := by
  obtain ⟨s, hs, hKs⟩ := (dvd_prime_pow hw j).mp (Ideal.dvd_iff_le.mpr hK)
  exact ⟨s, hs, associated_iff_eq.mp hKs⟩

theorem core_arithmetic_eq_lem_2038 : IdealPrimeStruct42 := by
  intro F L _ _ _ _ _ P _ hP j m hdvd h_dvd_hyp_104
  set f := algebraMap (𝓞 F) (𝓞 L)
  set w := P.under (𝓞 F) with hw
  obtain ⟨s, hs, hK⟩ := core_arithmetic_exists_of_ideal_prime_lem (prime_prop_of_ideal_lem_16 P hP)
    (le_sup_right : w ^ j ≤ (P ^ m).comap f ⊔ w ^ j)
  have mvpoly_poly_coeff_eq_lem_106 : (w ^ s).map f ≤ P ^ m := by
    rw [← hK, Ideal.map_sup]
    exact sup_le Ideal.map_comap_le (Ideal.dvd_iff_le.mp hdvd)
  rcases eq_or_lt_of_le hs with h | h
  · subst h
    rw [← hK]
    exact le_sup_left
  · exfalso
    refine h_dvd_hyp_104 ?_
    have h1 : P ^ m ∣ (w ^ s).map f := Ideal.dvd_iff_le.mpr mvpoly_poly_coeff_eq_lem_106
    have h2 : P ∣ (w ^ (j - s)).map f := by
      rw [Ideal.dvd_iff_le, Ideal.map_pow]
      exact (Ideal.pow_le_self (by omega)).trans Ideal.map_comap_le
    calc P ^ (m + 1) = P ^ m * P := pow_succ _ _
      _ ∣ (w ^ s).map f * (w ^ (j - s)).map f := mul_dvd_mul h1 h2
      _ = (w ^ j).map f := by rw [← Ideal.map_mul, ← pow_add, Nat.add_sub_cancel' hs]

end Arithmetic2.AbelianHeights
