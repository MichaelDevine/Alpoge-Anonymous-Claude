module
public import Proofs.Weierstrass.WeierstrassNumberFieldValuation3

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField WeierstrassCurve Module

private theorem finrank_ideal_eq_lem {F : Type} [Field F] [NumberField F] (p : ℕ) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 F)) p, Algebra.norm_algebraMap,
    RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]

private theorem finrank_ideal_of_number_field_lem_3 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime) (h_step_40064 : (p : 𝓞 F) ∈ v.asIdeal) :
    ¬ v.asIdeal ^ (finrank ℚ F + 1) ∣ Ideal.span {(p : 𝓞 F)} := by
  intro hdvd
  have h1 : Ideal.absNorm v.asIdeal ∣ p ^ finrank ℚ F := by
    rw [← finrank_ideal_eq_lem]
    exact map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr h_step_40064)
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp h1
  have aux_sym_6142 : k ≠ 0 := by
    rintro rfl
    exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa using hk))
  have h2 := map_dvd Ideal.absNorm hdvd
  rw [map_pow, finrank_ideal_eq_lem, hk, ← pow_mul, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h2
  have : finrank ℚ F + 1 ≤ k * (finrank ℚ F + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero aux_sym_6142)
  omega

theorem finrank_le_of_number_field_prime_lem {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime) (h_step_40064 : (p : 𝓞 F) ∈ v.asIdeal) :
    1 ≤ aux_sym_7900 v (p : F) ∧ aux_sym_7900 v (p : F) ≤ finrank ℚ F := by
  have hp0 : (p : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have aux_sym_1515 : v.valuation F (p : F) = v.intValuation (p : 𝓞 F) := by
    rw [← v.valuation_of_algebraMap (K := F)]
    simp
  have aux_sym_8036 : v.intValuation (p : 𝓞 F) ≠ 0 := v.intValuation_ne_zero _ hp0
  have ha : WithZero.exp (WithZero.log (v.intValuation (p : 𝓞 F))) = v.intValuation (p : 𝓞 F) :=
    WithZero.exp_log aux_sym_8036
  have h_step_26621 : aux_sym_7900 v (p : F) = -WithZero.log (v.intValuation (p : 𝓞 F)) := by
    rw [aux_sym_7900, aux_sym_1515]
  rw [h_step_26621]
  have hle : WithZero.log (v.intValuation (p : 𝓞 F)) ≤ -1 := by
    have h := (v.intValuation_le_pow_iff_mem (p : 𝓞 F) 1).mpr (by simpa using h_step_40064)
    rw [← ha, Nat.cast_one, WithZero.exp_le_exp] at h
    exact h
  have aux_sym_1561 : -(finrank ℚ F : ℤ) ≤ WithZero.log (v.intValuation (p : 𝓞 F)) := by
    by_contra hlt
    refine finrank_ideal_of_number_field_lem_3 v hp h_step_40064 ((v.intValuation_le_pow_iff_dvd _ _).mp ?_)
    rw [← ha, WithZero.exp_le_exp]
    push_cast
    omega
  constructor <;> omega

end AuxNs3019
