import Mathlib
import Proofs.NumberField.NumberFieldIdealPrime

namespace aux_sym_5167.E.AuxNs377
open NumberField IsDedekindDomain

noncomputable def aux_sym_1855 : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv

theorem iff_of_ideal_lem_37 (I : Ideal (𝓞 ℚ)) (x : 𝓞 ℚ) : aux_sym_1855 x ∈ I.map aux_sym_1855 ↔ x ∈ I := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective aux_sym_1855 aux_sym_1855.surjective).1 h
    exact aux_sym_1855.injective hyx ▸ hy
  · exact Ideal.mem_map_of_mem aux_sym_1855

theorem ideal_eq_lem_7 (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm I = Ideal.absNorm (I.map aux_sym_1855) := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map aux_sym_1855) aux_sym_1855 rfl).toEquiv

theorem ideal_eq_lem_11 (I : Ideal (𝓞 ℚ)) :
    Ideal.span {((Ideal.absNorm I : ℕ) : ℤ)} = I.map aux_sym_1855 := by
  rw [ideal_eq_lem_7]
  exact Int.ideal_span_absNorm_eq_self _

theorem ideal_iff_lem_7 (I : Ideal (𝓞 ℚ)) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ I ↔ ((Ideal.absNorm I : ℕ) : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, ideal_eq_lem_11, ← iff_of_ideal_lem_37, map_intCast, Int.cast_id]

theorem ideal_prime_lem_2 (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  haveI := v.isPrime
  have aux_sym_5952 : (v.asIdeal.map aux_sym_1855).IsPrime := Ideal.map_isPrime_of_equiv aux_sym_1855
  rw [← ideal_eq_lem_11] at aux_sym_5952
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  exact Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime h0).1 aux_sym_5952)

theorem aux_lem_10915 : idealPrimeDef_4 := by
  intro v
  refine ⟨ideal_prime_lem_2 v, fun n _ => ?_⟩
  have h2 : v.valuation ℚ (n : ℚ) = v.intValuation (n : 𝓞 ℚ) := by
    have := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) v (n : 𝓞 ℚ)
    simpa using this
  rw [h2, ← ideal_iff_lem_7, ← HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact ⟨fun h => lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one v _) h, ne_of_lt⟩

theorem aux_lem_19083 : idealDef_58 := by
  intro v w h
  have h1 : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal := h
  have h' : v.asIdeal.map aux_sym_1855 = w.asIdeal.map aux_sym_1855 := by
    rw [← ideal_eq_lem_11, ← ideal_eq_lem_11, h1]
  apply HeightOneSpectrum.ext
  ext x
  rw [← iff_of_ideal_lem_37, h', iff_of_ideal_lem_37]

end aux_sym_5167.E.AuxNs377
