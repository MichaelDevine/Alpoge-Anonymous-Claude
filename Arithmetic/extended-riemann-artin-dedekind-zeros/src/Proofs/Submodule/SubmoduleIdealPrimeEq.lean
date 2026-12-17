module
public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs2852

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem norm_eq_of_ideal_card_lem_2 [IsDedekindDomain O] (ω : Module.Basis D ℤ O) (P : Nat.Primes)
    (𝔓 : Ideal O) [𝔓.IsPrime] (f : ℕ) (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f) (a : O) (aux_sym_4153 : a ∈ 𝔓)
    (aux_sym_2090 : a ∉ 𝔓 ^ 2) (ha : ∀ h_step_53303 : Ideal O, h_step_53303.IsPrime → ((P : ℕ) : O) ∈ h_step_53303 → h_step_53303 ≠ 𝔓 → a ∉ h_step_53303) :
    padicValInt P (Algebra.norm ℤ a) = f := by
  classical
  haveI : Module.Free ℤ O := Module.Free.of_basis ω
  haveI : Module.Finite ℤ O := Module.Finite.of_basis ω
  haveI : Infinite O := Module.Free.infinite ℤ O
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact aux_sym_2090 (Ideal.zero_mem _)
  have h_step_28128 : Ideal.absNorm 𝔓 = (P : ℕ) ^ f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact hcard
  have h_step_15046 : ((P : ℕ) : O) ∈ 𝔓 := by
    have h := Ideal.absNorm_mem 𝔓
    rw [h_step_28128, Nat.cast_pow] at h
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance f h
  have hle : Ideal.span {a} ≤ 𝔓 := (Ideal.span_singleton_le_iff_mem _).2 aux_sym_4153
  obtain ⟨J, aux_sym_5952⟩ := Ideal.dvd_iff_le.2 hle
  have haJ : a ∈ 𝔓 * J := by
    rw [← aux_sym_5952]
    exact Ideal.mem_span_singleton_self a
  have h_step_35628 : J ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.mem_bot] at haJ
    exact ha0 haJ
  have hcop : J ⊔ Ideal.span {((P : ℕ) : O)} = ⊤ := by
    by_contra aux_sym_8036
    obtain ⟨Q, hQ, h_step_12739⟩ := Ideal.exists_le_maximal _ aux_sym_8036
    have h_step_23533 : J ≤ Q := le_trans le_sup_left h_step_12739
    have hPQ : ((P : ℕ) : O) ∈ Q :=
      h_step_12739 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    by_cases h_step_44955 : Q = 𝔓
    · apply aux_sym_2090
      have h1 : 𝔓 * J ≤ 𝔓 * 𝔓 := Ideal.mul_mono_right (h_step_44955 ▸ h_step_23533)
      rw [pow_two]
      exact h1 haJ
    · have h_step_36030 : a ∈ J := by
        rw [mul_comm] at haJ
        exact Ideal.mul_le_left haJ
      exact ha Q hQ.isPrime hPQ h_step_44955 (h_step_23533 h_step_36030)
  have h_step_22107 : ¬ (P : ℕ) ∣ Ideal.absNorm J := by
    intro hdvd
    have hfin : Finite (O ⧸ J) :=
      (Ideal.absNorm_ne_zero_iff J).1 (fun h => h_step_35628 (Ideal.absNorm_eq_zero_iff.1 h))
    letI : Fintype (O ⧸ J) := Fintype.ofFinite _
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at hdvd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card (P : ℕ) hdvd
    have hpx : (P : ℕ) • x = 0 := by
      rw [← hx]
      exact addOrderOf_nsmul_eq_zero x
    obtain ⟨x0, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_nsmul, Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul] at hpx
    have h1 : (1 : O) ∈ J ⊔ Ideal.span {((P : ℕ) : O)} := by
      rw [hcop]
      exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h1
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have hx0 : x0 ∈ J := by
      have e : x0 = y * x0 + c * (((P : ℕ) : O) * x0) := by
        calc x0 = (y + c * ((P : ℕ) : O)) * x0 := by rw [hyz, one_mul]
          _ = y * x0 + c * (((P : ℕ) : O) * x0) := by ring
      rw [e]
      exact J.add_mem (J.mul_mem_right _ hy) (J.mul_mem_left _ hpx)
    rw [(Ideal.Quotient.eq_zero_iff_mem).2 hx0, addOrderOf_zero] at hx
    exact P.2.one_lt.ne hx
  have hN : (Algebra.norm ℤ a).natAbs = (P : ℕ) ^ f * Ideal.absNorm J := by
    rw [← Ideal.absNorm_span_singleton, aux_sym_5952, map_mul, h_step_28128]
  have h_step_9750 : Ideal.absNorm J ≠ 0 := fun h => h_step_35628 (Ideal.absNorm_eq_zero_iff.1 h)
  unfold padicValInt
  rw [hN, padicValNat.mul (pow_ne_zero _ P.2.ne_zero) h_step_9750, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd h_step_22107, add_zero]

end aux_sym_9833.Field.AuxNs2852
