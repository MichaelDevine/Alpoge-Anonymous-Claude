module
public import Mathlib

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.MatrixLinearNs1110

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem padic_val_eq_of_ideal_prime_lem_2 [IsDedekindDomain O] (ω : Module.Basis D ℤ O) (P : Nat.Primes)
    (𝔓 : Ideal O) [𝔓.IsPrime] (f : ℕ) (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f) (a : O) (polynomial_rings_lt_lem_106 : a ∈ 𝔓)
    (matrix_linear_eq_lem_2406 : a ∉ 𝔓 ^ 2) (ha : ∀ h_ideal_hyp_140 : Ideal O, h_ideal_hyp_140.IsPrime → ((P : ℕ) : O) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ 𝔓 → a ∉ h_ideal_hyp_140) :
    padicValInt P (Algebra.norm ℤ a) = f := by
  classical
  haveI : Module.Free ℤ O := Module.Free.of_basis ω
  haveI : Module.Finite ℤ O := Module.Finite.of_basis ω
  haveI : Infinite O := Module.Free.infinite ℤ O
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact matrix_linear_eq_lem_2406 (Ideal.zero_mem _)
  have h_ideal_norm_ideal_hyp_6 : Ideal.absNorm 𝔓 = (P : ℕ) ^ f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact hcard
  have h_mem_hyp_1222 : ((P : ℕ) : O) ∈ 𝔓 := by
    have h := Ideal.absNorm_mem 𝔓
    rw [h_ideal_norm_ideal_hyp_6, Nat.cast_pow] at h
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance f h
  have hle : Ideal.span {a} ≤ 𝔓 := (Ideal.span_singleton_le_iff_mem _).2 polynomial_rings_lt_lem_106
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := Ideal.dvd_iff_le.2 hle
  have haJ : a ∈ 𝔓 * J := by
    rw [← matrix_eq_zero_lem_168]
    exact Ideal.mem_span_singleton_self a
  have h_lt_hyp_1466 : J ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.mem_bot] at haJ
    exact ha0 haJ
  have hcop : J ⊔ Ideal.span {((P : ℕ) : O)} = ⊤ := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨Q, hQ, h_mem_hyp_1032⟩ := Ideal.exists_le_maximal _ coeff_ne_zero_of_val_lem
    have h_le_hyp_6572 : J ≤ Q := le_trans le_sup_left h_mem_hyp_1032
    have hPQ : ((P : ℕ) : O) ∈ Q :=
      h_mem_hyp_1032 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    by_cases h_step_hyp_50770 : Q = 𝔓
    · apply matrix_linear_eq_lem_2406
      have h1 : 𝔓 * J ≤ 𝔓 * 𝔓 := Ideal.mul_mono_right (h_step_hyp_50770 ▸ h_le_hyp_6572)
      rw [pow_two]
      exact h1 haJ
    · have h_mem_hyp_2776 : a ∈ J := by
        rw [mul_comm] at haJ
        exact Ideal.mul_le_left haJ
      exact ha Q hQ.isPrime hPQ h_step_hyp_50770 (h_le_hyp_6572 h_mem_hyp_2776)
  have h_dvd_hyp_104 : ¬ (P : ℕ) ∣ Ideal.absNorm J := by
    intro hdvd
    have hfin : Finite (O ⧸ J) :=
      (Ideal.absNorm_ne_zero_iff J).1 (fun h => h_lt_hyp_1466 (Ideal.absNorm_eq_zero_iff.1 h))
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
    rw [← Ideal.absNorm_span_singleton, matrix_eq_zero_lem_168, map_mul, h_ideal_norm_ideal_hyp_6]
  have h_ideal_ne_zero_hyp : Ideal.absNorm J ≠ 0 := fun h => h_lt_hyp_1466 (Ideal.absNorm_eq_zero_iff.1 h)
  unfold padicValInt
  rw [hN, padicValNat.mul (pow_ne_zero _ P.2.ne_zero) h_ideal_ne_zero_hyp, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd h_dvd_hyp_104, add_zero]

end AnalyticZeroFree.Field.MatrixLinearNs1110
