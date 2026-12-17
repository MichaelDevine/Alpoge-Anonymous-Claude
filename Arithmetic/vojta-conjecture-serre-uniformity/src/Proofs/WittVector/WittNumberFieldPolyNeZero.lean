import Proofs.NumberField.NumberFieldMatrixFinrank17

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module Polynomial

private lemma AuxNs265.coeff_ne_zero_lem_13 (P : Nat.Primes) {x : AuxNs265 P} (hx : IsUnit x) :
    x.coeff 0 ≠ 0 := by
  have h := (WittVector.constantCoeff : AuxNs265 P →+* _).isUnit_map hx
  rw [WittVector.constantCoeff_apply] at h
  exact h.ne_zero

theorem AuxNs265.ideal_coeff_iff_lem (P : Nat.Primes) (x : AuxNs265 P) :
    x ∈ Ideal.span {((P : ℕ) : AuxNs265 P)} ↔ x.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply,
      WittVector.coeff_p_zero, zero_mul]
  · intro hx
    by_cases h0 : x = 0
    · rw [h0]
      exact dvd_zero _
    obtain ⟨m, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' x h0
    rcases m with - | m
    · rw [pow_zero, one_mul] at hx
      exact absurd hx (AuxNs265.coeff_ne_zero_lem_13 P b.isUnit)
    · rw [pow_succ, mul_comm _ ((P : ℕ) : AuxNs265 P), mul_assoc]
      exact dvd_mul_right _ _

theorem AuxNs265.coeff_iff_lem_14 (P : Nat.Primes) (x : AuxNs265 P) : IsUnit x ↔ x.coeff 0 ≠ 0 :=
  ⟨AuxNs265.coeff_ne_zero_lem_13 P, WittVector.isUnit_of_coeff_zero_ne_zero x⟩

theorem AuxNs265.aux_eq_zero_lem_2079 (P : Nat.Primes) (x : AuxNs265 P) (h : ∀ k : ℕ, ((P : ℕ) : AuxNs265 P) ^ k ∣ x) :
    x = 0 := by
  by_contra h0
  obtain ⟨m, b, hb⟩ := WittVector.exists_eq_pow_p_mul' x h0
  have hp0 : ((P : ℕ) : AuxNs265 P) ≠ 0 := WittVector.p_nonzero _ _
  have hdvd : ((P : ℕ) : AuxNs265 P) ∣ (b : AuxNs265 P) := by
    have := h (m + 1)
    rw [hb, pow_succ] at this
    exact (mul_dvd_mul_iff_left (pow_ne_zero m hp0)).mp this
  exact (WittVector.irreducible (P : ℕ)).not_isUnit (isUnit_of_dvd_unit hdvd b.isUnit)

end aux_sym_5167.aux_sym_10058
