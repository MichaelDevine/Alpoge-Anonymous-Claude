import Proofs.WittSubspace.AllDegreesFormLinIndepEq

noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module Polynomial

private lemma WittSubspaceNs46.coeff_ne_zero_of_prime_lem_2 (P : Nat.Primes) {x : WittSubspaceNs46 P} (hx : IsUnit x) :
    x.coeff 0 ≠ 0 := by
  have h := (WittVector.constantCoeff : WittSubspaceNs46 P →+* _).isUnit_map hx
  rw [WittVector.constantCoeff_apply] at h
  exact h.ne_zero

theorem WittSubspaceNs46.ideal_coeff_iff_of_prime_lem (P : Nat.Primes) (x : WittSubspaceNs46 P) :
    x ∈ Ideal.span {((P : ℕ) : WittSubspaceNs46 P)} ↔ x.coeff 0 = 0 := by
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
      exact absurd hx (WittSubspaceNs46.coeff_ne_zero_of_prime_lem_2 P b.isUnit)
    · rw [pow_succ, mul_comm _ ((P : ℕ) : WittSubspaceNs46 P), mul_assoc]
      exact dvd_mul_right _ _

theorem WittSubspaceNs46.witt_prime_coeff_iff_lem (P : Nat.Primes) (x : WittSubspaceNs46 P) : IsUnit x ↔ x.coeff 0 ≠ 0 :=
  ⟨WittSubspaceNs46.coeff_ne_zero_of_prime_lem_2 P, WittVector.isUnit_of_coeff_zero_ne_zero x⟩

theorem WittSubspaceNs46.witt_subspace_eq_zero_of_prime_lem_8 (P : Nat.Primes) (x : WittSubspaceNs46 P) (h : ∀ k : ℕ, ((P : ℕ) : WittSubspaceNs46 P) ^ k ∣ x) :
    x = 0 := by
  by_contra h0
  obtain ⟨m, b, hb⟩ := WittVector.exists_eq_pow_p_mul' x h0
  have hp0 : ((P : ℕ) : WittSubspaceNs46 P) ≠ 0 := WittVector.p_nonzero _ _
  have hdvd : ((P : ℕ) : WittSubspaceNs46 P) ∣ (b : WittSubspaceNs46 P) := by
    have := h (m + 1)
    rw [hb, pow_succ] at this
    exact (mul_dvd_mul_iff_left (pow_ne_zero m hp0)).mp this
  exact (WittVector.irreducible (P : ℕ)).not_isUnit (isUnit_of_dvd_unit hdvd b.isUnit)

end Arithmetic2.AllDegreesForm
