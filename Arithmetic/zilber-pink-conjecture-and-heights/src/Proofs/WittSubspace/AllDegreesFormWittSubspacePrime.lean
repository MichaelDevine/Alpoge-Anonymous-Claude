import Proofs.WittSubspace.AllDegreesFormCoeffNeZero

noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

omit [NumberField 𝔽] in
theorem witt_subspace_prop_of_prime_lem_30 (P : Nat.Primes) (τ : 𝓞 𝔽 →+* WittSubspaceNs46 P) :
    ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.tensor_liouville_le_lem_2 ⟨P, τ⟩) ^ 2 := by
  intro hP
  have mvpoly_poly_coeff_eq_lem_106 : (RingHom.ker (Pair.tensor_liouville_le_lem_2 ⟨P, τ⟩)).map τ ≤ Ideal.span {((P : ℕ) : WittSubspaceNs46 P)} := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, WittSubspaceNs46.ideal_coeff_iff_of_prime_lem]
    exact RingHom.mem_ker.mp hx
  have hsq : τ ((P : ℕ) : 𝓞 𝔽) ∈ Ideal.span {((P : ℕ) : WittSubspaceNs46 P)} ^ 2 := by
    have h := Ideal.mem_map_of_mem τ hP
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono mvpoly_poly_coeff_eq_lem_106 2 h
  rw [map_natCast, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hsq
  obtain ⟨w, hw⟩ := hsq
  have hz : ((P : ℕ) : WittSubspaceNs46 P).coeff 0 = 0 :=
    (WittSubspaceNs46.ideal_coeff_iff_of_prime_lem P _).mp (Ideal.mem_span_singleton_self _)
  have coeff_ne_zero_of_val_lem : ((P : ℕ) : WittSubspaceNs46 P) ≠ 0 :=
    WittVector.p_nonzero (P : ℕ) _
  have matrix_linear_le_lem_796 : ((P : ℕ) : WittSubspaceNs46 P) * w = 1 := by
    refine (mul_left_cancel₀ coeff_ne_zero_of_val_lem ?_).symm
    rw [mul_one, ← mul_assoc, ← sq]
    exact hw
  exact (WittSubspaceNs46.witt_prime_coeff_iff_lem P _).mp (IsUnit.of_mul_eq_one _ matrix_linear_le_lem_796) hz

end Arithmetic2.AllDegreesForm
