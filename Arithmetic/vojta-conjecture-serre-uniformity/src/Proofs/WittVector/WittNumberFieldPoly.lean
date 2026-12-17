import Proofs.WittVector.WittNumberFieldPolyNeZero

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

omit [NumberField 𝔽] in
theorem ring_hom_lem_9 (P : Nat.Primes) (τ : 𝓞 𝔽 →+* AuxNs265 P) :
    ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.aux_sym_81 ⟨P, τ⟩) ^ 2 := by
  intro hP
  have aux_sym_5060 : (RingHom.ker (Pair.aux_sym_81 ⟨P, τ⟩)).map τ ≤ Ideal.span {((P : ℕ) : AuxNs265 P)} := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, AuxNs265.ideal_coeff_iff_lem]
    exact RingHom.mem_ker.mp hx
  have hsq : τ ((P : ℕ) : 𝓞 𝔽) ∈ Ideal.span {((P : ℕ) : AuxNs265 P)} ^ 2 := by
    have h := Ideal.mem_map_of_mem τ hP
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono aux_sym_5060 2 h
  rw [map_natCast, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hsq
  obtain ⟨w, hw⟩ := hsq
  have hz : ((P : ℕ) : AuxNs265 P).coeff 0 = 0 :=
    (AuxNs265.ideal_coeff_iff_lem P _).mp (Ideal.mem_span_singleton_self _)
  have aux_sym_8036 : ((P : ℕ) : AuxNs265 P) ≠ 0 :=
    WittVector.p_nonzero (P : ℕ) _
  have aux_sym_3753 : ((P : ℕ) : AuxNs265 P) * w = 1 := by
    refine (mul_left_cancel₀ aux_sym_8036 ?_).symm
    rw [mul_one, ← mul_assoc, ← sq]
    exact hw
  exact (AuxNs265.coeff_iff_lem_14 P _).mp (IsUnit.of_mul_eq_one _ aux_sym_3753) hz

end aux_sym_5167.aux_sym_10058
