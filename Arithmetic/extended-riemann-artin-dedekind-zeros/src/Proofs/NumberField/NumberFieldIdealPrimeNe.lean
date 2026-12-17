module
public import Mathlib

@[expose] public section

open NumberField

namespace aux_sym_9833.Field

variable {L : Type*} [Field L] [NumberField L]

theorem ideal_ne_of_prime_lem_2 {P : ℕ} (hP : P.Prime) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (h_step_56202 : (P : 𝓞 L) ∈ 𝔓) (N : ℕ) :
    ∃ ε : 𝓞 L, ε - 1 ∈ 𝔓 ^ N ∧
      ∀ h_step_53303 : Ideal (𝓞 L), h_step_53303.IsPrime → (P : 𝓞 L) ∈ h_step_53303 → h_step_53303 ≠ 𝔓 → ε ∈ h_step_53303 ^ N := by
  classical
  have hP0 : (P : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne_zero
  have h_step_26873 : Ideal.span {(P : 𝓞 L)} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  let s := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(P : 𝓞 L)})).toFinset
  have h_step_23431 : ∀ Q : Ideal (𝓞 L), Q.IsPrime → (P : 𝓞 L) ∈ Q → Q ∈ s := fun Q hQ hPQ =>
    Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff h_step_26873).mpr
      ⟨hQ, (Ideal.span_singleton_le_iff_mem _).mpr hPQ⟩)
  have h_step_54174 : 𝔓 ∈ s := h_step_23431 𝔓 inferInstance h_step_56202
  obtain ⟨ε, hε⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) id (fun _ => N)
    (fun Q hQ => UniqueFactorizationMonoid.prime_of_normalized_factor Q
      (Multiset.mem_toFinset.mp hQ))
    (fun _ _ _ _ hij => hij) (fun Q => if (Q : Ideal (𝓞 L)) = 𝔓 then 1 else 0)
  refine ⟨ε, by simpa using hε 𝔓 h_step_54174, fun Q hQ hPQ aux_sym_8036 => ?_⟩
  simpa [aux_sym_8036] using hε Q (h_step_23431 Q hQ hPQ)

end aux_sym_9833.Field
