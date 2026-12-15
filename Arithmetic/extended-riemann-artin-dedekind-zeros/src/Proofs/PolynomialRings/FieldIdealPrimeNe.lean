module
public import Mathlib

@[expose] public section

open NumberField

namespace AnalyticZeroFree.Field

variable {L : Type*} [Field L] [NumberField L]

theorem ideal_prime_ne_lem_24 {P : ℕ} (hP : P.Prime) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (h_step_hyp_63464 : (P : 𝓞 L) ∈ 𝔓) (N : ℕ) :
    ∃ ε : 𝓞 L, ε - 1 ∈ 𝔓 ^ N ∧
      ∀ h_ideal_hyp_140 : Ideal (𝓞 L), h_ideal_hyp_140.IsPrime → (P : 𝓞 L) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ 𝔓 → ε ∈ h_ideal_hyp_140 ^ N := by
  classical
  have hP0 : (P : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne_zero
  have h_mem_hyp_2074 : Ideal.span {(P : 𝓞 L)} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  let s := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(P : 𝓞 L)})).toFinset
  have h_step_hyp_26496 : ∀ Q : Ideal (𝓞 L), Q.IsPrime → (P : 𝓞 L) ∈ Q → Q ∈ s := fun Q hQ hPQ =>
    Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff h_mem_hyp_2074).mpr
      ⟨hQ, (Ideal.span_singleton_le_iff_mem _).mpr hPQ⟩)
  have h_mem_hyp_4200 : 𝔓 ∈ s := h_step_hyp_26496 𝔓 inferInstance h_step_hyp_63464
  obtain ⟨ε, hε⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) id (fun _ => N)
    (fun Q hQ => UniqueFactorizationMonoid.prime_of_normalized_factor Q
      (Multiset.mem_toFinset.mp hQ))
    (fun _ _ _ _ hij => hij) (fun Q => if (Q : Ideal (𝓞 L)) = 𝔓 then 1 else 0)
  refine ⟨ε, by simpa using hε 𝔓 h_mem_hyp_4200, fun Q hQ hPQ coeff_ne_zero_of_val_lem => ?_⟩
  simpa [coeff_ne_zero_of_val_lem] using hε Q (h_step_hyp_26496 Q hQ hPQ)

end AnalyticZeroFree.Field
