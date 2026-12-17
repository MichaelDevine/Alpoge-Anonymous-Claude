import Proofs.NumberField.NumberFieldMatrixFinrank17

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

omit [NumberField 𝔽] in
theorem eq_of_poly_ideal_lem_3 (P : Nat.Primes) (φ ψ : 𝓞 𝔽 →+* aux_sym_7243 P) (J : Ideal (𝓞 𝔽)) (θ : 𝓞 𝔽)
    (aux_sym_5952 : Ideal.span {((P : ℕ) : 𝓞 𝔽)} = RingHom.ker ψ * J) (hθ : θ ∈ J) (h_step_36832 : ψ θ ≠ 0)
    (hgen : ∀ x, ∃ q : ℤ[X], ψ x = ψ (aeval θ q)) (h : φ θ = ψ θ) : φ = ψ := by
  have hP : φ ((P : ℕ) : 𝓞 𝔽) = 0 := by
    rw [map_natCast]
    exact CharP.cast_eq_zero (aux_sym_7243 P) (P : ℕ)
  have hprime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have h_step_26873 : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ RingHom.ker φ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (RingHom.mem_ker).2 hP
  rw [aux_sym_5952, hprime.mul_le] at h_step_26873
  have hle : RingHom.ker ψ ≤ RingHom.ker φ := by
    rcases h_step_26873 with h1 | h2
    · exact h1
    · exact absurd (h ▸ (RingHom.mem_ker).1 (h2 hθ)).symm (Ne.symm h_step_36832)
  have hcomm : ∀ q : ℤ[X], φ (aeval θ q) = ψ (aeval θ q) := by
    intro q
    rw [show φ (aeval θ q) = φ.toIntAlgHom (aeval θ q) from rfl,
      ← aeval_algHom_apply, show ψ (aeval θ q) = ψ.toIntAlgHom (aeval θ q) from rfl,
      ← aeval_algHom_apply]
    exact congrArg (fun t => aeval t q) h
  ext x
  obtain ⟨q, hq⟩ := hgen x
  have hmem : x - aeval θ q ∈ RingHom.ker φ := hle ((RingHom.mem_ker).2 (by rw [map_sub, hq, sub_self]))
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
  rw [hmem, hcomm, hq]

end aux_sym_5167.aux_sym_10058
