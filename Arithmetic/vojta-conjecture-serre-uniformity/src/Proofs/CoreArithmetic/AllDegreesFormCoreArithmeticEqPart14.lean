import Proofs.WittSubspace.AllDegreesFormLinIndepEq

noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

omit [NumberField 𝔽] in
theorem core_arithmetic_eq_of_ideal_prime_lem (P : Nat.Primes) (φ ψ : 𝓞 𝔽 →+* PrimeZmodPrimeStruct P) (J : Ideal (𝓞 𝔽)) (θ : 𝓞 𝔽)
    (matrix_eq_zero_lem_168 : Ideal.span {((P : ℕ) : 𝓞 𝔽)} = RingHom.ker ψ * J) (hθ : θ ∈ J) (h_ne_zero_hyp_1322 : ψ θ ≠ 0)
    (hgen : ∀ x, ∃ q : ℤ[X], ψ x = ψ (aeval θ q)) (h : φ θ = ψ θ) : φ = ψ := by
  have hP : φ ((P : ℕ) : 𝓞 𝔽) = 0 := by
    rw [map_natCast]
    exact CharP.cast_eq_zero (PrimeZmodPrimeStruct P) (P : ℕ)
  have hprime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have h_mem_hyp_2074 : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ RingHom.ker φ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (RingHom.mem_ker).2 hP
  rw [matrix_eq_zero_lem_168, hprime.mul_le] at h_mem_hyp_2074
  have hle : RingHom.ker ψ ≤ RingHom.ker φ := by
    rcases h_mem_hyp_2074 with h1 | h2
    · exact h1
    · exact absurd (h ▸ (RingHom.mem_ker).1 (h2 hθ)).symm (Ne.symm h_ne_zero_hyp_1322)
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

end Arithmetic2.AllDegreesForm
