import Proofs.MatrixLinear.AllDegreesFormIdealNormIdeal

noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

omit [NumberField 𝔽] in
private lemma witt_subspace_eq_zero_of_prime_lem_6 (P : Nat.Primes) (τ : 𝓞 𝔽 →+* WittSubspaceNs46 P) (a : 𝓞 𝔽)
    (h : ¬ IsUnit (τ a)) : Pair.tensor_liouville_le_lem_2 ⟨P, τ⟩ a = 0 := by
  by_contra h'
  exact h (WittVector.isUnit_of_coeff_zero_ne_zero (τ a) (by simpa [Pair.tensor_liouville_le_lem_2] using h'))

theorem padic_val_card_le_of_prime_lem_2 (prime : PrimeCoeffStruct2) (P : Nat.Primes) (a : 𝓞 𝔽) (s : Finset (𝓞 𝔽 →+* WittSubspaceNs46 P))
    (ha : a ≠ 0) (hs : ∀ τ ∈ s, ¬ IsUnit (τ a)) : s.card ≤ padicValInt P (Algebra.norm ℤ a) := by
  classical
  let ψ : (𝓞 𝔽 →+* WittSubspaceNs46 P) → (𝓞 𝔽 →+* PrimeZmodPrimeStruct P) := fun τ => Pair.tensor_liouville_le_lem_2 ⟨P, τ⟩
  have hinj : Set.InjOn ψ s := fun τ _ τ' _ h => (prime 𝔽 P).2 τ τ' fun x => by
    simpa [ψ, Pair.tensor_liouville_le_lem_2] using congrArg (fun f => f x) h
  let K := s.image fun τ => RingHom.ker (ψ τ)
  have hmem : ∀ 𝔭 ∈ K, a ∈ 𝔭 ∧ Prime 𝔭 := by
    intro 𝔭 h_step_hyp_14842
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 h_step_hyp_14842
    have h_mem_hyp_1332 : a ∈ RingHom.ker (ψ τ) := RingHom.mem_ker.2 (witt_subspace_eq_zero_of_prime_lem_6 P τ a (hs τ hτ))
    refine ⟨h_mem_hyp_1332, Ideal.prime_of_isPrime ?_ (RingHom.ker_isPrime _)⟩
    intro hbot
    rw [hbot, Ideal.mem_bot] at h_mem_hyp_1332
    exact ha h_mem_hyp_1332
  have hcard : s.card = ∑ 𝔭 ∈ K, (s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).card :=
    Finset.card_eq_sum_card_image _ s
  have log_height_le_lem_26 : ∀ 𝔭 ∈ K, (P : ℕ) ^ (s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).card ∣ Ideal.absNorm 𝔭 := by
    intro 𝔭 _
    have h := ideal_norm_ideal_dvd_of_prime_lem_2 P 𝔭 ((s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).image ψ) (by
      intro φ hφ
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hφ
      exact (Finset.mem_filter.1 hτ).2)
    rwa [Finset.card_image_of_injOn (hinj.mono fun τ hτ => (Finset.mem_filter.1 hτ).1)] at h
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ 𝔭 ∈ K, 𝔭 ∣ Ideal.span {a} :=
    Finset.prod_primes_dvd _ (fun 𝔭 h => (hmem 𝔭 h).2)
      fun 𝔭 h => Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (hmem 𝔭 h).1)
  have hnorm : (P : ℕ) ^ s.card ∣ (Algebra.norm ℤ a).natAbs := by
    rw [hcard, ← Finset.prod_pow_eq_pow_sum, ← Ideal.absNorm_span_singleton]
    refine (Finset.prod_dvd_prod_of_dvd _ _ log_height_le_lem_26).trans ?_
    rw [← map_prod]
    exact map_dvd Ideal.absNorm mvpoly_poly_tot_deg_le_lem_206
  have coeff_ne_zero_of_val_lem : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  exact ((padicValInt_dvd_iff s.card _).1 (Int.natCast_dvd.2 (by simpa using hnorm))).resolve_left coeff_ne_zero_of_val_lem

end Arithmetic2.AllDegreesForm
