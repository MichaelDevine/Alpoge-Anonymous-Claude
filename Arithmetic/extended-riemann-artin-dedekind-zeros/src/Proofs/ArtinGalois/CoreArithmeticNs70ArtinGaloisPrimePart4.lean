module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesPrimeSpectrumIdeal
public import Proofs.ArtinGalois.ArtinGaloisNs600ArtinGaloisPrime

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs70

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem artin_galois_prop_of_prime_spectrum_galois_lem_10 {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] [IsGalois K L] [IsGalois K M] (φ : Gal(L/K) → ℂ)
    (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) (hj : 1 ≤ j) :
    sumPrimeSpectrumDef (L := M) (fun g => φ (AlgEquiv.restrictNormalHom L g)) v j = sumPrimeSpectrumDef φ v j := by
  classical
  obtain ⟨c, hc, h_step_hyp_26934⟩ := ArtinGaloisNs600.artin_galois_lt_of_prime_spectrum_galois_lem (L := L) (M := M) v j
  have hA := ArtinGaloisNs600.artin_galois_prop_of_prime_spectrum_lem_22 (L := M) v j
  have hB := ArtinGaloisNs600.artin_galois_prop_of_prime_spectrum_lem_22 (L := L) v j
  have hmaps : ∀ x ∈ hA.toFinset, ArtinGaloisNs600.primeSpectrumGaloisIdealDef L x ∈ hB.toFinset := fun x hx => by
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact ArtinGaloisNs600.artin_galois_prop_of_prime_spectrum_galois_lem_18 hx
  have hcard : ∀ y ∈ hB.toFinset,
      (hA.toFinset.filter (fun x => ArtinGaloisNs600.primeSpectrumGaloisIdealDef L x = y)).card = c := by
    intro y hy
    rw [Set.Finite.mem_toFinset] at hy
    rw [← h_step_hyp_26934 y hy, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [ArtinGaloisNs600.idealPrimeSpectrumGaloisDef]
  have hsum : ∀ y ∈ hB.toFinset, ∑ x ∈ hA.toFinset with ArtinGaloisNs600.primeSpectrumGaloisIdealDef L x = y,
      φ (AlgEquiv.restrictNormalHom L x.2) = (c : ℂ) * φ y.2 := by
    intro y hy
    rw [Finset.sum_congr rfl (g := fun _ => φ y.2) (fun x hx => by
      rw [← (Finset.mem_filter.1 hx).2]; rfl), Finset.sum_const, hcard y hy, nsmul_eq_mul]
  unfold sumPrimeSpectrumDef
  rw [finsum_mem_eq_finite_toFinset_sum _ hA, finsum_mem_eq_finite_toFinset_sum _ hB,
    Set.ncard_eq_toFinset_card _ hA, Set.ncard_eq_toFinset_card _ hB,
    ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.card_eq_sum_card_fiberwise hmaps,
    Finset.sum_congr rfl hsum, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
    ← Finset.mul_sum, Nat.cast_mul]
  rw [mul_comm (hB.toFinset.card : ℂ)]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hc.ne' : (c : ℂ) ≠ 0)

end ArtinDedekindLSeries.CoreArithmeticNs70
