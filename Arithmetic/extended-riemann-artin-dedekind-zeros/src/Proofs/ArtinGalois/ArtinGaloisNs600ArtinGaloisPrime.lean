module

public import Proofs.ArtinGalois.ArtinGaloisNs600IdealCardMem
public import Proofs.ArtinGalois.ArtinGaloisNs600ArtinGaloisPrimePart2
public import Proofs.ArtinGalois.ArtinGaloisNs600ArtinGaloisEq

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs70.ArtinGaloisNs600

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

open scoped Pointwise

theorem artin_galois_prop_of_prime_spectrum_lem_22 (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (IsPrimeSpectrumIdealPrimeMemPred (L := L) v j).Finite := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  refine ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).prod Set.finite_univ).subset ?_
  rintro ⟨P, g⟩ ⟨h1, h2, -⟩
  exact ⟨⟨h1, ⟨h2.symm⟩⟩, Set.mem_univ _⟩

theorem artin_galois_finite_of_prime_spectrum_galois_lem [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (y : Ideal (𝓞 L) × Gal(L/K)) : (idealPrimeSpectrumGaloisDef M v j y).Finite :=
  (artin_galois_prop_of_prime_spectrum_lem_22 (L := M) v j).subset fun _ hx => hx.1

theorem artin_galois_prop_of_prime_spectrum_galois_lem [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    {y : Ideal (𝓞 L) × Gal(L/K)} (hy : y ∈ IsPrimeSpectrumIdealPrimeMemPred (L := L) v j) :
    (idealPrimeSpectrumGaloisDef M v j y).Nonempty := by
  obtain ⟨P, h⟩ := y
  obtain ⟨hP, h_step_hyp_25710, hh⟩ := hy
  have hinj : Function.Injective (algebraMap (𝓞 L) (𝓞 M)) :=
    FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 M)
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 M) P
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have h_ideal_prime_le_hyp_4 : Q.comap (algebraMap (𝓞 L) (𝓞 M)) = P := hQP
  have h_eq_hyp_7032 : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = v.asIdeal := by
    rw [IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 L) (𝓞 M), ← Ideal.comap_comap, h_ideal_prime_le_hyp_4, h_step_hyp_25710]
  obtain ⟨g, hg, h_ne_zero_hyp_186⟩ := ideal_card_mem_of_prime_spectrum_galois_lem (L := L) v j Q h_eq_hyp_7032 h (by rw [h_ideal_prime_le_hyp_4]; exact hh)
  exact ⟨(Q, g), ⟨hQ, h_eq_hyp_7032, h_ne_zero_hyp_186⟩, Prod.ext h_ideal_prime_le_hyp_4 hg⟩

theorem artin_galois_lt_of_prime_spectrum_galois_lem [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K))
    (j : ℕ) : ∃ c : ℕ, 0 < c ∧ ∀ y ∈ IsPrimeSpectrumIdealPrimeMemPred (L := L) v j, (idealPrimeSpectrumGaloisDef M v j y).ncard = c := by
  have hpos : ∀ y ∈ IsPrimeSpectrumIdealPrimeMemPred (L := L) v j, 0 < (idealPrimeSpectrumGaloisDef M v j y).ncard := fun y hy =>
    (Set.ncard_pos (artin_galois_finite_of_prime_spectrum_galois_lem v j y)).2 (artin_galois_prop_of_prime_spectrum_galois_lem v j hy)
  by_cases coeff_ne_zero_of_val_lem : (IsPrimeSpectrumIdealPrimeMemPred (L := L) v j).Nonempty
  swap
  · exact ⟨1, one_pos, fun y hy => (coeff_ne_zero_of_val_lem ⟨y, hy⟩).elim⟩
  obtain ⟨y₀, hy₀⟩ := coeff_ne_zero_of_val_lem
  refine ⟨(idealPrimeSpectrumGaloisDef M v j y₀).ncard, hpos y₀ hy₀, fun y hy => ?_⟩
  have h_eq_hyp_5534 : y₀.1.under (𝓞 K) = y.1.under (𝓞 K) := hy₀.2.1.trans hy.2.1.symm
  have : y₀.1.IsPrime := hy₀.1
  have : y.1.IsPrime := hy.1
  obtain ⟨γ, hγ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K) y₀.1 y.1 h_eq_hyp_5534
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M γ
  have hc := ncard_eq_of_prime_spectrum_galois_lem (M := M) v j y₀ τ
  have hy' : (tensor_liouville_le_lem_2 L τ • y₀.1, tensor_liouville_le_lem_2 L τ * y₀.2 * (tensor_liouville_le_lem_2 L τ)⁻¹) ∈ IsPrimeSpectrumIdealPrimeMemPred (L := L) v j := by
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (hc ▸ (hpos y₀ hy₀).ne')
    exact hx.2 ▸ artin_galois_prop_of_prime_spectrum_galois_lem_18 hx.1
  rw [artin_galois_prop_of_prime_spectrum_galois_lem_14 v j hy hy' hγ, hc]

end ArtinDedekindLSeries.CoreArithmeticNs70.ArtinGaloisNs600
