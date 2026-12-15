module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesPrimeSpectrumIdeal

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs70

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace ArtinGaloisNs2182

variable [IsGalois K L]

theorem ideal_card_mem_of_prime_spectrum_lem_2 {Q : Ideal (𝓞 L)} {σ : Gal(L/K)} (hσ : IsArithFrobAt (𝓞 K) σ Q)
    (j : ℕ) (y : 𝓞 L) :
    σ ^ j • y - y ^ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ j) ∈ Q := by
  rw [← Ideal.Quotient.eq]
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : Ideal.Quotient.mk Q (σ • (σ ^ j • y)) =
        Ideal.Quotient.mk Q ((σ ^ j • y) ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K))) :=
      Ideal.Quotient.eq.mpr (by simpa using hσ (σ ^ j • y))
    rw [pow_succ', mul_smul, h1, map_pow, ih, ← map_pow, ← pow_mul, ← pow_succ]

theorem artin_galois_mem_of_prime_spectrum_ideal_lem_4 {v : HeightOneSpectrum (𝓞 K)} {Q : Ideal (𝓞 L)} [hQ : Q.IsPrime]
    (core_arithmetic_eq_lem_15176 : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal) {σ : Gal(L/K)}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) (j : ℕ) : (Q, σ ^ j) ∈ IsPrimeSpectrumIdealPrimeMemPred (L := L) v j := by
  refine ⟨hQ, core_arithmetic_eq_lem_15176, fun y => ?_⟩
  have h := ideal_card_mem_of_prime_spectrum_lem_2 hσ j y
  rwa [show Q.under (𝓞 K) = v.asIdeal from core_arithmetic_eq_lem_15176] at h

theorem artin_galois_prop_of_prime_spectrum_ideal_lem {v : HeightOneSpectrum (𝓞 K)} {j : ℕ} {Q : Ideal (𝓞 L)}
    {g τ : Gal(L/K)} (hg : (Q, g) ∈ IsPrimeSpectrumIdealPrimeMemPred (L := L) v j)
    (hτ : (Q, τ) ∈ IsPrimeSpectrumIdealPrimeMemPred (L := L) v j) : g * τ⁻¹ ∈ Q.inertia Gal(L/K) := by
  intro x
  simpa [mul_smul] using sub_mem (hg.2.2 (τ⁻¹ • x)) (hτ.2.2 (τ⁻¹ • x))

theorem matrix_linear_mem_lem_20 {v : HeightOneSpectrum (𝓞 K)} {j : ℕ} {x : Ideal (𝓞 L) × Gal(L/K)}
    (hx : x ∈ IsPrimeSpectrumIdealPrimeMemPred (L := L) v j) {h : Gal(L/K)} (hh : h ∈ x.1.inertia Gal(L/K)) :
    (x.1, h * x.2) ∈ IsPrimeSpectrumIdealPrimeMemPred (L := L) v j := by
  refine ⟨hx.1, hx.2.1, fun y => ?_⟩
  have h2 := add_mem (hh (x.2 • y)) (hx.2.2 y)
  rwa [sub_add_sub_cancel, ← mul_smul] at h2

end ArtinGaloisNs2182

theorem ideal_eq_of_prime_spectrum_galois_lem [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (c : ZetaLSeriesNs6 K)
    (hc : IsIdealGaloisMemPred ψ c) (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) (hj : 1 ≤ j) :
    sumPrimeSpectrumDef (fun g => (ψ g : ℂ)) v j = c.toFun v.asIdeal ^ j := by
  classical
  simp only [sumPrimeSpectrumDef]
  set S := IsPrimeSpectrumIdealPrimeMemPred (L := L) v j with h_step_hyp_43226
  have h_finite_hyp_166 : S.Finite := by
    refine ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).prod
      (Set.finite_univ (α := Gal(L/K)))).subset ?_
    rintro ⟨Q, g⟩ ⟨hQ, core_arithmetic_eq_lem_15176, -⟩
    exact ⟨⟨hQ, ⟨core_arithmetic_eq_lem_15176.symm⟩⟩, Set.mem_univ _⟩
  have h_step_hyp_51230 := v.isMaximal
  obtain ⟨Q₀, h_step_hyp_14978, h_step_hyp_51236⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  obtain ⟨σ₀, h_step_hyp_41162⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q₀
  have h_step_hyp_31200 : (Q₀, σ₀ ^ j) ∈ S := ArtinGaloisNs2182.artin_galois_mem_of_prime_spectrum_ideal_lem_4 h_step_hyp_51236.over.symm h_step_hyp_41162 j
  have hcard : (S.ncard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Set.ncard_ne_zero_of_mem h_step_hyp_31200 h_finite_hyp_166)
  set F := h_finite_hyp_166.toFinset with h_step_hyp_33128
  have hmaps : ∀ x ∈ F, Prod.fst x ∈ F.image Prod.fst := fun x hx => Finset.mem_image_of_mem _ hx
  have key : ∀ Q ∈ F.image Prod.fst, ∑ x ∈ F with x.1 = Q, (ψ x.2 : ℂ) =
      ∑ x ∈ F with x.1 = Q, c.toFun v.asIdeal ^ j := by
    intro Q hQ
    obtain ⟨x₀, h_step_hyp_38686, rfl⟩ := Finset.mem_image.mp hQ
    have hx₀ : x₀ ∈ S := h_finite_hyp_166.mem_toFinset.mp h_step_hyp_38686
    haveI : x₀.1.IsPrime := hx₀.1
    have h_eq_hyp_5534 : x₀.1.under (𝓞 K) = v.asIdeal := hx₀.2.1
    haveI : x₀.1.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_under x₀.1 (by rw [h_eq_hyp_5534]; exact h_step_hyp_51230)
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) x₀.1
    have hrec := hc x₀.1 σ hσ
    rw [h_eq_hyp_5534] at hrec
    have hτ : (x₀.1, σ ^ j) ∈ S := ArtinGaloisNs2182.artin_galois_mem_of_prime_spectrum_ideal_lem_4 hx₀.2.1 hσ j
    by_cases matrixLinearDef_1304 : ∀ g ∈ x₀.1.inertia Gal(L/K), ψ g = 1
    · rw [if_pos matrixLinearDef_1304] at hrec
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hxF, hxQ⟩ := Finset.mem_filter.mp hx
      have hxS : (x₀.1, x.2) ∈ S := by rw [← hxQ]; exact h_finite_hyp_166.mem_toFinset.mp hxF
      have h1 := matrixLinearDef_1304 _ (ArtinGaloisNs2182.artin_galois_prop_of_prime_spectrum_ideal_lem hxS hτ)
      rw [map_mul, map_inv, mul_inv_eq_one, map_pow] at h1
      rw [hrec, h1, Units.val_pow_eq_pow_val]
    · rw [if_neg matrixLinearDef_1304] at hrec
      rw [hrec, zero_pow (by omega), Finset.sum_const_zero]
      push_neg at matrixLinearDef_1304
      obtain ⟨h₀, hh₀, hψ⟩ := matrixLinearDef_1304
      have h_coeff_eq_hyp_48 : ∑ x ∈ F with x.1 = x₀.1, (ψ x.2 : ℂ) =
          ∑ x ∈ F with x.1 = x₀.1, (ψ h₀ : ℂ) * (ψ x.2 : ℂ) := by
        refine Finset.sum_nbij' (fun x => (x.1, h₀⁻¹ * x.2)) (fun x => (x.1, h₀ * x.2))
          ?_ ?_ ?_ ?_ ?_
        · intro x hx
          obtain ⟨hxF, hxQ⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨h_finite_hyp_166.mem_toFinset.mpr ?_, hxQ⟩
          exact ArtinGaloisNs2182.matrix_linear_mem_lem_20 (h_finite_hyp_166.mem_toFinset.mp hxF) (hxQ ▸ inv_mem hh₀)
        · intro x hx
          obtain ⟨hxF, hxQ⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨h_finite_hyp_166.mem_toFinset.mpr ?_, hxQ⟩
          exact ArtinGaloisNs2182.matrix_linear_mem_lem_20 (h_finite_hyp_166.mem_toFinset.mp hxF) (hxQ ▸ hh₀)
        · intro x _
          simp
        · intro x _
          simp
        · intro x _
          simp
      have ha : (ψ h₀ : ℂ) ≠ 1 := fun h => hψ (Units.val_eq_one.mp h)
      rw [← Finset.mul_sum] at h_coeff_eq_hyp_48
      have h2 : ((ψ h₀ : ℂ) - 1) * ∑ x ∈ F with x.1 = x₀.1, (ψ x.2 : ℂ) = 0 := by
        rw [sub_mul, one_mul, ← h_coeff_eq_hyp_48, sub_self]
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr ha)
  have hsum : ∑ᶠ x ∈ S, (ψ x.2 : ℂ) = S.ncard * c.toFun v.asIdeal ^ j := by
    rw [finsum_mem_eq_finite_toFinset_sum _ h_finite_hyp_166, Set.ncard_eq_toFinset_card S h_finite_hyp_166, ← h_step_hyp_33128,
      ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_congr rfl key,
      Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, mul_div_cancel_left₀ _ hcard]

end ArtinDedekindLSeries.CoreArithmeticNs70
