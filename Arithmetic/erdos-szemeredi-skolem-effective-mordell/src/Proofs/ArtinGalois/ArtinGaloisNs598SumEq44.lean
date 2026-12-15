module
public import Proofs.AbelianHeights.SumProductFieldCoreArithmeticNs1810

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.PolynomialRingsNs920.ArtinGaloisNs598
open Finset NumberField IsDedekindDomain Module
open scoped Classical

variable (K' K : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K' K]

def sum_eq_lem_44 (q : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 K') where
  asIdeal := q.asIdeal.under (𝓞 K')
  isPrime := inferInstance
  ne_bot := Ideal.IsIntegral.under_ne_bot (𝓞 K') q.ne_bot

omit [NumberField K] [NumberField K'] in
theorem prime_spectrum_ideal_eq_lem_8 (q : HeightOneSpectrum (𝓞 K)) : q.asIdeal.LiesOver (sum_eq_lem_44 K' K q).asIdeal := ⟨rfl⟩

attribute [local instance] prime_spectrum_ideal_eq_lem_8

theorem artin_galois_eq_lem_9006 (q : HeightOneSpectrum (𝓞 K)) (x : K') :
    nat_deg_exists_lem q (algebraMap K' K x) = (q.asIdeal.ramificationIdx (𝓞 K') : ℤ) * nat_deg_exists_lem (sum_eq_lem_44 K' K q) x := by
  rw [nat_deg_exists_lem, nat_deg_exists_lem, ← HeightOneSpectrum.valuation_liesOver K (sum_eq_lem_44 K' K q) q x, WithZero.log_pow,
    Ideal.ramificationIdx'_eq_ramificationIdx (sum_eq_lem_44 K' K q).asIdeal q.asIdeal (sum_eq_lem_44 K' K q).ne_bot,
    nsmul_eq_mul]
  ring

theorem ideal_norm_ideal_finrank_eq_lem_12 (q : HeightOneSpectrum (𝓞 K)) :
    logNorm q = (q.asIdeal.inertiaDeg (𝓞 K') : ℝ) * logNorm (sum_eq_lem_44 K' K q) := by
  rw [logNorm, logNorm, ← Ideal.absNorm_pow_inertiaDeg (sum_eq_lem_44 K' K q).asIdeal q.asIdeal, Nat.cast_pow,
    Real.log_pow]

omit [NumberField K] in
theorem ideal_exists_of_prime_spectrum_lem_10 (p : HeightOneSpectrum (𝓞 K')) : ∃ q, sum_eq_lem_44 K' K q = p := by
  have : p.asIdeal.IsMaximal := p.isMaximal
  obtain ⟨Q, hQ, hQp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) p.asIdeal
  have coeff_ne_zero_of_val_lem : Q ≠ ⊥ := by
    rintro rfl
    exact p.ne_bot (by rw [hQp.over, Ideal.under_def, Ideal.comap_bot_of_injective _
      (FaithfulSMul.algebraMap_injective _ _)])
  exact ⟨⟨Q, hQ.isPrime, coeff_ne_zero_of_val_lem⟩, HeightOneSpectrum.ext hQp.over.symm⟩

theorem ideal_finrank_le_of_prime_spectrum_lem (p : HeightOneSpectrum (𝓞 K'))
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ q ∈ T, sum_eq_lem_44 K' K q = p) :
    ∑ q ∈ T, q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K') ≤ finrank K' K := by
  set g : Ideal (𝓞 K) → ℕ := fun I => I.ramificationIdx (𝓞 K') * I.inertiaDeg (𝓞 K')
  have hinj : Set.InjOn (fun q : HeightOneSpectrum (𝓞 K) => q.asIdeal) T :=
    fun a _ b _ h => HeightOneSpectrum.ext h
  have hsub : T.image (fun q => q.asIdeal) ⊆ (p.asIdeal.primesOver (𝓞 K)).toFinset := by
    intro I hI
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hI
    rw [Set.mem_toFinset]
    refine ⟨q.isPrime, ⟨?_⟩⟩
    rw [← hT q hq]
    rfl
  have h_le_hyp_7034 : ∑ I ∈ (p.asIdeal.primesOver (𝓞 K)).toFinset, g I = finrank K' K := by
    rw [IsFractionRing.finrank_eq (𝓞 K') K' (𝓞 K) K,
      ← Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (𝓞 K)]
    exact Finset.sum_subtype _ (fun _ => Set.mem_toFinset) g
  calc ∑ q ∈ T, q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K')
      = ∑ I ∈ T.image (fun q => q.asIdeal), g I := (Finset.sum_image (f := g) hinj).symm
    _ ≤ ∑ I ∈ (p.asIdeal.primesOver (𝓞 K)).toFinset, g I :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    _ = finrank K' K := h_le_hyp_7034

theorem prime_spectrum_finrank_sum_exists_lem : ∃ (u : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 K'))
    (e f : HeightOneSpectrum (𝓞 K) → ℕ), (∀ q, 0 < e q) ∧ (∀ q, 0 < f q) ∧
    (∀ q (x : K'), nat_deg_exists_lem q (algebraMap K' K x) = e q * nat_deg_exists_lem (u q) x) ∧
    (∀ q, logNorm q = f q * logNorm (u q)) ∧ (∀ p, ∃ q, u q = p) ∧
    ∀ p (T : Finset (HeightOneSpectrum (𝓞 K))), (∀ q ∈ T, u q = p) →
      ∑ q ∈ T, e q * f q ≤ finrank K' K :=
  ⟨sum_eq_lem_44 K' K, fun q => q.asIdeal.ramificationIdx (𝓞 K'), fun q => q.asIdeal.inertiaDeg (𝓞 K'),
    fun q => Ideal.ramificationIdx_pos q.asIdeal (𝓞 K'), fun q => Ideal.inertiaDeg_pos q.asIdeal (𝓞 K'),
    artin_galois_eq_lem_9006 K' K, ideal_norm_ideal_finrank_eq_lem_12 K' K, ideal_exists_of_prime_spectrum_lem_10 K' K, ideal_finrank_le_of_prime_spectrum_lem K' K⟩

end Corollaries.SumProduct.PolynomialRingsNs920.ArtinGaloisNs598
