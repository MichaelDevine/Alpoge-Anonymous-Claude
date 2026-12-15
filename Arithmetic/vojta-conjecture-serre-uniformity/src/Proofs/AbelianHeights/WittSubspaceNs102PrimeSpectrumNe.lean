module
public import Proofs.WittSubspace.WittSubspaceNs102Iff328

@[expose] public section

namespace WittSubspaceNs102

open NumberField IsDedekindDomain Real Height

variable {F : Type} [Field F] [NumberField F]

private lemma prime_spectrum_ne_zero_lem (v : HeightOneSpectrum (𝓞 F)) : valPrimeSpectrumDef_6 v (1 : F) = 0 := by
  simp [valPrimeSpectrumDef_6]

private lemma abelian_heights_eq_of_prime_spectrum_lem_18 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) :
    valPrimeSpectrumDef_6 v x⁻¹ = -valPrimeSpectrumDef_6 v x := by
  have h := abelian_heights_eq_lem_828 v hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, prime_spectrum_ne_zero_lem] at h
  omega

private lemma abelian_heights_eq_lem_120 {N : ℝ} (hN : 1 < N) (k : ℤ) :
    ((max k 0 : ℤ) : ℝ) * log N = log⁺ (N ^ k) := by
  have hl : 0 < log N := log_pos hN
  rw [show log⁺ (N ^ k) = max 0 (log (N ^ k)) from rfl, log_zpow]
  push_cast
  rw [max_mul_of_nonneg _ _ hl.le, zero_mul, max_comm]

private lemma fin_place_finite_of_prime_spectrum_lem {x : F} (hx : x ≠ 0) (s : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ s, log⁺ (FinitePlace.mk v x) ≤ ∑ᶠ w : FinitePlace F, log⁺ (w x) := by
  classical
  have hfin : (Function.support fun w : FinitePlace F ↦ log⁺ (w x)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw ↦ ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [h1, posLog_one])
  rw [← Finset.sum_image (f := fun w : FinitePlace F ↦ log⁺ (w x))
      (fun a _ b _ h ↦ FinitePlace.mk_eq_iff.mp h),
    finsum_eq_sum_of_support_subset _ (s := hfin.toFinset ∪ s.image FinitePlace.mk)
      (fun w hw ↦ by
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.Finite.mem_toFinset]
        exact Or.inl hw)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    fun _ _ _ ↦ posLog_nonneg

theorem log_height_ideal_norm_le_of_prime_spectrum_lem {x : F} (hx : x ≠ 0) (s : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ s, ((max (-valPrimeSpectrumDef_6 v x) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ logHeight₁ x := by
  have h_abs_hyp_36 : ∀ v ∈ s, ((max (-valPrimeSpectrumDef_6 v x) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      log⁺ (FinitePlace.mk v x) := by
    intro v _
    rw [fin_place_ideal_norm_ideal_eq_lem_2 v hx, abelian_heights_eq_lem_120]
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  rw [Finset.sum_congr rfl h_abs_hyp_36, NumberField.logHeight₁_eq]
  refine (fin_place_finite_of_prime_spectrum_lem hx s).trans (le_add_of_nonneg_left ?_)
  exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg

theorem log_height_ideal_norm_le_of_prime_spectrum_lem_2 {x : F} (hx : x ≠ 0) (s : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ s, ((max (valPrimeSpectrumDef_6 v x) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ logHeight₁ x := by
  have h := log_height_ideal_norm_le_of_prime_spectrum_lem (inv_ne_zero hx) s
  simp only [abelian_heights_eq_of_prime_spectrum_lem_18 hx, neg_neg, logHeight₁_inv] at h
  exact h

end WittSubspaceNs102
