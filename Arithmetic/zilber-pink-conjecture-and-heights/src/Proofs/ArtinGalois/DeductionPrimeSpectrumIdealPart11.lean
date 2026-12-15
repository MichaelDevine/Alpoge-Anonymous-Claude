import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdeal
import Proofs.CoreArithmetic.DeductionNormEq270

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [NumberField L] [IsGalois K L] in
private theorem prime_spectrum_ideal_prop_lem (v : HeightOneSpectrum (𝓞 K)) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨Q, hQ, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  exact ⟨Q, hQ, (Ideal.over_def Q v.asIdeal).symm⟩

private theorem norm_le_lem_920 (Q : Ideal (𝓞 L)) (hQ : Q.IsMaximal) :
    ∃ σ' : Gal(L/K), IsArithFrobAt (𝓞 K) σ' Q := by
  have := hQ
  exact IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q

open scoped Classical in
private theorem card_mem_of_prime_spectrum_ideal_lem (hr : InfPlaceGaloisIdealStruct) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) (hk : 1 ≤ k) (Q : Ideal (𝓞 L))
    (h_eq_hyp_5318 : Q.IsMaximal) (hQ : Q.under (𝓞 K) = v.asIdeal) (σ' : Gal(L/K))
    (hσ' : IsArithFrobAt (𝓞 K) σ' Q) :
    primeSpectrumIdealSumDef hr σ v k = if σ⁻¹ * σ' ^ k ∈ Q.inertia Gal(L/K) then
      (Nat.card (Gal(L/K) ⧸ Q.inertia Gal(L/K)) : ℂ) else 0 := by
  have := h_eq_hyp_5318
  have hc : ∀ ψ : Gal(L/K) →* ℂˣ, (artinGaloisDef_146 hr ψ).toFun v.asIdeal =
      if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then ((ψ σ' : ℂˣ) : ℂ) else 0 := by
    intro ψ
    rw [← hQ]
    exact (hr K L ψ).choose_spec.1 Q σ' hσ'
  unfold primeSpectrumIdealSumDef card_sum_dvd_lem
  rw [← card_sum_mem_lem_38 hab (Q.inertia Gal(L/K)) (σ⁻¹ * σ' ^ k)]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [hc ψ, core_arithmetic_eq_lem_626]
  split_ifs with h
  · simp [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
  · rw [zero_pow (by omega), mul_zero]

theorem artin_galois_prop_of_prime_spectrum_lem_18 {v : HeightOneSpectrum (𝓞 K)} (core_arithmetic_eq_lem_15176 : v ∈ IsPrimeSpectrumIdealAbsNePred K L)
    (τ : Gal(L/K)) : v ∉ primeSpectrumGaloisDef τ := by
  rintro ⟨Q, h_eq_hyp_5318, hQ, hI, -⟩
  exact core_arithmetic_eq_lem_15176 Q h_eq_hyp_5318 hQ hI

open scoped Classical in
theorem card_mem_of_prime_spectrum_lem (hr : InfPlaceGaloisIdealStruct) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) {k : ℕ} (hk : 1 ≤ k) (core_arithmetic_eq_lem_15176 : v ∉ IsPrimeSpectrumIdealAbsNePred K L) :
    primeSpectrumIdealSumDef hr σ v k =
      if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ primeSpectrumGaloisDef τ then (Nat.card Gal(L/K) : ℂ) else 0 := by
  obtain ⟨Q, h_eq_hyp_5318, hQ, hI⟩ : ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal ∧
      Q.inertia Gal(L/K) = ⊥ := by
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    exact core_arithmetic_eq_lem_15176 fun Q hm hu => coeff_ne_zero_of_val_lem Q hm hu
  obtain ⟨σ', hσ'⟩ := norm_le_lem_920 (K := K) Q h_eq_hyp_5318
  rw [card_mem_of_prime_spectrum_ideal_lem hr hab σ v k hk Q h_eq_hyp_5318 hQ σ' hσ', hI]
  have hcard : Nat.card (Gal(L/K) ⧸ (⊥ : Subgroup Gal(L/K))) = Nat.card Gal(L/K) := by
    rw [← Subgroup.index_eq_card, Subgroup.index_bot]
  rw [hcard]
  have key : σ⁻¹ * σ' ^ k ∈ (⊥ : Subgroup Gal(L/K)) ↔
      ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ primeSpectrumGaloisDef τ := by
    rw [Subgroup.mem_bot, inv_mul_eq_one]
    constructor
    · intro h
      exact ⟨σ', h.symm, Q, h_eq_hyp_5318, hQ, hI, hσ'⟩
    · rintro ⟨τ, hτ, Q', h_mvpoly_poly_eq_hyp_22, hQ', hI', h_mem_hyp_4282⟩
      have := h_eq_hyp_5318
      have := h_mvpoly_poly_eq_hyp_22
      have : v.asIdeal.IsMaximal := v.isMaximal
      have : Q.LiesOver v.asIdeal := ⟨hQ.symm⟩
      have : Q'.LiesOver v.asIdeal := ⟨hQ'.symm⟩
      obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal Q Q' Gal(L/K)
      have h1 := hσ'.conj g
      rw [hg, hab g σ', mul_assoc, mul_inv_cancel, mul_one] at h1
      have h2 := h_mem_hyp_4282.mul_inv_mem_inertia h1
      rw [hI', Subgroup.mem_bot, mul_inv_eq_one] at h2
      subst h2
      exact hτ.symm
  simp only [key]

theorem card_eq_zero_of_prime_spectrum_lem (hr : InfPlaceGaloisIdealStruct) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) {k : ℕ} (hk : 1 ≤ k) (core_arithmetic_eq_lem_15176 : v ∈ IsPrimeSpectrumIdealAbsNePred K L) :
    (primeSpectrumIdealSumDef hr σ v k).im = 0 ∧ 0 ≤ (primeSpectrumIdealSumDef hr σ v k).re ∧
      (primeSpectrumIdealSumDef hr σ v k).re ≤ (Nat.card Gal(L/K) : ℝ) / 2 := by
  obtain ⟨Q, h_eq_hyp_5318, hQ⟩ := prime_spectrum_ideal_prop_lem (L := L) v
  obtain ⟨σ', hσ'⟩ := norm_le_lem_920 (K := K) Q h_eq_hyp_5318
  have coeff_ne_zero_of_val_lem := core_arithmetic_eq_lem_15176 Q h_eq_hyp_5318 hQ
  rw [card_mem_of_prime_spectrum_ideal_lem hr hab σ v k hk Q h_eq_hyp_5318 hQ σ' hσ']
  have hmul : Nat.card (Q.inertia Gal(L/K)) * Nat.card (Gal(L/K) ⧸ Q.inertia Gal(L/K)) =
      Nat.card Gal(L/K) := by
    rw [← Subgroup.index_eq_card]
    exact Subgroup.card_mul_index _
  have h2 : 2 ≤ Nat.card (Q.inertia Gal(L/K)) := (Subgroup.one_lt_card_iff_ne_bot _).mpr coeff_ne_zero_of_val_lem
  split_ifs
  · refine ⟨Complex.natCast_im _, by simp, ?_⟩
    rw [Complex.natCast_re, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : Nat.card (Gal(L/K) ⧸ Q.inertia Gal(L/K)) * 2 ≤ Nat.card Gal(L/K) := by
      rw [← hmul]
      nlinarith [h2]
    exact_mod_cast this
  · simp
    positivity

end

end ArtinGaloisNs2122
end Deduction
