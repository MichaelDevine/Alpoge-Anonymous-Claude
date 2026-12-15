module
public import Proofs.WittSubspace.CorollariesInfPlaceNorm
public import Proofs.WittSubspace.CorollariesAbelianHeightsEqPart2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

private theorem sum_prod_eq_lem_12 {α : Type*} {g : α → ℝ} (hg : g.HasFiniteMulSupport)
    (hpos : ∀ a, 0 < g a) : log (∏ᶠ a, g a) = ∑ᶠ a, log (g a) := by
  have hs : Function.mulSupport g ⊆ (hg.toFinset : Set α) := by
    simp [Function.mulSupport]
  rw [finprod_eq_prod_of_mulSupport_subset g hs,
    finsum_eq_sum_of_support_subset (fun a ↦ log (g a)) (s := hg.toFinset) ?_]
  · exact log_prod fun a _ ↦ (hpos a).ne'
  · intro a ha
    apply hs
    intro h1
    exact ha (by simp [h1])

private theorem inf_place_fin_place_log_height_ne_zero_lem_4 {α : Type*} {g : α → ℝ} (hg : g.HasFiniteMulSupport)
    (hpos : ∀ a, 0 < g a) : 0 < ∏ᶠ a, g a := by
  have hs : Function.mulSupport g ⊆ (hg.toFinset : Set α) := by
    simp [Function.mulSupport]
  rw [finprod_eq_prod_of_mulSupport_subset g hs]
  exact Finset.prod_pos fun a _ ↦ hpos a

theorem norm_prop_of_prime_spectrum_ideal_norm_lem_2 {L : Type} [Field L] [NumberField L] {ρ : L} (hρ : ρ ≠ 0) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 L), (valPrimeSpectrumDef_6 v ρ : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
      ∑ σ : L →+* ℂ, log ‖σ ρ‖ := by
  have hinf : ∀ v : InfinitePlace L, 0 < v ρ := fun v ↦ v.pos_iff.mpr hρ
  have hfin : ∀ w : FinitePlace L, 0 < w ρ := fun w ↦ (w.pos_iff).mpr hρ
  have h := congrArg log (prod_abs_eq_one hρ)
  rw [log_one, log_mul (Finset.prod_pos fun v _ ↦ pow_pos (hinf v) _).ne'
    (inf_place_fin_place_log_height_ne_zero_lem_4 (FinitePlace.hasFiniteMulSupport hρ) hfin).ne',
    log_prod fun v _ ↦ (pow_pos (hinf v) _).ne',
    sum_prod_eq_lem_12 (FinitePlace.hasFiniteMulSupport hρ) hfin, prime_spectrum_fin_place_finite_of_sum_lem_2] at h
  simp_rw [log_pow] at h
  rw [inf_place_prop_of_norm_sum_lem_2 log ρ]
  have hf : ∑ᶠ v : HeightOneSpectrum (𝓞 L), log (FinitePlace.mk v ρ) =
      -∑ᶠ v : HeightOneSpectrum (𝓞 L), (valPrimeSpectrumDef_6 v ρ : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [← finsum_neg_distrib]
    exact finsum_congr fun v ↦ by rw [fin_place_ideal_norm_eq_of_prime_spectrum_lem_14 hρ v, neg_mul]
  rw [hf] at h
  linarith

end Corollaries
