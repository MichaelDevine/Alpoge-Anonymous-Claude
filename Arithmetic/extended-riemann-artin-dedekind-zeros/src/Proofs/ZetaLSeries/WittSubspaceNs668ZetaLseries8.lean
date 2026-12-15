import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ZetaLSeries.WittSubspaceNs668ZetaLseries
import Proofs.ZetaLSeries.WittSubspaceNs668ZetaLseriesIdeal
import Proofs.ZetaLSeries.WittSubspaceNs668DiffEq106
import Proofs.ZetaLSeries.WittSubspaceNs668PrimeSpectrumIdeal
import Proofs.WittSubspace.WittSubspaceNs668ProdLt26
import Proofs.ArtinGalois.WittSubspaceNs668IdealNormIdeal
import Proofs.ArtinGalois.WittSubspaceNs668CoprimeIdeal2
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.ArtinGalois.DeductionArtinGaloisPrime
import Proofs.ArtinGalois.DeductionIdealDvd
import Proofs.ZetaLSeries.DeductionLseriesNormLe

namespace Deduction.WittSubspaceNs668

open NumberField NumberField.InfinitePlace Complex

noncomputable section

private def zetaLseriesDef_8 {F : Type} [Field F] [NumberField F] (c : ZetaLSeriesNs6 F) (T : Finset ℕ)
    (n : ℕ) : ℂ :=
  if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.primeSpectrumIdealNormIdealDef n / (Real.log n : ℂ) else 0

private lemma log_norm_le_lem_16 (x : ℂ) (n : ℕ) :
    ‖x / (Real.log n : ℂ)‖ ≤ (Real.log 2)⁻¹ * ‖x‖ := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp <;> positivity
  · have diff_on_diff_exists_lem_8 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h2.trans_le diff_on_diff_exists_lem_8),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg x) h2 diff_on_diff_exists_lem_8

private lemma lseries_prop_of_norm_lem_2 {f g : ℕ → ℂ} {s : ℂ} (hg : LSeriesSummable g s) (C : ℝ)
    (h : ∀ n, ‖f n‖ ≤ C * ‖g n‖) : LSeriesSummable f s := by
  unfold LSeriesSummable at *
  refine Summable.of_norm_bounded (hg.norm.mul_left C) fun n => ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs
  · simp
  · rw [← mul_div_assoc]
    gcongr
    exact h n

private lemma lseries_prop_lem_4 {F : Type} [Field F] [NumberField F] (c : ZetaLSeriesNs6 F)
    (T : Finset ℕ) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (zetaLseriesDef_8 c T) s := by
  refine lseries_prop_of_norm_lem_2 (c.lseries_prop_lem hs) (Real.log 2)⁻¹ fun n => ?_
  unfold zetaLseriesDef_8
  split_ifs
  · exact log_norm_le_lem_16 _ _
  · have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [norm_zero]
    positivity

private lemma ideal_norm_ideal_exists_lem {F : Type} [Field F] [NumberField F] (p : Ideal (𝓞 F))
    (hp : p.IsMaximal) : ∃ ℓ ∈ (Ideal.absNorm p).primeFactors, (ℓ : 𝓞 F) ∈ p := by
  have coeff_ne_zero_of_val_lem : Ideal.absNorm p ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact Ideal.IsMaximal.ne_bot_of_isIntegral_int p
  have hmem : ((Ideal.absNorm p : ℕ) : 𝓞 F) ∈ p := Ideal.absNorm_mem p
  have hprime : p.IsPrime := hp.isPrime
  rw [← Nat.prod_factorization_pow_eq_self coeff_ne_zero_of_val_lem, Finsupp.prod, Nat.cast_prod] at hmem
  obtain ⟨ℓ, hℓ, h_mem_hyp_2002⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
  refine ⟨ℓ, by simpa using hℓ, ?_⟩
  rw [Nat.cast_pow] at h_mem_hyp_2002
  exact hprime.mem_of_pow_mem _ h_mem_hyp_2002

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

theorem zeta_lseries_prop_of_ideal_lem_2 (hr : InfPlaceGaloisIdealStruct) (hhk : DiffNormStruct)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : ZetaLSeriesNs6 K) (c' : ZetaLSeriesNs6 K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    {M : Type} [Field M] [NumberField M] (h : IsZetaLseriesPropPred c' M) : IsZetaLseriesPropPred c M := by
  classical
  choose d h_step_hyp_21838 hd using fun χ : Gal(K'/K) →* ℂˣ => norm_le_of_card_lem_6 c (ArtinGaloisNs2122.artinGaloisDef_146 hr χ)
  obtain ⟨R, hR⟩ := ArtinGaloisNs1706.WittSubspaceNs1036.abs_le_of_fin_place_lem_2 (K := K) (M := K')
  let T : Finset ℕ := R.biUnion fun p => (Ideal.absNorm p).primeFactors
  have h_prime_mem_hyp_6 : ∀ ℓ ∈ T, ℓ.Prime := by
    intro ℓ hℓ
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hℓ
    exact Nat.prime_of_mem_primeFactors hp
  have hT : ∀ p : Ideal (𝓞 K), p.IsMaximal → ArtinGaloisNs1706.IsInfPlaceIdealIdealExistsPred K K' p →
      ∃ ℓ ∈ T, (ℓ : 𝓞 K) ∈ p := by
    intro p hp h_sum_eq_zero_hyp
    obtain ⟨ℓ, hℓ, hmem⟩ := ideal_norm_ideal_exists_lem p hp
    exact ⟨ℓ, Finset.mem_biUnion.mpr ⟨p, (hR p).2 ⟨hp, h_sum_eq_zero_hyp⟩, hℓ⟩, hmem⟩
  obtain ⟨A', h_step_hyp_22968, h_ne_zero_hyp_620, h_step_hyp_16604⟩ := lseries_log_lt_of_diff_prime_lem c' T h_prime_mem_hyp_6
  choose A combinatoricsGraphDef_90 h_ne_zero_hyp_1368 h_step_hyp_12108 using fun χ : Gal(K'/K) →* ℂˣ => lseries_log_lt_of_diff_prime_lem (d χ) T h_prime_mem_hyp_6
  obtain ⟨f', -, h_step_hyp_16646⟩ := complex_analytic_ne_zero_of_diff_lem hhk c'
  choose F h_diff_hyp_104 h_eq_hyp_8116 using fun χ : Gal(K'/K) →* ℂˣ => complex_analytic_ne_zero_of_diff_lem hhk (d χ)
  obtain ⟨f, E, g, -, h_tot_deg_le_hyp_34, hgd, hfe, h_step_hyp_4904, hfg⟩ := h
  have hsum : zetaLseriesDef_8 c' T = ∑ χ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K K', zetaLseriesDef_8 (d χ) T := by
    funext n
    rw [Finset.sum_apply]
    unfold zetaLseriesDef_8
    by_cases hn : ∀ ℓ ∈ T, ¬ ℓ ∣ n
    · rw [if_pos hn, sum_mem_of_ideal_lem_12 hr hab c c' hc' d hd T hT n hn, Finset.sum_div]
      exact Finset.sum_congr rfl fun χ _ => (if_pos hn).symm
    · rw [if_neg hn]
      exact (Finset.sum_eq_zero fun χ _ => if_neg hn).symm
  have hcard := card_eq_of_ideal_lem_2 hr hhk hab c c' hc' d hd
  have h_eq_hyp_322 : ∀ s : ℂ, 1 < s.re →
      A' s * f' s = ∏ χ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K K', (A χ s * F χ s) := by
    intro s hs
    have h1 : ∀ χ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K K', A χ s * F χ s =
        (if (d χ).IdealSuppSchemeStruct then s - 1 else 1) * exp (LSeries (zetaLseriesDef_8 (d χ) T) s) := by
      intro χ _
      have e : A χ s * (d χ).lseriesCoeffDef s = exp (LSeries (zetaLseriesDef_8 (d χ) T) s) := h_step_hyp_12108 χ s hs
      rw [h_eq_hyp_8116 χ s hs, ← e]
      ring
    have e' : A' s * c'.lseriesCoeffDef s = exp (LSeries (zetaLseriesDef_8 c' T) s) := h_step_hyp_16604 s hs
    have hL : ∑ χ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K K', LSeries (zetaLseriesDef_8 (d χ) T) s =
        LSeries (zetaLseriesDef_8 c' T) s := by
      rw [hsum]
      exact (LSeries_sum fun χ _ => lseries_prop_lem_4 (d χ) T hs).symm
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← Complex.exp_sum, hL, ← e',
      h_step_hyp_16646 s hs, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard]
    split_ifs <;> ring
  have h_submodule_mem_hyp_24 : (1 : Gal(K'/K) →* ℂˣ) ∈ ArtinGaloisNs2122.card_sum_dvd_lem K K' := by simp [ArtinGaloisNs2122.card_sum_dvd_lem]
  have h_step_hyp_48690 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ (⊤ : Ideal (𝓞 K)) ≤ p →
      c.toFun p = (d 1).toFun p := by
    intro p hp _
    have core_arithmetic_eq_lem_15176 := ArtinGaloisNs2122.artin_galois_prop_of_prime_spectrum_lem_8 (K := K) (L := K') hr
      ⟨p, hp.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int p⟩
    rw [hd 1 p, show (ArtinGaloisNs2122.artinGaloisDef_146 hr (1 : Gal(K'/K) →* ℂˣ)).toFun p = 1 from core_arithmetic_eq_lem_15176, mul_one]
  refine zeta_lseries_prop_of_ideal_lem_6 hhk ⊤ top_ne_bot h_step_hyp_48690 ?_
  refine ⟨F 1, fun s => A' s * E s,
    fun s => (∏ χ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K K', A χ s) * (∏ χ ∈ (ArtinGaloisNs2122.card_sum_dvd_lem K K').erase 1, F χ s) * g s,
    h_diff_hyp_104 1, h_step_hyp_22968.mul h_tot_deg_le_hyp_34, ?_, h_eq_hyp_8116 1, fun s hs => mul_ne_zero (h_ne_zero_hyp_620 s hs) (h_step_hyp_4904 s hs), ?_⟩
  · have h_step_hyp_15192 : Differentiable ℂ (∏ χ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K K', A χ) :=
      Differentiable.finsetProd fun χ _ => combinatoricsGraphDef_90 χ
    have h_step_hyp_56518 : Differentiable ℂ (∏ χ ∈ (ArtinGaloisNs2122.card_sum_dvd_lem K K').erase 1, F χ) :=
      Differentiable.finsetProd fun χ _ => h_diff_hyp_104 χ
    rw [Finset.prod_fn] at h_step_hyp_15192 h_step_hyp_56518
    exact (h_step_hyp_15192.mul h_step_hyp_56518).mul hgd
  · intro s hs
    have hff : f' s = f s := by rw [h_step_hyp_16646 s hs, hfe s hs]
    have mvpoly_poly_tot_deg_le_lem_206 := h_eq_hyp_322 s hs
    rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ (fun χ => F χ s) h_submodule_mem_hyp_24, hff] at mvpoly_poly_tot_deg_le_lem_206
    calc F 1 s * ((∏ χ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K K', A χ s) *
          (∏ χ ∈ (ArtinGaloisNs2122.card_sum_dvd_lem K K').erase 1, F χ s) * g s)
        = ((∏ χ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K K', A χ s) *
          (F 1 s * ∏ χ ∈ (ArtinGaloisNs2122.card_sum_dvd_lem K K').erase 1, F χ s)) * g s := by ring
      _ = A' s * f s * g s := by rw [mvpoly_poly_tot_deg_le_lem_206]
      _ = A' s * E s * ((s - 1) * dedekindZeta M s) := by rw [mul_assoc, hfg s hs]; ring

end

end Deduction.WittSubspaceNs668
