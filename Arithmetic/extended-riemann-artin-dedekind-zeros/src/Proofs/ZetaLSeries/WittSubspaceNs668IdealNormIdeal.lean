import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.ZetaLSeries.DeductionIdealCoeffSum
import Proofs.ZetaLSeries.DeductionLseriesNormLe
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionIdealDvd
import Proofs.ZetaLSeries.WittSubspaceNs668DiffEq106
import Proofs.ZetaLSeries.WittSubspaceNs668PrimeSpectrumIdeal
import Proofs.ArtinGalois.WittSubspaceNs668IdealNormIdeal

namespace Deduction.WittSubspaceNs668

open NumberField NumberField.InfinitePlace Complex Filter Topology

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

private theorem ideal_norm_ideal_exists_lem {S : Type} [CommRing S] (P : Ideal S) (hP : P.IsPrime) :
    ∀ a : ℕ, a ≠ 0 → (a : S) ∈ P → ∃ ℓ ∈ a.primeFactors, (ℓ : S) ∈ P := by
  refine Nat.recOnMul (motive := fun a => a ≠ 0 → (a : S) ∈ P → ∃ ℓ ∈ a.primeFactors, (ℓ : S) ∈ P)
    ?_ ?_ ?_ ?_
  · intro h
    exact absurd rfl h
  · intro _ h
    rw [Nat.cast_one] at h
    exact absurd ((Ideal.eq_top_iff_one P).mpr h) hP.ne_top
  · intro p hp _ h
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, dvd_rfl, hp.ne_zero⟩, h⟩
  · intro a b ha hb hab h
    rw [Nat.cast_mul] at h
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
    have polynomial_rings_eq_lem_496 : b ≠ 0 := right_ne_zero_of_mul hab
    rcases hP.mem_or_mem h with h | h
    · obtain ⟨ℓ, hℓ, h_step_hyp_35874⟩ := ha ha0 h
      exact ⟨ℓ, Nat.primeFactors_mono (dvd_mul_right a b) hab hℓ, h_step_hyp_35874⟩
    · obtain ⟨ℓ, hℓ, h_step_hyp_35874⟩ := hb polynomial_rings_eq_lem_496 h
      exact ⟨ℓ, Nat.primeFactors_mono (dvd_mul_left b a) hab hℓ, h_step_hyp_35874⟩

private theorem zeta_lseries_dvd_of_ideal_prime_lem {S : Type} [CommRing S] (P : Ideal S) (hP : P.IsPrime) (ℓ a : ℕ)
    (hℓ : ℓ.Prime) (h_step_hyp_35874 : (ℓ : S) ∈ P) (h_supp_mem_hyp_66 : (a : S) ∈ P) : ℓ ∣ a := by
  by_contra h
  have hc : IsCoprime (ℓ : ℤ) (a : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((hℓ.coprime_iff_not_dvd).mpr h)
  obtain ⟨u, v, huv⟩ := hc.map (Int.castRingHom S)
  apply hP.ne_top
  rw [Ideal.eq_top_iff_one, ← huv]
  simp only [eq_intCast, Int.cast_natCast]
  exact P.add_mem (P.mul_mem_left _ h_step_hyp_35874) (P.mul_mem_left _ h_supp_mem_hyp_66)

private theorem prime_spectrum_ideal_norm_exists_of_galois_lem {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [IsGalois K K'] (c' : ZetaLSeriesNs6 K') :
    ∃ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → ArtinGaloisNs1706.IsInfPlaceIdealIdealExistsPred K K' p → ∃ ℓ ∈ T, (ℓ : 𝓞 K) ∈ p) ∧
      (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K'),
        (∀ ℓ ∈ T, ¬ ℓ ∣ Ideal.absNorm v.asIdeal) → IsCoprime v.asIdeal c'.modulus) := by
  obtain ⟨R, hR⟩ := ArtinGaloisNs1706.WittSubspaceNs1036.abs_le_of_fin_place_lem_2 (K := K) (M := K')
  have h_step_hyp_14068 : ∀ p ∈ R, Ideal.absNorm p ≠ 0 := fun p hp => by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact Ring.ne_bot_of_isMaximal_of_not_isField ((hR p).1 hp).1 (RingOfIntegers.not_isField K)
  have hm0 : Ideal.absNorm c'.modulus ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact c'.val_fld_6644
  have val_fld_4070 : Ideal.absNorm c'.modulus * ∏ p ∈ R, Ideal.absNorm p ≠ 0 :=
    mul_ne_zero hm0 (Finset.prod_ne_zero_iff.mpr h_step_hyp_14068)
  refine ⟨(Ideal.absNorm c'.modulus * ∏ p ∈ R, Ideal.absNorm p).primeFactors,
    fun ℓ hℓ => (Nat.mem_primeFactors.mp hℓ).1, ?_, ?_⟩
  · intro p hp h_sum_eq_zero_hyp
    have h_eq_hyp_7056 : p ∈ R := (hR p).2 ⟨hp, h_sum_eq_zero_hyp⟩
    obtain ⟨ℓ, hℓ, h_mem_hyp_1646⟩ :=
      ideal_norm_ideal_exists_lem p hp.isPrime _ (h_step_hyp_14068 p h_eq_hyp_7056) (Ideal.absNorm_mem p)
    exact ⟨ℓ, Nat.primeFactors_mono (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ h_eq_hyp_7056) _) val_fld_4070 hℓ,
      h_mem_hyp_1646⟩
  · intro v core_arithmetic_eq_lem_15176
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra coeff_ne_zero_of_val_lem
    have hle : c'.modulus ≤ v.asIdeal :=
      calc c'.modulus ≤ v.asIdeal ⊔ c'.modulus := le_sup_right
        _ = v.asIdeal := (v.isMaximal.eq_of_le coeff_ne_zero_of_val_lem le_sup_left).symm
    have abs_sum_le_lem_246 : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.ne_bot
    obtain ⟨ℓ, hℓ, h_step_hyp_8132⟩ := ideal_norm_ideal_exists_lem v.asIdeal v.isPrime _ abs_sum_le_lem_246 (Ideal.absNorm_mem _)
    have h_mem_hyp_1646 := Nat.mem_primeFactors.mp hℓ
    have hdvd : ℓ ∣ Ideal.absNorm c'.modulus :=
      zeta_lseries_dvd_of_ideal_prime_lem v.asIdeal v.isPrime ℓ _ h_mem_hyp_1646.1 h_step_hyp_8132 (hle (Ideal.absNorm_mem _))
    exact core_arithmetic_eq_lem_15176 ℓ (Nat.mem_primeFactors.mpr ⟨h_mem_hyp_1646.1, dvd_mul_of_dvd_left hdvd _, val_fld_4070⟩) h_mem_hyp_1646.2.1

theorem zeta_lseries_prop_of_ideal_lem_4 (hr : InfPlaceGaloisIdealStruct) (hhk : DiffNormStruct)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : ZetaLSeriesNs6 K) (c' : ZetaLSeriesNs6 K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    (d : (Gal(K'/K) →* ℂˣ) → ZetaLSeriesNs6 K)
    (hd : ∀ χ I, (d χ).toFun I = c.toFun I * (ArtinGaloisNs2122.artinGaloisDef_146 hr χ).toFun I)
    (hp : c'.IdealSuppSchemeStruct) :
    ∃ χ : Gal(K'/K) →* ℂˣ, (d χ).IdealSuppSchemeStruct := by
  classical
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  obtain ⟨T, h_prime_mem_hyp_6, h_step_hyp_3134, h_step_hyp_27538⟩ := prime_spectrum_ideal_norm_exists_of_galois_lem (K := K) c'
  have hΛ : ∀ n : ℕ, (∀ ℓ ∈ T, ¬ ℓ ∣ n) →
      (ZetaLSeriesNs6.mvpoly_poly_eq_lem K').primeSpectrumIdealNormIdealDef n = ∑ χ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K K', (d χ).primeSpectrumIdealNormIdealDef n := by
    intro n hn
    rw [← sum_mem_of_ideal_lem_12 hr hab c c' hc' d hd T h_step_hyp_3134 n hn]
    unfold ZetaLSeriesNs6.primeSpectrumIdealNormIdealDef
    refine finsum_congr fun v => Finset.sum_congr rfl fun k hk => ?_
    split_ifs with h
    · have schemes_curves_mem_lem_272 : k ≠ 0 := by
        have := (Finset.mem_Icc.mp hk).1
        omega
      have hcop : IsCoprime v.asIdeal c'.modulus :=
        h_step_hyp_27538 v fun ℓ hℓ h_step_hyp_42908 => hn ℓ hℓ (by rw [← h]; exact dvd_pow h_step_hyp_42908 schemes_curves_mem_lem_272)
      rw [hp v.asIdeal v.ne_bot hcop]
      rfl
    · rfl
  choose f hfd hfeq using fun χ : Gal(K'/K) →* ℂˣ => complex_analytic_ne_zero_of_diff_lem hhk (d χ)
  choose A combinatoricsGraphDef_90 h_ne_zero_hyp_666 h_sum_mem_hyp_72 using fun χ : Gal(K'/K) →* ℂˣ => lseries_log_lt_of_diff_prime_lem (d χ) T h_prime_mem_hyp_6
  obtain ⟨A1, val_fld_3732, h_step_hyp_184, h_step_hyp_37564⟩ := lseries_log_lt_of_diff_prime_lem (ZetaLSeriesNs6.mvpoly_poly_eq_lem K') T h_prime_mem_hyp_6
  have hsum : ∀ χ : Gal(K'/K) →* ℂˣ, ∀ s : ℂ, 1 < s.re → LSeriesSummable
      (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then (d χ).primeSpectrumIdealNormIdealDef n / (Real.log n : ℂ) else 0) s := by
    intro χ s hs
    have hg : LSeriesSummable ((1 / (Real.log 2 : ℂ)) • (d χ).primeSpectrumIdealNormIdealDef) s :=
      (ZetaLSeriesNs6.lseries_prop_lem (d χ) hs).smul _
    refine Summable.of_norm_bounded (Summable.norm hg) fun n => LSeries.norm_term_le s ?_
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos one_lt_two
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rcases lt_or_ge n 2 with hn | hn
      · interval_cases n <;> simp <;> positivity
      · have diff_on_diff_exists_lem_8 : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos (by exact_mod_cast hn)
        rw [norm_div, norm_mul, norm_div, norm_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos polynomial_rings_mem_of_mvpoly_poly_lem_170, abs_of_pos (polynomial_rings_mem_of_mvpoly_poly_lem_170.trans_le diff_on_diff_exists_lem_8),
          one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) polynomial_rings_mem_of_mvpoly_poly_lem_170 diff_on_diff_exists_lem_8
    · rw [norm_zero]
      exact norm_nonneg _
  have coreArithmeticDef_2274 : ∀ s : ℂ, 1 < s.re →
      A1 s * dedekindZeta K' s = ∏ χ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K K', A χ s * f χ s := by
    intro s hs
    have h1 : ∀ χ : Gal(K'/K) →* ℂˣ, A χ s * f χ s = exp (LSeries
        (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then (d χ).primeSpectrumIdealNormIdealDef n / (Real.log n : ℂ) else 0) s) := by
      intro χ
      rw [hfeq χ s hs]
      simp only [coeff_ne_zero_of_val_lem χ, ↓reduceIte, one_mul]
      exact h_sum_mem_hyp_72 χ s hs
    rw [Finset.prod_congr rfl fun χ _ => h1 χ, ← Complex.exp_sum,
      ← LSeries_sum fun χ _ => hsum χ s hs, ← ZetaLSeriesNs6.dedekind_zeta_eq_lem_8 (K := K') s, h_step_hyp_37564 s hs]
    congr 2
    funext n
    rw [Finset.sum_apply]
    split_ifs with h
    · rw [hΛ n h, Finset.sum_div]
    · simp
  have hres := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K'
  have h_tendsto_hyp_66 : Tendsto (fun x : ℝ => A1 x) (𝓝[>] 1) (𝓝 (A1 1)) := by
    have := (val_fld_3732.continuous.comp continuous_ofReal).tendsto 1
    exact this.mono_left nhdsWithin_le_nhds
  have hL := h_tendsto_hyp_66.mul hres
  have hR : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * ∏ χ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K K', A χ x * f χ x)
      (𝓝[>] 1) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => ((x : ℂ) - 1) * ∏ χ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K K', A χ x * f χ x) :=
      (continuous_ofReal.sub continuous_const).mul (continuous_finsetProd _ fun χ _ =>
        ((combinatoricsGraphDef_90 χ).continuous.comp continuous_ofReal).mul ((hfd χ).continuous.comp continuous_ofReal))
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa using this
  have heq : (fun x : ℝ => A1 x * ((x - 1 : ℝ) * dedekindZeta K' x)) =ᶠ[𝓝[>] 1]
      (fun x : ℝ => ((x : ℂ) - 1) * ∏ χ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K K', A χ x * f χ x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← coreArithmeticDef_2274 x (by simpa using hx)]
    push_cast
    ring
  have hlim := tendsto_nhds_unique_of_eventuallyEq (by simpa using hL) hR heq
  rcases mul_eq_zero.mp hlim with h | h
  · exact h_step_hyp_184 _ (by simp) h
  · exact dedekindZeta_residue_ne_zero K' (by exact_mod_cast h)

end

end Deduction.WittSubspaceNs668
