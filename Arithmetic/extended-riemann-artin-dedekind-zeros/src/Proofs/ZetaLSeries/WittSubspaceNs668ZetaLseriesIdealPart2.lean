import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.ZetaLSeries.DeductionIdealCoeffSum
import Proofs.ZetaLSeries.WittSubspaceNs668PrimeSpectrumIdeal
import Proofs.ZetaLSeries.WittSubspaceNs668DiffEq106

namespace Deduction.WittSubspaceNs668

open NumberField NumberField.InfinitePlace Complex Filter Topology

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem zeta_lseries_prop_of_ideal_lem (hhk : DiffNormStruct) (c d : ZetaLSeriesNs6 K) (a : Ideal (𝓞 K))
    (ha : a ≠ ⊥) (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → c.toFun p = d.toFun p)
    (hc : c.IdealSuppSchemeStruct) : d.IdealSuppSchemeStruct := by
  classical
  by_contra hd
  set T : Finset ℕ := (Ideal.absNorm (a * c.modulus)).primeFactors with h_step_hyp_60652
  have hT : ∀ ℓ ∈ T, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have val_fld_4070 : Ideal.absNorm (a * c.modulus) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact mul_ne_zero ha c.val_fld_6644
  have zmodDef_48 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (∀ ℓ ∈ T, ¬ ℓ ∣ Ideal.absNorm v.asIdeal) → d.toFun v.asIdeal = 1 := by
    intro v core_arithmetic_eq_lem_15176
    have hmax : v.asIdeal.IsMaximal := v.isMaximal
    have hnle : ¬ a * c.modulus ≤ v.asIdeal := by
      intro hle
      have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
      have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
        rw [Ne, Ideal.absNorm_eq_one_iff]
        exact v.isPrime.ne_top
      have hmem : (Ideal.absNorm v.asIdeal).minFac ∈ T :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne1, (Nat.minFac_dvd _).trans hdvd, val_fld_4070⟩
      exact core_arithmetic_eq_lem_15176 _ hmem (Nat.minFac_dvd _)
    have hna : ¬ a ≤ v.asIdeal := fun hle => hnle (Ideal.mul_le_left.trans hle)
    have hnm : ¬ c.modulus ≤ v.asIdeal := fun hle => hnle (Ideal.mul_le_right.trans hle)
    have hcop : IsCoprime v.asIdeal c.modulus :=
      Ideal.isCoprime_iff_sup_eq.mpr
        (hmax.out.2 _ (lt_of_le_of_ne le_sup_left fun e => hnm (le_sup_right.trans e.ge)))
    rw [← h v.asIdeal hmax hna]
    exact hc v.asIdeal v.ne_bot hcop
  have hvm : ∀ n : ℕ, (∀ ℓ ∈ T, ¬ ℓ ∣ n) → d.primeSpectrumIdealNormIdealDef n = (ZetaLSeriesNs6.mvpoly_poly_eq_lem K).primeSpectrumIdealNormIdealDef n := by
    intro n hn
    unfold ZetaLSeriesNs6.primeSpectrumIdealNormIdealDef
    refine finsum_congr fun v => Finset.sum_congr rfl fun k hk => ?_
    by_cases h_step_hyp_11634 : Ideal.absNorm v.asIdeal ^ k = n
    · have schemes_curves_mem_lem_272 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have core_arithmetic_eq_lem_15176 : ∀ ℓ ∈ T, ¬ ℓ ∣ Ideal.absNorm v.asIdeal := fun ℓ hℓ hdvd =>
        hn ℓ hℓ (by rw [← h_step_hyp_11634]; exact dvd_pow hdvd (by omega))
      rw [if_pos h_step_hyp_11634, if_pos h_step_hyp_11634, zmodDef_48 v core_arithmetic_eq_lem_15176]
      rfl
    · rw [if_neg h_step_hyp_11634, if_neg h_step_hyp_11634]
  obtain ⟨MatrixLinearNs2008, hAdd, -, combinatoricsGraphDef_90⟩ := lseries_log_lt_of_diff_prime_lem d T hT
  obtain ⟨A1, val_fld_3732, h_step_hyp_27952, hA1⟩ := lseries_log_lt_of_diff_prime_lem (ZetaLSeriesNs6.mvpoly_poly_eq_lem K) T hT
  have h_finrank_le_hyp_28 : ∀ s : ℂ, 1 < s.re → MatrixLinearNs2008 s * d.lseriesCoeffDef s = A1 s * dedekindZeta K s := by
    intro s hs
    rw [combinatoricsGraphDef_90 s hs, ← ZetaLSeriesNs6.dedekind_zeta_eq_lem_8 (K := K) s, hA1 s hs]
    congr 2
    funext n
    by_cases hn : ∀ ℓ ∈ T, ¬ ℓ ∣ n
    · rw [if_pos hn, if_pos hn, hvm n hn]
    · rw [if_neg hn, if_neg hn]
  obtain ⟨f, hfd, hf⟩ := complex_analytic_ne_zero_of_diff_lem hhk d
  have hf' : ∀ s : ℂ, 1 < s.re → f s = d.lseriesCoeffDef s := fun s hs => by
    rw [hf s hs, if_neg hd, one_mul]
  have hcont : Continuous (fun x : ℝ => ((x : ℂ) - 1) * (MatrixLinearNs2008 x * f x)) :=
    (continuous_ofReal.sub continuous_const).mul
      ((hAdd.continuous.comp continuous_ofReal).mul (hfd.continuous.comp continuous_ofReal))
  have h0 : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * (MatrixLinearNs2008 x * f x)) (𝓝[>] 1) (𝓝 0) := by
    convert (hcont.tendsto 1).mono_left nhdsWithin_le_nhds using 2
    simp
  have h_tendsto_hyp_60 : Tendsto (fun x : ℝ => A1 x) (𝓝[>] 1) (𝓝 (A1 1)) := by
    convert ((val_fld_3732.continuous.comp continuous_ofReal).tendsto 1).mono_left nhdsWithin_le_nhds
      using 2 <;> simp [Function.comp_def]
  have h1 : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * (MatrixLinearNs2008 x * f x)) (𝓝[>] 1)
      (𝓝 (A1 1 * (dedekindZeta_residue K : ℂ))) := by
    refine (h_tendsto_hyp_60.mul (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 1 < (x : ℂ).re := by simpa using hx
    rw [hf' x hx', h_finrank_le_hyp_28 x hx']
    ring
  have heq := tendsto_nhds_unique h0 h1
  exact mul_ne_zero (h_step_hyp_27952 1 (by simp)) (ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
    heq.symm

theorem zeta_lseries_iff_of_ideal_lem (hhk : DiffNormStruct) {c d : ZetaLSeriesNs6 K} (a : Ideal (𝓞 K))
    (ha : a ≠ ⊥) (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → c.toFun p = d.toFun p) :
    c.IdealSuppSchemeStruct ↔ d.IdealSuppSchemeStruct :=
  ⟨zeta_lseries_prop_of_ideal_lem hhk c d a ha h,
    zeta_lseries_prop_of_ideal_lem hhk d c a ha fun p hp hap => (h p hp hap).symm⟩

end

end Deduction.WittSubspaceNs668
