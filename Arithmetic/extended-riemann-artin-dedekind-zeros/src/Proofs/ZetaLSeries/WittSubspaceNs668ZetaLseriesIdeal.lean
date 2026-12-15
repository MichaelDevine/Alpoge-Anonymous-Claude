import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ZetaLSeries.WittSubspaceNs668ZetaLseries
import Proofs.ZetaLSeries.WittSubspaceNs668PrimeSpectrumIdeal
import Proofs.ZetaLSeries.WittSubspaceNs668DiffEq106
import Proofs.ZetaLSeries.WittSubspaceNs668ZetaLseriesIdealPart2

namespace Deduction.WittSubspaceNs668

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem zeta_lseries_prop_of_ideal_lem_6 (hhk : DiffNormStruct) {c d : ZetaLSeriesNs6 K} (a : Ideal (𝓞 K))
    (ha : a ≠ ⊥) (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → c.toFun p = d.toFun p)
    {M : Type} [Field M] [NumberField M] (hd : IsZetaLseriesPropPred d M) : IsZetaLseriesPropPred c M := by
  obtain ⟨f, E, g, hf, hE, hg, hfeq, h_nat_deg_ne_zero_hyp_8, coreArithmeticDef_2274⟩ := hd
  set T : Finset ℕ := (Ideal.absNorm a).primeFactors with h_step_hyp_60652
  have hT : ∀ ℓ ∈ T, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have h_step_hyp_62530 : Ideal.absNorm a ≠ 0 := fun h0 => ha (Ideal.absNorm_eq_zero_iff.mp h0)
  have hvm : ∀ n : ℕ, (∀ ℓ ∈ T, ¬ ℓ ∣ n) → c.primeSpectrumIdealNormIdealDef n = d.primeSpectrumIdealNormIdealDef n := by
    intro n hn
    unfold ZetaLSeriesNs6.primeSpectrumIdealNormIdealDef
    refine finsum_congr (fun v => Finset.sum_congr rfl (fun k hk => ?_))
    split_ifs with h_step_hyp_11634
    · have schemes_curves_mem_lem_272 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hnot : ¬ a ≤ v.asIdeal := by
        intro hle
        have hdvd : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm a := Ideal.absNorm_dvd_absNorm_of_le hle
        have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
          intro h1
          exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
        obtain ⟨p, hp, h_step_hyp_45388⟩ := Nat.exists_prime_and_dvd hne1
        have hpT : p ∈ T := Nat.mem_primeFactors.mpr ⟨hp, h_step_hyp_45388.trans hdvd, h_step_hyp_62530⟩
        apply hn p hpT
        rw [← h_step_hyp_11634]
        exact h_step_hyp_45388.trans (dvd_pow_self _ (by omega))
      rw [h v.asIdeal v.isMaximal hnot]
    · rfl
  obtain ⟨MatrixLinearNs2194, h_step_hyp_34548, h_step_hyp_7678, h_step_hyp_43152⟩ := Deduction.WittSubspaceNs668.lseries_log_lt_of_diff_prime_lem c T hT
  obtain ⟨MatrixLinearNs2008, combinatoricsGraphDef_90, h_step_hyp_20322, h_step_hyp_2920⟩ := Deduction.WittSubspaceNs668.lseries_log_lt_of_diff_prime_lem d T hT
  have hS : (fun n : ℕ ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.primeSpectrumIdealNormIdealDef n / (Real.log n : ℂ) else 0) =
      (fun n : ℕ ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then d.primeSpectrumIdealNormIdealDef n / (Real.log n : ℂ) else 0) := by
    funext n
    split_ifs with hn
    · rw [hvm n hn]
    · rfl
  have h_le_hyp_11758 : ∀ s : ℂ, 1 < s.re → MatrixLinearNs2194 s * c.lseriesCoeffDef s = MatrixLinearNs2008 s * d.lseriesCoeffDef s := by
    intro s hs
    rw [h_step_hyp_43152 s hs, h_step_hyp_2920 s hs, hS]
  have hP : c.IdealSuppSchemeStruct ↔ d.IdealSuppSchemeStruct := Deduction.WittSubspaceNs668.zeta_lseries_iff_of_ideal_lem hhk a ha h
  obtain ⟨linear_recurrence_eq_zero_of_submodule_matrix_lem_4, hfc, h_step_hyp_34068⟩ := Deduction.WittSubspaceNs668.complex_analytic_ne_zero_of_diff_lem hhk c
  classical
  refine ⟨linear_recurrence_eq_zero_of_submodule_matrix_lem_4, fun s ↦ MatrixLinearNs2008 s * E s, fun s ↦ MatrixLinearNs2194 s * g s, hfc, combinatoricsGraphDef_90.mul hE, h_step_hyp_34548.mul hg, h_step_hyp_34068, ?_, ?_⟩
  · intro s hs
    exact mul_ne_zero (h_step_hyp_20322 s hs) (h_nat_deg_ne_zero_hyp_8 s hs)
  · intro s hs
    have hpr : (if c.IdealSuppSchemeStruct then s - 1 else 1) = (if d.IdealSuppSchemeStruct then s - 1 else 1) := by
      by_cases hc : c.IdealSuppSchemeStruct
      · simp [hc, hP.mp hc]
      · simp [hc, mt hP.mpr hc]
    have h1 := coreArithmeticDef_2274 s hs
    have h2 := h_le_hyp_11758 s hs
    have h3 := h_step_hyp_34068 s hs
    have h4 := hfeq s hs
    calc linear_recurrence_eq_zero_of_submodule_matrix_lem_4 s * (MatrixLinearNs2194 s * g s) = (if c.IdealSuppSchemeStruct then s - 1 else 1) * (MatrixLinearNs2194 s * c.lseriesCoeffDef s) * g s := by
          rw [h3]; ring
      _ = (if d.IdealSuppSchemeStruct then s - 1 else 1) * (MatrixLinearNs2008 s * d.lseriesCoeffDef s) * g s := by rw [hpr, h2]
      _ = MatrixLinearNs2008 s * (f s * g s) := by rw [h4]; ring
      _ = MatrixLinearNs2008 s * E s * ((s - 1) * dedekindZeta M s) := by rw [h1]; ring

end

end Deduction.WittSubspaceNs668
