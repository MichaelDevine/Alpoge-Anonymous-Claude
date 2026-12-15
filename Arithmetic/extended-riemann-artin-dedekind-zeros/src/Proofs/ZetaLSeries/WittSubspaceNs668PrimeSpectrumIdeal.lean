import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.ZetaLSeries.DeductionLseriesNormLe
import Proofs.WittSubspace.DeductionPrimeSpectrumIdealPart2

namespace Deduction.WittSubspaceNs668

open NumberField NumberField.InfinitePlace Complex IsDedekindDomain

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private def IsPrimeSpectrumIdealNormIdealLePred (c : ZetaLSeriesNs6 K) (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) : ℂ :=
  (∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n then
      c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) / (Real.log n : ℂ)

private theorem ideal_norm_ideal_le_of_fin_place_lem_14 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, hpf⟩ := ZetaLSeriesNs2.ideal_norm_ideal_lt_of_prime_spectrum_lem_6 v
  rw [hpf]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)

private theorem ideal_norm_ideal_lt_of_prime_spectrum_lem_14 (c : ZetaLSeriesNs6 K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ)
    (hs : 0 < s.re) : ‖c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  have hq := ideal_norm_ideal_le_of_fin_place_lem_14 v
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  have h1 : ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal))
      (by linarith)
  calc _ ≤ 1 * ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (c.norm_le_one _) (by positivity)
    _ < 1 := by rw [one_mul]; exact h1

private theorem ideal_norm_ideal_ne_zero_of_prime_spectrum_lem_10 (c : ZetaLSeriesNs6 K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ)
    (hs : 0 < s.re) : 1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have := ideal_norm_ideal_lt_of_prime_spectrum_lem_14 c v s hs
  rw [← sub_eq_zero.mp h, norm_one] at this
  exact lt_irrefl _ this

private theorem lseries_ideal_norm_eq_of_prime_spectrum_lem_2 (c : ZetaLSeriesNs6 K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) (k : ℕ) :
    LSeries.term (IsPrimeSpectrumIdealNormIdealLePred c v) s (Ideal.absNorm v.asIdeal ^ k) =
      (c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ k / k := by
  have hq := ideal_norm_ideal_le_of_fin_place_lem_14 v
  rw [LSeries.term_def₀ (by simp [IsPrimeSpectrumIdealNormIdealLePred])]
  rcases k with _ | m
  · simp [IsPrimeSpectrumIdealNormIdealLePred]
  · have hsum : (∑ j ∈ Finset.Icc 1 (Ideal.absNorm v.asIdeal ^ (m + 1)),
        if Ideal.absNorm v.asIdeal ^ j = Ideal.absNorm v.asIdeal ^ (m + 1) then
          c.toFun v.asIdeal ^ j * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) =
        c.toFun v.asIdeal ^ (m + 1) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) := by
      rw [Finset.sum_eq_single (m + 1)]
      · simp
      · intro b _ hb
        rw [ite_eq_right_iff]
        intro h
        exact absurd (Nat.pow_right_injective hq h) hb
      · intro h
        exfalso
        apply h
        rw [Finset.mem_Icc]
        exact ⟨by omega, (Nat.lt_pow_self (by omega)).le⟩
    have diff_on_diff_exists_lem_8 : (Real.log ((Ideal.absNorm v.asIdeal ^ (m + 1) : ℕ) : ℝ) : ℂ) =
        ((m : ℂ) + 1) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      ring
    have hlq : (Real.log (Ideal.absNorm v.asIdeal) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact (Real.log_pos (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal))).ne'
    have hcp : ((Ideal.absNorm v.asIdeal ^ (m + 1) : ℕ) : ℂ) ^ (-s) =
        ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ (m + 1) := by
      rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
    rw [IsPrimeSpectrumIdealNormIdealLePred, hsum, diff_on_diff_exists_lem_8, hcp, mul_pow, Nat.cast_succ]
    have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    field_simp

private theorem lseries_ideal_norm_eq_of_prime_spectrum_lem (c : ZetaLSeriesNs6 K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ)
    (hs : 0 < s.re) : LSeriesSummable (IsPrimeSpectrumIdealNormIdealLePred c v) s ∧
      LSeries (IsPrimeSpectrumIdealNormIdealLePred c v) s =
        -Complex.log (1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  have hq := ideal_norm_ideal_le_of_fin_place_lem_14 v
  have hinj : Function.Injective (fun k : ℕ ↦ Ideal.absNorm v.asIdeal ^ k) :=
    Nat.pow_right_injective hq
  have hsupp : ∀ n ∉ Set.range (fun k : ℕ ↦ Ideal.absNorm v.asIdeal ^ k),
      LSeries.term (IsPrimeSpectrumIdealNormIdealLePred c v) s n = 0 := by
    intro n hn
    rw [LSeries.term_def₀ (by simp [IsPrimeSpectrumIdealNormIdealLePred]), IsPrimeSpectrumIdealNormIdealLePred, Finset.sum_eq_zero, zero_div, zero_mul]
    intro j _
    rw [ite_eq_right_iff]
    intro h
    exact absurd ⟨j, h⟩ hn
  have hcomp : (LSeries.term (IsPrimeSpectrumIdealNormIdealLePred c v) s) ∘ (fun k : ℕ ↦ Ideal.absNorm v.asIdeal ^ k) =
      fun k : ℕ ↦ (c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ k / k :=
    funext (lseries_ideal_norm_eq_of_prime_spectrum_lem_2 c v s)
  have hz := Complex.hasSum_taylorSeries_neg_log (ideal_norm_ideal_lt_of_prime_spectrum_lem_14 c v s hs)
  rw [← hcomp] at hz
  refine ⟨(hinj.summable_iff hsupp).mp hz.summable, ?_⟩
  rw [LSeries, ← hinj.tsum_eq (fun n hn ↦ ?_)]
  · exact hz.tsum_eq
  · by_contra h
    exact hn (hsupp n h)

private theorem log_sum_mem_of_prime_spectrum_ideal_norm_lem (c : ZetaLSeriesNs6 K) (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime)
    (P : Finset (HeightOneSpectrum (𝓞 K)))
    (hP : ∀ v, v ∈ P ↔ ∃ ℓ ∈ T, ℓ ∣ Ideal.absNorm v.asIdeal) (n : ℕ) :
    (if ∀ ℓ ∈ T, ¬ ℓ ∣ n then 0 else c.primeSpectrumIdealNormIdealDef n / (Real.log n : ℂ)) =
      ∑ v ∈ P, IsPrimeSpectrumIdealNormIdealLePred c v n := by
  split_ifs with H
  · symm
    refine Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 ↦ ?_
    obtain ⟨ℓ, h_le_hyp_1288, h_step_hyp_8132⟩ := (hP v).1 core_arithmetic_eq_lem_15176
    rw [IsPrimeSpectrumIdealNormIdealLePred, Finset.sum_eq_zero, zero_div]
    intro k hk
    rw [ite_eq_right_iff]
    intro hk'
    have schemes_curves_mem_lem_272 := (Finset.mem_Icc.1 hk).1
    exact absurd (hk' ▸ dvd_pow h_step_hyp_8132 (by omega)) (H ℓ h_le_hyp_1288)
  · push Not at H
    obtain ⟨ℓ, h_le_hyp_1288, h_step_hyp_25188⟩ := H
    rw [ZetaLSeriesNs6.primeSpectrumIdealNormIdealDef, finsum_eq_sum_of_support_subset _ (s := P) ?_, Finset.sum_div]
    · rfl
    intro v core_arithmetic_eq_lem_15176
    rw [Function.mem_support] at core_arithmetic_eq_lem_15176
    obtain ⟨k, hk, core_arithmetic_exists_lem_758⟩ := Finset.exists_ne_zero_of_sum_ne_zero core_arithmetic_eq_lem_15176
    have matrix_linear_eq_lem_14132 : Ideal.absNorm v.asIdeal ^ k = n := by
      by_contra h
      exact core_arithmetic_exists_lem_758 (by simp [h])
    rw [Finset.mem_coe, hP]
    obtain ⟨p, f, hp, hf, hpf⟩ := ZetaLSeriesNs2.ideal_norm_ideal_lt_of_prime_spectrum_lem_6 v
    have h1 : ℓ ∣ (p ^ f) ^ k := by rw [← hpf, matrix_linear_eq_lem_14132]; exact h_step_hyp_25188
    have combinatorics_graph_ne_zero_lem_98 : ℓ = p :=
      (Nat.prime_dvd_prime_iff_eq (hT ℓ h_le_hyp_1288) hp).1
        ((hT ℓ h_le_hyp_1288).dvd_of_dvd_pow ((hT ℓ h_le_hyp_1288).dvd_of_dvd_pow h1))
    refine ⟨ℓ, h_le_hyp_1288, ?_⟩
    rw [hpf, combinatorics_graph_ne_zero_lem_98]
    exact dvd_pow_self p hf.ne'

private theorem lseries_log_prop_lem_4 (c : ZetaLSeriesNs6 K) (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ c.primeSpectrumIdealNormIdealDef n / (Real.log n : ℂ)) s := by
  have hΛ : Summable fun n ↦ ‖LSeries.term c.primeSpectrumIdealNormIdealDef s n‖ :=
    summable_norm_iff.mpr (c.lseries_prop_lem hs)
  show Summable (LSeries.term _ s)
  refine Summable.of_norm_bounded (hΛ.div_const (Real.log 2)) fun n ↦ ?_
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp [LSeries.term]
    all_goals positivity
  · have core_arithmetic_le_lem_1142 : n ≠ 0 := by omega
    rw [LSeries.term_of_ne_zero core_arithmetic_le_lem_1142, LSeries.term_of_ne_zero core_arithmetic_le_lem_1142]
    have h_log_lt_hyp_10 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    rw [show c.primeSpectrumIdealNormIdealDef n        / (Real.log n : ℂ) / (n : ℂ) ^ s =
      (c.primeSpectrumIdealNormIdealDef n / (n         : ℂ) ^ s) * ((Real.log n : ℝ) : ℂ)⁻¹ by ring]
    rw [norm_mul, norm_inv,     Complex.norm_real, Real.norm_of_nonneg h_log_lt_hyp_10.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.log_pos (by norm_num)) polynomial_rings_mem_of_mvpoly_poly_lem_170) (norm_nonneg _)

theorem lseries_log_lt_of_diff_prime_lem (c : ZetaLSeriesNs6 K) (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧ (∀ s : ℂ, 0 < s.re → A s ≠ 0) ∧
      ∀ s : ℂ, 1 < s.re → A s * c.lseriesCoeffDef s =
        exp (LSeries (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.primeSpectrumIdealNormIdealDef n / (Real.log n : ℂ) else 0)
          s) := by
  classical
  have hfin : {v : HeightOneSpectrum (𝓞 K) | ∃ ℓ ∈ T, ℓ ∣ Ideal.absNorm v.asIdeal}.Finite := by
    refine Set.Finite.subset (T.finite_toSet.biUnion
      (t := fun ℓ ↦ {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ Ideal.span {(ℓ : 𝓞 K)}})
      fun ℓ hℓ ↦ Ideal.finite_factors (by simp [(hT ℓ hℓ).ne_zero])) ?_
    rintro v ⟨ℓ, h_le_hyp_1288, h_step_hyp_8132⟩
    simp only [Set.mem_iUnion]
    refine ⟨ℓ, h_le_hyp_1288, ?_⟩
    show v.asIdeal ∣ Ideal.span {(ℓ : 𝓞 K)}
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    obtain ⟨p, f, hp, hf, hpf⟩ := ZetaLSeriesNs2.ideal_norm_ideal_lt_of_prime_spectrum_lem_6 v
    have combinatorics_graph_ne_zero_lem_98 : ℓ = p := (Nat.prime_dvd_prime_iff_eq (hT ℓ h_le_hyp_1288) hp).1
      ((hT ℓ h_le_hyp_1288).dvd_of_dvd_pow (hpf ▸ h_step_hyp_8132))
    have hmem := Ideal.absNorm_mem v.asIdeal
    rw [hpf, Nat.cast_pow] at hmem
    rw [combinatorics_graph_ne_zero_lem_98]
    exact v.isPrime.mem_of_pow_mem f hmem
  set P := hfin.toFinset with h_step_hyp_50862
  have hP : ∀ v, v ∈ P ↔ ∃ ℓ ∈ T, ℓ ∣ Ideal.absNorm v.asIdeal := fun v ↦ by
    rw [h_step_hyp_50862, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨fun s ↦ ∏ v ∈ P, (1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)),
    ?_, ?_, ?_⟩
  · refine Differentiable.fun_finsetProd fun v _ ↦ ?_
    have polynomial_rings_eq_lem_1442 : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by
      have := ideal_norm_ideal_le_of_fin_place_lem_14 v
      exact_mod_cast (by omega : Ideal.absNorm v.asIdeal ≠ 0)
    exact (differentiable_const _).sub
      ((differentiable_const _).mul (differentiable_id.neg.const_cpow (Or.inl polynomial_rings_eq_lem_1442)))
  · intro s hs
    exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ ideal_norm_ideal_ne_zero_of_prime_spectrum_lem_10 c v s hs
  · intro s hs
    have hs0 : 0 < s.re := by linarith
    rw [c.lseries_log_eq_lem_2 hs]
    have artin_galois_exists_lem_314 := lseries_log_prop_lem_4 c s hs
    have h_lseries_mem_hyp : ∀ v ∈ P, LSeriesSummable (IsPrimeSpectrumIdealNormIdealLePred c v) s :=
      fun v _ ↦ (lseries_ideal_norm_eq_of_prime_spectrum_lem c v s hs0).1
    have hrS : LSeriesSummable (∑ v ∈ P, IsPrimeSpectrumIdealNormIdealLePred c v) s := LSeriesSummable.sum h_lseries_mem_hyp
    have hfg : (fun n ↦ c.primeSpectrumIdealNormIdealDef n / (Real.log n : ℂ)) =
        (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.primeSpectrumIdealNormIdealDef n / (Real.log n : ℂ) else 0) +
          ∑ v ∈ P, IsPrimeSpectrumIdealNormIdealLePred c v := by
      funext n
      rw [Pi.add_apply, Finset.sum_apply, ← log_sum_mem_of_prime_spectrum_ideal_norm_lem c T hT P hP n]
      split_ifs <;> simp
    have h_step_hyp_2866 : LSeriesSummable
        (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.primeSpectrumIdealNormIdealDef n / (Real.log n : ℂ) else 0) s := by
      have := artin_galois_exists_lem_314.sub hrS
      rw [hfg, add_sub_cancel_right] at this
      exact this
    rw [hfg, LSeries_add h_step_hyp_2866 hrS, LSeries_sum h_lseries_mem_hyp, Complex.exp_add, Complex.exp_sum]
    have hloc : ∀ v ∈ P, exp (LSeries (IsPrimeSpectrumIdealNormIdealLePred c v) s) =
        (1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ := by
      intro v _
      rw [(lseries_ideal_norm_eq_of_prime_spectrum_lem c v s hs0).2, Complex.exp_neg, Complex.exp_log
        (ideal_norm_ideal_ne_zero_of_prime_spectrum_lem_10 c v s hs0)]
    rw [Finset.prod_congr rfl hloc, mul_left_comm, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun v _ ↦ mul_inv_cancel₀ (ideal_norm_ideal_ne_zero_of_prime_spectrum_lem_10 c v s hs0), mul_one]

end

end Deduction.WittSubspaceNs668
