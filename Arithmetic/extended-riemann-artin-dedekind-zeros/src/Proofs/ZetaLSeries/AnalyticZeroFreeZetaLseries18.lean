module

public import Proofs.ZetaLSeries.AnalyticZeroFreeDedekindZetaPrime
public import Proofs.ArtinGalois.AnalyticZeroFreeArtinGaloisEq

@[expose] public section

namespace AnalyticZeroFree

open Real Filter Topology NumberField

variable (L : Type*) [Field L] [NumberField L]

open scoped Classical in
noncomputable def zetaLseriesDef_18 (ε : ℝ) (n : ℕ) : ℝ :=
  if n ∈ primeAbsDef_8 L then (n : ℝ) ^ (-(1 + ε)) else 0

noncomputable def discrPrimeDef (ε : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then (idealNormIdealPrimeDef L n : ℝ) * (n : ℝ) ^ (-(1 + ε)) else 0

theorem zeta_lseries_le_of_discr_lem {n : ℕ} (hd : (n : ℤ) ∣ discr L) : n ∉ primeAbsDef_8 L := by
  rintro ⟨_, h⟩
  simp [idealDiscrPrimeDef, hd] at h

theorem zeta_lseries_le_lem_44 (ε : ℝ) (n : ℕ) : 0 ≤ zetaLseriesDef_18 L ε n := by
  unfold zetaLseriesDef_18
  split_ifs <;> positivity

theorem prime_sum_lt_lem {ε : ℝ} (hε : 0 < ε) : Summable (zetaLseriesDef_18 L ε) := by
  refine Summable.of_nonneg_of_le (zeta_lseries_le_lem_44 L ε) (fun n => ?_)
    (Real.summable_nat_rpow.mpr (by linarith : -(1 + ε) < -1))
  unfold zetaLseriesDef_18
  split_ifs
  · exact le_rfl
  · positivity

theorem prime_prop_of_sum_lem (ε : ℝ) :
    ((∑' n, discrPrimeDef L ε n : ℝ) : ℂ) =
      ∑' p : Nat.Primes, (idealNormIdealPrimeDef L p : ℂ) * (p : ℂ) ^ (-((1 + ε : ℝ) : ℂ)) := by
  have h1 : ∑' n, discrPrimeDef L ε n =
      ∑' p : Nat.Primes, (idealNormIdealPrimeDef L p : ℝ) * (p : ℝ) ^ (-(1 + ε)) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | n.Prime})
      (fun n hn => by
        by_contra h
        simp only [Set.mem_ofPred_eq] at h
        exact hn (by simp [discrPrimeDef, h]))]
    exact tsum_congr fun p => by simp [discrPrimeDef, show Nat.Prime (p : ℕ) from p.2]
  rw [h1, Complex.ofReal_tsum]
  refine tsum_congr fun p => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  ring_nf

noncomputable def IsDiscrPrimeIffPred2 : Finset ℕ :=
  (discr L).natAbs.primeFactors

theorem galois_discr_finrank_iff_lem {n : ℕ} : n ∈ IsDiscrPrimeIffPred2 L ↔ n.Prime ∧ (n : ℤ) ∣ discr L := by
  rw [IsDiscrPrimeIffPred2, Nat.mem_primeFactors, Int.ofNat_dvd_left]
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, Int.natAbs_ne_zero.mpr (discr_ne_zero L)⟩

open scoped Classical in
theorem finrank_mem_of_galois_lem [IsGalois ℚ L] (ε : ℝ) (n : ℕ) :
    discrPrimeDef L ε n = Module.finrank ℚ L * zetaLseriesDef_18 L ε n +
      if n ∈ IsDiscrPrimeIffPred2 L then discrPrimeDef L ε n else 0 := by
  by_cases hD : n ∈ IsDiscrPrimeIffPred2 L
  · have hs := zeta_lseries_le_of_discr_lem L ((galois_discr_finrank_iff_lem L).1 hD).2
    simp [zetaLseriesDef_18, hs, hD]
  · simp only [hD, ↓reduceIte, add_zero]
    by_cases hp : n.Prime
    · have hd : ¬ (n : ℤ) ∣ discr L := fun h => hD ((galois_discr_finrank_iff_lem L).2 ⟨hp, h⟩)
      simp only [discrPrimeDef, hp, ↓reduceIte, finrank_mem_of_discr_prime_lem L hp hd, zetaLseriesDef_18]
      split_ifs <;> simp
    · have hs : n ∉ primeAbsDef_8 L := fun h => hp h.1
      simp [discrPrimeDef, zetaLseriesDef_18, hp, hs]

theorem zeta_lseries_le_lem_18 (ε : ℝ) (n : ℕ) : 0 ≤ discrPrimeDef L ε n := by
  unfold discrPrimeDef
  split_ifs <;> positivity

theorem zeta_lseries_le_lem_40 {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    discrPrimeDef L ε n ≤ idealNormIdealPrimeDef L n := by
  unfold discrPrimeDef
  split_ifs with hp
  · have h1 : (n : ℝ) ^ (-(1 + ε)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by linarith)
    calc (idealNormIdealPrimeDef L n : ℝ) * (n : ℝ) ^ (-(1 + ε)) ≤ (idealNormIdealPrimeDef L n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = idealNormIdealPrimeDef L n := mul_one _
  · exact Nat.cast_nonneg _

open scoped Classical in
theorem finrank_sum_mem_of_galois_lem [IsGalois ℚ L] {ε : ℝ} (hε : 0 < ε) :
    ∑' n, discrPrimeDef L ε n =
      Module.finrank ℚ L * ∑' n, zetaLseriesDef_18 L ε n + ∑ n ∈ IsDiscrPrimeIffPred2 L, discrPrimeDef L ε n := by
  have hfin : ∀ n ∉ IsDiscrPrimeIffPred2 L,
      (if n ∈ IsDiscrPrimeIffPred2 L then discrPrimeDef L ε n else 0) = 0 := fun n hn => by simp [hn]
  rw [tsum_congr (finrank_mem_of_galois_lem L ε), Summable.tsum_add ((prime_sum_lt_lem L hε).mul_left _)
    (summable_of_ne_finset_zero hfin), tsum_mul_left, tsum_eq_sum hfin]
  congr 1
  exact Finset.sum_congr rfl fun n hn => by simp [hn]

theorem finrank_log_eventually_of_galois_lem [IsGalois ℚ L] :
    ∃ K : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |Module.finrank ℚ L * ∑' n, zetaLseriesDef_18 L ε n - Real.log (1 / ε)| ≤ K := by
  obtain ⟨h, hh, heq⟩ := dedekind_zeta_prime_lt_of_diff_on_diff_lem L
  set ρ : ℝ := ‖((dedekindZeta_residue L : ℝ) : ℂ)‖ with h_step_hyp_49854
  have hρ : ρ ≠ 0 := by
    rw [h_step_hyp_49854, Complex.norm_real]
    exact norm_ne_zero_iff.mpr (dedekindZeta_residue_ne_zero L)
  set K' : ℝ := ∑ n ∈ IsDiscrPrimeIffPred2 L, (idealNormIdealPrimeDef L n : ℝ) with hK'
  have hopen : IsOpen {w : ℂ | 1 / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have h_step_hyp_17194 : ContinuousAt h 1 :=
    (hh.differentiableAt (hopen.mem_nhds (show (1 : ℝ) / 2 < (1 : ℂ).re by
      rw [Complex.one_re]; norm_num))).continuousAt
  have hw : Tendsto (fun ε : ℝ => ((1 + ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (1 : ℂ)) :=
    ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).tendsto' 0 1
      (by simp)).mono_left nhdsWithin_le_nhds
  have hw1 : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_const.add continuous_id).tendsto' 0 1 (by simp)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      show 1 < 1 + ε
      have : (0 : ℝ) < ε := hε
      linarith
  have hres := ((Real.continuousAt_log hρ).tendsto.comp
    ((tendsto_sub_one_mul_dedekindZeta_nhdsGT L).comp hw1).norm)
  have h_step_hyp_54514 := (Metric.tendsto_nhds.mp hres) 1 one_pos
  have h_step_hyp_26740 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖h ((1 + ε : ℝ) : ℂ)‖ < ‖h 1‖ + 1 :=
    hw.eventually (h_step_hyp_17194.norm.eventually (eventually_lt_nhds (by linarith)))
  refine ⟨(|Real.log ρ| + 1) + (‖h 1‖ + 1) + K', ?_⟩
  filter_upwards [h_step_hyp_54514, h_step_hyp_26740, self_mem_nhdsWithin] with ε hl hb hε
  have hε0 : (0 : ℝ) < ε := hε
  set w : ℂ := ((1 + ε : ℝ) : ℂ) with h_step_hyp_24272
  have core_arithmetic_eq_of_has_deriv_lem_2 : 1 < w.re := by
    rw [h_step_hyp_24272, Complex.ofReal_re]
    linarith
  set S := ∑' n, discrPrimeDef L ε n with hS
  have hnorm : ‖dedekindZeta L w‖ = Real.exp (S + (h w).re) := by
    rw [heq w core_arithmetic_eq_of_has_deriv_lem_2, ← prime_prop_of_sum_lem, Complex.norm_exp, Complex.add_re,
      Complex.ofReal_re]
  have h_step_hyp_13012 : Real.log ‖dedekindZeta L w‖ = S + (h w).re := by
    rw [hnorm, Real.log_exp]
  have hpos : 0 < ‖dedekindZeta L w‖ := by
    rw [hnorm]
    exact Real.exp_pos _
  have hl' : |Real.log ε + Real.log ‖dedekindZeta L w‖ - Real.log ρ| < 1 := by
    have e : ‖(((1 + ε : ℝ) : ℂ) - 1) * dedekindZeta L w‖ = ε * ‖dedekindZeta L w‖ := by
      rw [norm_mul]
      congr 1
      rw [show ((1 + ε : ℝ) : ℂ) - 1 = (ε : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hε0]
    rw [← Real.log_mul hε0.ne' hpos.ne', ← e, ← Real.dist_eq]
    simpa [Function.comp_def, h_step_hyp_24272] using hl
  have hD := finrank_sum_mem_of_galois_lem L hε0
  have hD0 : 0 ≤ ∑ n ∈ IsDiscrPrimeIffPred2 L, discrPrimeDef L ε n :=
    Finset.sum_nonneg fun n _ => zeta_lseries_le_lem_18 L ε n
  have hD1 : ∑ n ∈ IsDiscrPrimeIffPred2 L, discrPrimeDef L ε n ≤ K' :=
    Finset.sum_le_sum fun n _ => zeta_lseries_le_lem_40 L hε0 n
  have h_cont_hyp_12 : |(h w).re| ≤ ‖h 1‖ + 1 := (Complex.abs_re_le_norm _).trans hb.le
  have h_dedekind_zeta_log_le_hyp : |Real.log ε + Real.log ‖dedekindZeta L w‖| ≤ |Real.log ρ| + 1 := by
    have := abs_sub_abs_le_abs_sub (Real.log ε + Real.log ‖dedekindZeta L w‖) (Real.log ρ)
    linarith
  have h_eq_hyp_322 : Module.finrank ℚ L * ∑' n, zetaLseriesDef_18 L ε n - Real.log (1 / ε) =
      (Real.log ε + Real.log ‖dedekindZeta L w‖) - (h w).re -
        ∑ n ∈ IsDiscrPrimeIffPred2 L, discrPrimeDef L ε n := by
    rw [h_step_hyp_13012, one_div, Real.log_inv, hS, hD]
    ring
  rw [h_eq_hyp_322]
  calc |(Real.log ε + Real.log ‖dedekindZeta L w‖) - (h w).re -
        ∑ n ∈ IsDiscrPrimeIffPred2 L, discrPrimeDef L ε n|
      ≤ |Real.log ε + Real.log ‖dedekindZeta L w‖| + |(h w).re| +
          |∑ n ∈ IsDiscrPrimeIffPred2 L, discrPrimeDef L ε n| := by
        refine (abs_sub _ _).trans ?_
        exact add_le_add (abs_sub _ _) le_rfl
    _ ≤ (|Real.log ρ| + 1) + (‖h 1‖ + 1) + K' := by
        rw [abs_of_nonneg hD0]
        linarith

end AnalyticZeroFree
