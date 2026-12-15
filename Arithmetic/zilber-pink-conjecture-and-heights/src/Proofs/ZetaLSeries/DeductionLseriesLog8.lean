import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdealPart7
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdealPart3
import Proofs.ZetaLSeries.DeductionIdealNormIdeal
import Proofs.ZetaLSeries.DeductionLseriesNormLe
import Proofs.WittSubspace.DeductionCombinatoricsGraphExists
import Proofs.ArtinGalois.DeductionIdeal70

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs4

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

private lemma lseries_log_prop_lem_8 {L : Type} [Field L] [NumberField L]
    (c : ZetaLSeriesNs6 L) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ c.primeSpectrumIdealNormIdealDef n / (Real.log n : ℂ)) s := by
  have h := ZetaLSeriesNs6.lseries_prop_lem c hs
  unfold LSeriesSummable at *
  have h_ne_zero_hyp_608 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Summable.of_norm_bounded
    (g := fun n ↦ ‖LSeries.term c.primeSpectrumIdealNormIdealDef s n‖ / Real.log 2)
    ((summable_norm_iff.mpr h).div_const _) ?_
  intro n
  rcases n with _ | _ | n
  · simp [LSeries.term_def]
  · simp [LSeries.term_def]
    positivity
  · have hn : (2:ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hl : Real.log 2 ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_le_log (by norm_num) hn
    rw [LSeries.term_def, LSeries.term_def, if_neg (by omega), if_neg (by omega), div_right_comm,
      norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le h_ne_zero_hyp_608 hl)]
    exact div_le_div_of_nonneg_left (norm_nonneg _) h_ne_zero_hyp_608 hl

open scoped Classical in
private lemma ideal_norm_ideal_log_le_lem_2 (hm : m ≠ ⊥) [Finite (IdealCoprimeStruct K M m)]
    [Fintype (IdealCoprimeStruct K M m →* ℂˣ)] (n : ℕ) :
    (Nat.card (IdealCoprimeStruct K M m) : ℝ) *
        ({v ∈ primeSpectrumIdealCoprimeDef K M m | Ideal.absNorm v.asIdeal = n}.ncard : ℝ) ≤
      (∑ χ : IdealCoprimeStruct K M m →* ℂˣ, (artinGaloisDef_1524 hm χ).primeSpectrumIdealNormIdealDef n / (Real.log n : ℂ)).re := by
  set h : ℝ := (Nat.card (IdealCoprimeStruct K M m) : ℝ) with hh
  have h0 : 0 ≤ h := Nat.cast_nonneg _
  rw [← Finset.sum_div, ← finsum_eq_sum_of_fintype, prime_spectrum_ideal_norm_mem_of_sum_lem_2 hm n]
  set G : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦
    ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n ∧ IsCoprime v.asIdeal m ∧
        IsIdealCoprimeIdealExistsPred K M m (v.asIdeal ^ k) ⊤ then h * Real.log (Ideal.absNorm v.asIdeal) else 0
    with h_step_hyp_17858
  have hG : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n ∧ IsCoprime v.asIdeal m ∧
        IsIdealCoprimeIdealExistsPred K M m (v.asIdeal ^ k) ⊤ then
          (Nat.card (IdealCoprimeStruct K M m) : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) =
        ((G v : ℝ) : ℂ) := by
    intro v
    simp only [h_step_hyp_17858, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp [hh]
  rw [finsum_congr hG]
  have h_le_hyp_4812 : ∀ v, 0 ≤ G v := fun v ↦ Finset.sum_nonneg fun k _ ↦ by
    split_ifs
    · exact mul_nonneg h0 (Real.log_natCast_nonneg _)
    · exact le_rfl
  have h_step_hyp_11710 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≠ 0 :=
    fun v ↦ by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have hne1 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≠ 1 :=
    fun v ↦ by rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  rcases lt_or_ge n 2 with hn | hn
  · have h_closed_hyp_32 : {v ∈ primeSpectrumIdealCoprimeDef K M m | Ideal.absNorm v.asIdeal = n} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ core_arithmetic_eq_lem_15176
      have := h_step_hyp_11710 v
      have := hne1 v
      omega
    have diff_on_diff_exists_lem_8 : Real.log (n : ℝ) = 0 := by
      interval_cases n <;> simp
    rw [h_closed_hyp_32, Set.ncard_empty, diff_on_diff_exists_lem_8]
    simp
  have hfin : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      Ideal.absNorm v.asIdeal ≤ n}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le n).preimage fun a _ b _ hab ↦
      IsDedekindDomain.HeightOneSpectrum.ext hab
  set T := hfin.toFinset with hT
  have hsupp : Function.support (fun v ↦ ((G v : ℝ) : ℂ)) ⊆ (T : Set _) := by
    intro v core_arithmetic_eq_lem_15176
    rw [Function.mem_support] at core_arithmetic_eq_lem_15176
    rw [hT, Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    by_contra h_eq_hyp_8526
    apply core_arithmetic_eq_lem_15176
    rw [Complex.ofReal_eq_zero]
    refine Finset.sum_eq_zero fun k hk ↦ if_neg ?_
    rintro ⟨h1, -⟩
    apply h_eq_hyp_8526
    rw [← h1]
    exact Nat.le_self_pow (by rw [Finset.mem_Icc] at hk; omega) _
  have h_log_lt_hyp_10 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  rw [finsum_eq_sum_of_support_subset _ hsupp, ← Complex.ofReal_sum, ← Complex.ofReal_div,
    Complex.ofReal_re, le_div_iff₀ h_log_lt_hyp_10]
  set P := T.filter (fun v ↦ v ∈ primeSpectrumIdealCoprimeDef K M m ∧ Ideal.absNorm v.asIdeal = n) with hP
  have h_ideal_norm_ideal_mem_hyp : {v ∈ primeSpectrumIdealCoprimeDef K M m | Ideal.absNorm v.asIdeal = n} = (P : Set _) := by
    ext v
    simp only [hP, hT, Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2.le, h1, h2⟩
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, h2⟩
  rw [h_ideal_norm_ideal_mem_hyp, Set.ncard_coe_finset]
  calc h * (P.card : ℝ) * Real.log n = ∑ _v ∈ P, h * Real.log n := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ v ∈ P, G v := by
        refine Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 ↦ ?_
        rw [hP, Finset.mem_filter] at core_arithmetic_eq_lem_15176
        obtain ⟨-, ⟨hv1, matrix_linear_eq_lem_4296⟩, h_log_le_hyp_782⟩ := core_arithmetic_eq_lem_15176
        have hk : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        refine le_trans ?_ (Finset.single_le_sum (f := fun k ↦ if Ideal.absNorm v.asIdeal ^ k = n ∧
          IsCoprime v.asIdeal m ∧ IsIdealCoprimeIdealExistsPred K M m (v.asIdeal ^ k) ⊤ then
            h * Real.log (Ideal.absNorm v.asIdeal) else 0) (fun k _ ↦ ?_) hk)
        · simp only [pow_one]
          rw [if_pos ⟨h_log_le_hyp_782, hv1, matrix_linear_eq_lem_4296⟩, h_log_le_hyp_782]
        · split_ifs
          · exact mul_nonneg h0 (Real.log_natCast_nonneg _)
          · exact le_rfl
    _ ≤ ∑ v ∈ T, G v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ ↦ h_le_hyp_4812 v

theorem log_norm_prop_of_ideal_card_lem (hm : m ≠ ⊥) [Finite (IdealCoprimeStruct K M m)] (s : ℝ) (hs : 1 < s) :
    (Nat.card (IdealCoprimeStruct K M m) : ℝ) * (primeSpectrumIdealCoprimeDef K M m).primeIdealZetaSum s ≤
      ∑ᶠ χ : IdealCoprimeStruct K M m →* ℂˣ, Real.log ‖(artinGaloisDef_1524 hm χ).lseriesCoeffDef s‖ := by
  have := artin_galois_eq_lem_6314 K M m
  have : Finite (IdealCoprimeStruct K M m →* ℂˣ) := core_arithmetic_eq_lem_21582
  let := Fintype.ofFinite (IdealCoprimeStruct K M m →* ℂˣ)
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  have diff_on_diff_exists_lem_8 : ∀ χ : IdealCoprimeStruct K M m →* ℂˣ, Real.log ‖(artinGaloisDef_1524 hm χ).lseriesCoeffDef s‖ =
      (LSeries (fun n ↦ (artinGaloisDef_1524 hm χ).primeSpectrumIdealNormIdealDef n / (Real.log n : ℂ)) s).re := by
    intro χ
    rw [ZetaLSeriesNs6.lseries_log_eq_lem_2 _ hs', Complex.norm_exp, Real.log_exp]
  have h_mem_hyp_4324 : ∀ χ ∈ (Finset.univ : Finset (IdealCoprimeStruct K M m →* ℂˣ)),
      LSeriesSummable (fun n ↦ (artinGaloisDef_1524 hm χ).primeSpectrumIdealNormIdealDef n / (Real.log n : ℂ)) s :=
    fun χ _ ↦ lseries_log_prop_lem_8 _ hs'
  rw [finsum_congr diff_on_diff_exists_lem_8, finsum_eq_sum_of_fintype, ← Complex.re_sum, ← LSeries_sum h_mem_hyp_4324]
  have hsum := LSeriesSummable.sum h_mem_hyp_4324
  unfold LSeries
  rw [Complex.re_tsum hsum, ← (ideal_norm_ideal_mem_of_prime_spectrum_lem_16 (primeSpectrumIdealCoprimeDef K M m) hs).tsum_eq,
    ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    ((ideal_norm_ideal_mem_of_prime_spectrum_lem_16 (primeSpectrumIdealCoprimeDef K M m) hs).summable.mul_left _)
    (Complex.reCLM.summable hsum)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term_def, Real.zero_rpow (by linarith : -s ≠ 0)]
  · have hc : ((n : ℂ) ^ (s : ℂ)) = (((n : ℝ) ^ s : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
      norm_cast
    rw [LSeries.term_def, if_neg hn.ne', hc, Complex.div_ofReal_re, Finset.sum_apply,
      Real.rpow_neg (Nat.cast_nonneg _), ← mul_assoc, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (ideal_norm_ideal_log_le_lem_2 hm n) (by positivity)

end WittSubspaceNs4

end ArtinGaloisNs1706

end Deduction
