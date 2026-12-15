import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdeal
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdealPart11
import Proofs.ArtinGalois.DeductionIdealNormIdealPart8
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdealPart9
import Proofs.CombinatoricsGraph.DeductionLogSumLe
import Proofs.ArtinGalois.DeductionIdealNormIdealPart10
import Proofs.CoreArithmetic.DeductionDiscrLogAbs

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem ideal_norm_ideal_le_of_prime_spectrum_lem_60 (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) := Real.log_natCast_nonneg _

private theorem ideal_norm_ideal_le_of_fin_place_lem_14 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, he⟩ := ZetaLSeriesNs2.ideal_norm_ideal_lt_of_prime_spectrum_lem_6 v
  rw [he]
  exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)

private theorem sum_eq_zero_lem_228 {X : Type} [AddCommMonoid X] (a n : ℕ) (h : n < a)
    (f : ℕ → X) : ∑ k ∈ Finset.Icc 1 n, (if a ^ k = n then f k else 0) = 0 := by
  refine Finset.sum_eq_zero fun k hk => if_neg ?_
  have schemes_curves_mem_lem_272 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  have : a ≤ a ^ k := Nat.le_self_pow schemes_curves_mem_lem_272 a
  omega

private theorem prime_spectrum_ideal_norm_ideal_mem_lem_6 {X : Type} [AddCommMonoid X] (n M : ℕ) (h_le_hyp_11278 : n ≤ M)
    (f : HeightOneSpectrum (𝓞 K) → ℕ → X) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ M → v ∈ s) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
      (if Ideal.absNorm v.asIdeal ^ k = n then f v k else 0) =
    ∑ v ∈ s, ∑ k ∈ Finset.Icc 1 n, (if Ideal.absNorm v.asIdeal ^ k = n then f v k else 0) := by
  apply finsum_eq_sum_of_support_subset
  intro v core_arithmetic_eq_lem_15176
  rw [Function.mem_support] at core_arithmetic_eq_lem_15176
  by_contra hvs
  apply core_arithmetic_eq_lem_15176
  apply sum_eq_zero_lem_228
  by_contra h
  exact hvs (hs v (by omega))

open scoped Classical in
private theorem ideal_norm_ideal_exists_of_prime_spectrum_lem_4 (σ : Gal(L/K)) (n M : ℕ) (h_le_hyp_11278 : n ≤ M)
    (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ M → v ∈ s) :
    IsPrimeSpectrumIdealNormIdealExistsPred22 σ n = ∑ v ∈ s, ∑ k ∈ Finset.Icc 1 n, (if Ideal.absNorm v.asIdeal ^ k = n then
      (if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ primeSpectrumGaloisDef τ then Real.log (Ideal.absNorm v.asIdeal)
        else 0) else 0) := by
  unfold IsPrimeSpectrumIdealNormIdealExistsPred22
  simp only [ite_and]
  exact prime_spectrum_ideal_norm_ideal_mem_lem_6 n M h_le_hyp_11278 _ s hs

open scoped Classical in
private theorem supp_coeff_le_of_mvpoly_poly_lem_22 (hr : InfPlaceGaloisIdealStruct) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) (n k : ℕ) (hk : 1 ≤ k) :
    (if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * primeSpectrumIdealSumDef hr σ v k else 0).im = 0 ∧
    (Nat.card Gal(L/K) : ℝ) * (if Ideal.absNorm v.asIdeal ^ k = n then
      (if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ primeSpectrumGaloisDef τ then Real.log (Ideal.absNorm v.asIdeal)
        else 0) else 0) ≤
      (if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * primeSpectrumIdealSumDef hr σ v k else 0).re ∧
    (if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * primeSpectrumIdealSumDef hr σ v k else 0).re -
      (Nat.card Gal(L/K) : ℝ) * (if Ideal.absNorm v.asIdeal ^ k = n then
      (if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ primeSpectrumGaloisDef τ then Real.log (Ideal.absNorm v.asIdeal)
        else 0) else 0) ≤
      (if v ∈ IsPrimeSpectrumIdealAbsNePred K L then (if Ideal.absNorm v.asIdeal ^ k = n then
        (Nat.card Gal(L/K) : ℝ) / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) := by
  have hl := ideal_norm_ideal_le_of_prime_spectrum_lem_60 v
  by_cases core_arithmetic_eq_lem_15176 : v ∈ IsPrimeSpectrumIdealAbsNePred K L
  · have hc : ¬ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ primeSpectrumGaloisDef τ :=
      fun ⟨τ, _, hτ⟩ => artin_galois_prop_of_prime_spectrum_lem_18 core_arithmetic_eq_lem_15176 τ hτ
    obtain ⟨h1, h2, h3⟩ := card_eq_zero_of_prime_spectrum_lem hr hab σ v hk core_arithmetic_eq_lem_15176
    rw [if_pos core_arithmetic_eq_lem_15176, if_neg hc]
    split_ifs with hn
    · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, h1]
      refine ⟨by ring, by simpa using mul_nonneg hl h2, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left h3 hl]
    · simp
  · rw [card_mem_of_prime_spectrum_lem hr hab σ v hk core_arithmetic_eq_lem_15176, if_neg core_arithmetic_eq_lem_15176]
    split_ifs with hn hc
    · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      simp only [Complex.natCast_re, Complex.natCast_im]
      refine ⟨by ring, by rw [mul_comm], by rw [mul_comm]; simp⟩
    · simp
    · simp

theorem artin_galois_eq_zero_lem_364 (hr : InfPlaceGaloisIdealStruct) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) : (combinatorics_graph_prop_of_prime_sum_lem_2 hr σ n).im = 0 := by
  classical
  have hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ n →
      v ∈ (ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n).toFinset :=
    fun v core_arithmetic_eq_lem_15176 => (ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n).mem_toFinset.mpr core_arithmetic_eq_lem_15176
  rw [prime_spectrum_ideal_norm_mem_of_sum_lem_4, prime_spectrum_ideal_norm_ideal_mem_lem_6 n n le_rfl
    (fun v k => (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * primeSpectrumIdealSumDef hr σ v k) _ hs,
    Complex.im_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  exact (supp_coeff_le_of_mvpoly_poly_lem_22 hr hab σ v n k (Finset.mem_Icc.mp hk).1).1

theorem card_le_lem_898 (hr : InfPlaceGaloisIdealStruct) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * IsPrimeSpectrumIdealNormIdealExistsPred22 σ n ≤ (combinatorics_graph_prop_of_prime_sum_lem_2 hr σ n).re := by
  classical
  have hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ n →
      v ∈ (ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n).toFinset :=
    fun v core_arithmetic_eq_lem_15176 => (ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n).mem_toFinset.mpr core_arithmetic_eq_lem_15176
  rw [prime_spectrum_ideal_norm_mem_of_sum_lem_4, prime_spectrum_ideal_norm_ideal_mem_lem_6 n n le_rfl
    (fun v k => (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * primeSpectrumIdealSumDef hr σ v k) _ hs,
    ideal_norm_ideal_exists_of_prime_spectrum_lem_4 σ n n le_rfl _ hs, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  exact (supp_coeff_le_of_mvpoly_poly_lem_22 hr hab σ v n k (Finset.mem_Icc.mp hk).1).2.1

theorem log_card_sum_le_lem_34 (hr : InfPlaceGaloisIdealStruct) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (x : ℝ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, ((combinatorics_graph_prop_of_prime_sum_lem_2 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * IsPrimeSpectrumIdealNormIdealExistsPred22 σ n) ≤
      2 * discrLogAbsDef L * Real.log x := by
  classical
  set N := ⌊x⌋₊ with h_step_hyp_57466
  set g : ℝ := (Nat.card Gal(L/K) : ℝ) with h_step_hyp_50890
  set R' := (ideal_ne_lem_8 (K := K) (L := L)).toFinset with hR'
  set U := (ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) N).toFinset ∪ R' with hU
  have hsU : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ N → v ∈ U :=
    fun v core_arithmetic_eq_lem_15176 => Finset.mem_union_left _ ((ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) N).mem_toFinset.mpr core_arithmetic_eq_lem_15176)
  have core_arithmetic_exists_lem_630 : ∀ n ∈ Finset.Iic N, (combinatorics_graph_prop_of_prime_sum_lem_2 hr σ n).re - g * IsPrimeSpectrumIdealNormIdealExistsPred22 σ n ≤
      ∑ v ∈ U, ∑ k ∈ Finset.Icc 1 n, (if v ∈ IsPrimeSpectrumIdealAbsNePred K L then
        (if Ideal.absNorm v.asIdeal ^ k = n then
          g / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) := by
    intro n hn
    have hnN : n ≤ N := Finset.mem_Iic.mp hn
    rw [prime_spectrum_ideal_norm_mem_of_sum_lem_4, prime_spectrum_ideal_norm_ideal_mem_lem_6 n N hnN
      (fun v k => (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * primeSpectrumIdealSumDef hr σ v k) _ hsU,
      ideal_norm_ideal_exists_of_prime_spectrum_lem_4 σ n N hnN _ hsU, Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    exact (supp_coeff_le_of_mvpoly_poly_lem_22 hr hab σ v n k (Finset.mem_Icc.mp hk).1).2.2
  have h_sum_mem_hyp_82 : U.filter (· ∈ IsPrimeSpectrumIdealAbsNePred K L) = R' := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_union, Set.Finite.mem_toFinset, U, R']
    tauto
  have hg : 0 < g := by
    rw [h_step_hyp_50890]; exact_mod_cast Nat.card_pos
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have h_abs_le_hyp_118 : (N : ℝ) ≤ x := Nat.floor_le hx0
  have h_le_hyp_1950 : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have h_log_ne_zero_hyp : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have h_log_le_hyp_66 : Real.log N ≤ Real.log x := Real.log_le_log h_le_hyp_1950 h_abs_le_hyp_118
  have hD : 0 ≤ discrLogAbsDef L := discr_log_abs_le_lem_20 L
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcard : (R'.card : ℝ) * Real.log 2 ≤ 2 / g * discrLogAbsDef L := by
    calc (R'.card : ℝ) * Real.log 2 = ∑ v ∈ R', Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ R', Real.log (Ideal.absNorm v.asIdeal) := by
          refine Finset.sum_le_sum fun v _ => Real.log_le_log (by norm_num) ?_
          exact_mod_cast ideal_norm_ideal_le_of_fin_place_lem_14 v
      _ = ∑ᶠ v ∈ IsPrimeSpectrumIdealAbsNePred K L, Real.log (Ideal.absNorm v.asIdeal) :=
          (finsum_mem_eq_finite_toFinset_sum _ ideal_ne_lem_8).symm
      _ ≤ 2 / g * discrLogAbsDef L := ideal_norm_ideal_log_le_lem
  have h3 : (R'.card : ℝ) * Real.log 2 * g ≤ 2 * discrLogAbsDef L := by
    have e : 2 / g * discrLogAbsDef L * g = 2 * discrLogAbsDef L := by field_simp
    calc (R'.card : ℝ) * Real.log 2 * g ≤ 2 / g * discrLogAbsDef L * g :=
          mul_le_mul_of_nonneg_right hcard hg.le
      _ = 2 * discrLogAbsDef L := e
  calc ∑ n ∈ Finset.Iic N, ((combinatorics_graph_prop_of_prime_sum_lem_2 hr σ n).re - g * IsPrimeSpectrumIdealNormIdealExistsPred22 σ n)
      ≤ ∑ n ∈ Finset.Iic N, ∑ v ∈ U, ∑ k ∈ Finset.Icc 1 n, (if v ∈ IsPrimeSpectrumIdealAbsNePred K L then
        (if Ideal.absNorm v.asIdeal ^ k = n then
          g / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) :=
        Finset.sum_le_sum core_arithmetic_exists_lem_630
    _ = ∑ v ∈ U, ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n, (if v ∈ IsPrimeSpectrumIdealAbsNePred K L then
        (if Ideal.absNorm v.asIdeal ^ k = n then
          g / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) := Finset.sum_comm
    _ = ∑ v ∈ U, (if v ∈ IsPrimeSpectrumIdealAbsNePred K L then g / 2 * ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n,
        (if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
        else 0) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs with core_arithmetic_eq_lem_15176
        · simp only [Finset.mul_sum, mul_ite, mul_zero]
        · simp
    _ = ∑ v ∈ R', g / 2 * ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n,
        (if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) := by
        rw [← Finset.sum_filter, h_sum_mem_hyp_82]
    _ ≤ ∑ v ∈ R', g / 2 * Real.log N := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact log_sum_le_lem_114 _ N (ideal_norm_ideal_le_of_fin_place_lem_14 v)
    _ = (R'.card : ℝ) * (g / 2 * Real.log N) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (R'.card : ℝ) * g * Real.log N * (1 / 2) := by ring
    _ ≤ (R'.card : ℝ) * g * Real.log N * Real.log 2 :=
        mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 (by positivity)
    _ = ((R'.card : ℝ) * Real.log 2 * g) * Real.log N := by ring
    _ ≤ (2 * discrLogAbsDef L) * Real.log N := mul_le_mul_of_nonneg_right h3 h_log_ne_zero_hyp
    _ ≤ 2 * discrLogAbsDef L * Real.log x := mul_le_mul_of_nonneg_left h_log_le_hyp_66 (by positivity)

end

end ArtinGaloisNs2122
end Deduction
