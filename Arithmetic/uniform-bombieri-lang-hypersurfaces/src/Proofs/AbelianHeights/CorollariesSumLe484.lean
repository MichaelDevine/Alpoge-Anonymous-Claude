module
public import Proofs.AbelianHeights.CorollariesIdealNormIdealPart3
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart13

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma sum_le_lem_484 (A B : Finset ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ A ∪ B, f n ≤ ∑ n ∈ A, f n + ∑ n ∈ B, f n := by
  rw [← Finset.sum_union_inter]
  have := Finset.sum_nonneg (s := A ∩ B) (fun i _ => hf i)
  linarith

private lemma abelian_heights_not_of_ideal_prime_lem {K : Type} [Field K] [NumberField K] {I : Ideal (𝓞 K)} (hI : I ≠ ⊤)
    {l l' : ℕ} (hl : l.Prime) (hl' : l'.Prime) (coeff_ne_zero_of_val_lem : l ≠ l') (h : (l : 𝓞 K) ∈ I)
    (h' : (l' : 𝓞 K) ∈ I) : False := by
  have hc : IsCoprime (l : ℤ) (l' : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hl hl').2 coeff_ne_zero_of_val_lem)
  obtain ⟨a, b, hab⟩ := hc.map (Int.castRingHom (𝓞 K))
  apply hI
  rw [Ideal.eq_top_iff_one, ← hab]
  simp only [eq_intCast, Int.cast_natCast]
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')

private lemma log_le_lem_1210 (d : ℝ) (hd : 1 ≤ d) :
    Real.log 2 + Real.log 3 + 8 * d * Real.log 3456 ≤ 72 * d := by
  have h2 := Real.log_two_lt_d9
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h12 : Real.log 4096 = 12 * Real.log 2 := by
    rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]; norm_num
  have h3 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hb : Real.log 3456 ≤ Real.log 4096 := Real.log_le_log (by norm_num) (by norm_num)
  have hm : 8 * d * Real.log 3456 ≤ 8 * d * (12 * Real.log 2) :=
    mul_le_mul_of_nonneg_left (h12 ▸ hb) (by linarith)
  have matrix_linear_eq_zero_lem_508 : 3 * Real.log 2 ≤ 3 * d * Real.log 2 := by nlinarith
  nlinarith

theorem prime_spectrum_ideal_norm_exists_of_log_sum_lem (h_eq_hyp_2758 : IdealNormIdealDiscrStruct) {K : Type} [Field K] [NumberField K] (x : Fin 4 → K) (hx : ∀ k, x k ≠ 0)
    (h : ℝ) (hh : 0 ≤ h) (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456) (p : ℕ) :
    (p : ℝ) ≤ wittSubspaceDef_546 (finrank ℚ K) |(discr K : ℝ)| h ∨
    ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧
      (l : ℝ) ≤ wittSubspaceDef_546 (finrank ℚ K) |(discr K : ℝ)| h ∧ Ideal.absNorm q.asIdeal = l ∧
      ∀ k, valPrimeSpectrumDef_6 q (x k) = 0 := by
  classical
  choose S hSp h_eq_hyp_9568 h_mem_hyp_4196 using fun k => prime_spectrum_ideal_finrank_exists_lem_2 (x k) (hx k)
  set T : Finset ℕ := {2, 3} ∪ (S 0 ∪ S 1 ∪ S 2 ∪ S 3) with hT
  have hsub : ∀ k, S k ⊆ T := by
    intro k a ha
    fin_cases k <;> simp_all
  have h_prime_mem_hyp_6 : ∀ l ∈ T, l.Prime := by
    intro l hl
    rw [hT, Finset.mem_union] at hl
    rcases hl with hl | hl
    · rcases Finset.mem_insert.1 hl with rfl | hl
      · exact Nat.prime_two
      · rw [Finset.mem_singleton.1 hl]; exact Nat.prime_three
    · simp only [Finset.mem_union] at hl
      rcases hl with ((hl | hl) | hl) | hl
      · exact hSp 0 l hl
      · exact hSp 1 l hl
      · exact hSp 2 l hl
      · exact hSp 3 l hl
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have diff_on_diff_exists_lem_8 : ∀ n : ℕ, 0 ≤ Real.log n := fun n => Real.log_natCast_nonneg n
  have h_eq_hyp_5438 : ∑ l ∈ T, Real.log l ≤ 8 * finrank ℚ K * (h + 9) := by
    have h_sum_mem_hyp_66 : ∑ l ∈ ({2, 3} : Finset ℕ), Real.log l = Real.log 2 + Real.log 3 := by
      rw [Finset.sum_pair (by norm_num)]; norm_num
    have hu := sum_le_lem_484 {2, 3} (S 0 ∪ S 1 ∪ S 2 ∪ S 3) diff_on_diff_exists_lem_8
    have hu1 := sum_le_lem_484 (S 0 ∪ S 1 ∪ S 2) (S 3) diff_on_diff_exists_lem_8
    have hu2 := sum_le_lem_484 (S 0 ∪ S 1) (S 2) diff_on_diff_exists_lem_8
    have hu3 := sum_le_lem_484 (S 0) (S 1) diff_on_diff_exists_lem_8
    have hs := hsum
    rw [Fin.sum_univ_four] at hs
    have hm := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ K)
    have hk := log_le_lem_1210 (finrank ℚ K) core_arithmetic_eq_lem_3242
    have h0 := h_mem_hyp_4196 0
    have h1 := h_mem_hyp_4196 1
    have h2 := h_mem_hyp_4196 2
    have h3 := h_mem_hyp_4196 3
    rw [hT]
    linarith
  have hS0 : (1 : ℝ) ≤ 8 * finrank ℚ K * (h + 9) := by nlinarith
  obtain ⟨l, hl, h_norm_hyp_30, hlb, q, h_step_hyp_48790, hlq, matrix_linear_lt_lem_254⟩ :=
    h_eq_hyp_2758 K T (8 * finrank ℚ K * (h + 9)) h_prime_mem_hyp_6 hS0 h_eq_hyp_5438
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.2 (discr_ne_zero K)
  have hB := log_le_lem_874 (finrank ℚ K) (discr K).natAbs h Module.finrank_pos hD hh
  have hcast : (((discr K).natAbs : ℕ) : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hcast] at hB
  have h_log_le_hyp_1098 : (l : ℝ) ≤ wittSubspaceDef_546 (finrank ℚ K) |(discr K : ℝ)| h :=
    (Nat.cast_le.2 hlb).trans hB
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : l ≠ 2 := fun e => h_norm_hyp_30 (by rw [hT, e]; simp)
  have h_log_le_hyp_540 : l ≠ 3 := fun e => h_norm_hyp_30 (by rw [hT, e]; simp)
  have h_mem_hyp_1610 : 5 ≤ l := by
    by_contra hlt
    have h_ne_zero_hyp_236 := hl.two_le
    interval_cases l
    · exact polynomial_rings_mem_of_mvpoly_poly_lem_170 rfl
    · exact h_log_le_hyp_540 rfl
    · exact absurd hl (by norm_num)
  by_cases combinatorics_graph_ne_zero_lem_98 : l = p
  · left
    rw [← combinatorics_graph_ne_zero_lem_98]
    exact h_log_le_hyp_1098
  · right
    have h_ne_hyp_18 : q ≠ ⊥ := by
      intro e
      rw [e, Ideal.absNorm_bot] at matrix_linear_lt_lem_254
      exact hl.ne_zero matrix_linear_lt_lem_254.symm
    refine ⟨l, ⟨q, h_step_hyp_48790.isPrime, h_ne_hyp_18⟩, hl, h_mem_hyp_1610, combinatorics_graph_ne_zero_lem_98, h_log_le_hyp_1098, matrix_linear_lt_lem_254, fun k => ?_⟩
    by_contra hk
    obtain ⟨l', h_mem_hyp_442, h_step_hyp_9266⟩ := h_eq_hyp_9568 k ⟨q, h_step_hyp_48790.isPrime, h_ne_hyp_18⟩ hk
    have h_mem_hyp_1608 := hsub k h_mem_hyp_442
    exact abelian_heights_not_of_ideal_prime_lem h_step_hyp_48790.ne_top hl (h_prime_mem_hyp_6 l' h_mem_hyp_1608) (fun e => h_norm_hyp_30 (e ▸ h_mem_hyp_1608)) hlq h_step_hyp_9266

end Corollaries
