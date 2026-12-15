module
public import Proofs.CoreArithmetic.ConductorCountCoprimeEqZero

@[expose] public section

namespace Corollaries.ConductorCount

open Finset
open scoped Nat

private theorem sum_le_lem_1364 (K : ℕ) :
    ∑ i ∈ range K, ((i + 2 : ℕ) : ℝ) ^ (-(13 : ℝ) / 12) ≤ 12 := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(13 : ℝ) / 12)) (Set.Icc 1 (1 + K)) :=
    fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by norm_num)
  have h := hanti.sum_le_integral
  rw [integral_rpow (Or.inr ⟨by norm_num, fun h0 => ?_⟩)] at h
  · have hpos : 0 ≤ ((1 : ℝ) + K) ^ (-(13 : ℝ) / 12 + 1) := by positivity
    calc ∑ i ∈ range K, ((i + 2 : ℕ) : ℝ) ^ (-(13 : ℝ) / 12)
        = ∑ i ∈ range K, (1 + ((i + 1 : ℕ) : ℝ)) ^ (-(13 : ℝ) / 12) := by
          refine sum_congr rfl fun i _ => ?_
          push_cast
          ring_nf
      _ ≤ _ := h
      _ ≤ 12 := by
          rw [Real.one_rpow, div_le_iff_of_neg (by norm_num)]
          linarith
  · rcases Set.mem_uIcc.1 h0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

private theorem sum_le_lem_146 (S : Finset ℕ) :
    ∑ p ∈ S with 5 ≤ p, (p : ℝ) ^ (-(13 : ℝ) / 12) ≤ 12 := by
  calc ∑ p ∈ S with 5 ≤ p, (p : ℝ) ^ (-(13 : ℝ) / 12)
      ≤ ∑ p ∈ Ico 2 (S.sup id + 2), (p : ℝ) ^ (-(13 : ℝ) / 12) := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
        obtain ⟨hpS, prop_fld_1748⟩ := mem_filter.1 hp
        have hle : p ≤ S.sup id := le_sup (f := id) hpS
        rw [mem_Ico]
        omega
    _ = ∑ i ∈ range (S.sup id), ((i + 2 : ℕ) : ℝ) ^ (-(13 : ℝ) / 12) := by
        rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
        exact sum_congr rfl fun i _ => by rw [add_comm]
    _ ≤ 12 := sum_le_lem_1364 _

private noncomputable def absDef_542 (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) : ℝ :=
  |wittSubspaceDef_632 f n| * (n : ℝ) ^ ((1 : ℝ) / 36)

private theorem core_arithmetic_eq_lem_978 (hmul : IsCoprimeEqZeroPred) {f : ℕ → ℤ → ℤ → ℕ}
    (hf : IsWittSubspaceNeZeroPred30 f) : absDef_542 f 1 = 1 := by
  simp [absDef_542, (hmul f hf).2.1]

private theorem core_arithmetic_eq_of_coprime_lem_16 (hmul : IsCoprimeEqZeroPred) {f : ℕ → ℤ → ℤ → ℕ}
    (hf : IsWittSubspaceNeZeroPred30 f) {m n : ℕ} (hmn : m.Coprime n) :
    absDef_542 f (m * n) = absDef_542 f m * absDef_542 f n := by
  simp only [absDef_542, (hmul f hf).2.2 m n hmn, abs_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring

private theorem core_arithmetic_eq_lem_11098 (hmul : IsCoprimeEqZeroPred) {f : ℕ → ℤ → ℤ → ℕ}
    (hf : IsWittSubspaceNeZeroPred30 f) {n : ℕ} (hn : n ≠ 0) :
    absDef_542 f n = n.factorization.prod fun p e => absDef_542 f (p ^ e) :=
  Nat.multiplicative_factorization _ (fun _ _ h => core_arithmetic_eq_of_coprime_lem_16 hmul hf h)
    (core_arithmetic_eq_lem_978 hmul hf) hn

private theorem exp_sum_le_of_prime_lem (h_eq_hyp_1204 : IsHasSumPrimeAbsLePred) (h_prod_mem_hyp_18 : IsHasSumAbsSumLePred)
    (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : p.Prime) (E : ℕ) :
    ∑ e ∈ range E, absDef_542 f (p ^ e) ≤
      (if p = 2 then 2 ^ 17 else 1) * (if p = 3 then 3 ^ 17 else 1) *
        Real.exp (20 * if 5 ≤ p then (p : ℝ) ^ (-(13 : ℝ) / 12) else 0) := by
  simp only [absDef_542, Nat.cast_pow]
  rcases eq_or_ne p 2 with rfl | h2
  · simpa using (h_prod_mem_hyp_18 f 2 (Or.inl rfl)).2.2 E
  rcases eq_or_ne p 3 with rfl | h3
  · simpa using (h_prod_mem_hyp_18 f 3 (Or.inr rfl)).2.2 E
  have h5 : 5 ≤ p := by
    by_contra h
    interval_cases p <;> first | omega | norm_num at hp
  simp only [h2, h3, h5, ite_false, ite_true, one_mul]
  refine ((h_eq_hyp_1204 f p hp h5).2 E).trans ?_
  linarith [Real.add_one_le_exp (20 * (p : ℝ) ^ (-(13 : ℝ) / 12))]

theorem core_arithmetic_ne_zero_lem_156 : IsCoreArithmeticEqPred236 := by
  intro hmul log_height_le_lem_26 h_eq_hyp_1204 h_prod_mem_hyp_18 f hf N
  have hN : N ! ≠ 0 := Nat.factorial_ne_zero N
  have hsub : Icc 1 N ⊆ (N !).divisors := fun n hn => by
    obtain ⟨h1, h2⟩ := mem_Icc.1 hn
    exact Nat.mem_divisors.2 ⟨Nat.dvd_factorial h1 h2, hN⟩
  have matrix_linear_eq_lem_5150 : Real.exp 240 ≤ 3 ^ 240 := by
    rw [show (240 : ℝ) = (240 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 240
  have h_le_hyp_13092 : ∏ p ∈ (N !).primeFactors, (if p = 2 then (2 : ℝ) ^ 17 else 1) ≤ 2 ^ 17 := by
    rw [prod_ite_eq']
    split_ifs <;> norm_num
  have h_prod_mem_hyp_24 : ∏ p ∈ (N !).primeFactors, (if p = 3 then (3 : ℝ) ^ 17 else 1) ≤ 3 ^ 17 := by
    rw [prod_ite_eq']
    split_ifs <;> norm_num
  have hsum : ∑ p ∈ (N !).primeFactors, (if 5 ≤ p then (p : ℝ) ^ (-(13 : ℝ) / 12) else 0) ≤ 12 :=
    (sum_filter _ _).symm.le.trans (sum_le_lem_146 _)
  calc ∑ n ∈ Icc 1 N, |wittSubspaceDef_632 f n| * (n : ℝ) ^ ((1 : ℝ) / 36)
      ≤ ∑ n ∈ (N !).divisors, absDef_542 f n :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∏ p ∈ (N !).primeFactors,
          ∑ e ∈ range ((N !).factorization p + 1), absDef_542 f (p ^ e) := by
        rw [← log_height_le_lem_26 ℝ (fun p e => absDef_542 f (p ^ e))
          (fun _ => by simpa using core_arithmetic_eq_lem_978 hmul hf) _ hN]
        exact sum_congr rfl fun n hn =>
          core_arithmetic_eq_lem_11098 hmul hf (Nat.pos_of_mem_divisors hn).ne'
    _ ≤ ∏ p ∈ (N !).primeFactors, ((if p = 2 then 2 ^ 17 else 1) * (if p = 3 then 3 ^ 17 else 1) *
          Real.exp (20 * if 5 ≤ p then (p : ℝ) ^ (-(13 : ℝ) / 12) else 0)) :=
        prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by unfold absDef_542; positivity)
          fun _ hp => exp_sum_le_of_prime_lem h_eq_hyp_1204 h_prod_mem_hyp_18 f (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ (N !).primeFactors, (if p = 2 then (2 : ℝ) ^ 17 else 1)) *
          (∏ p ∈ (N !).primeFactors, (if p = 3 then (3 : ℝ) ^ 17 else 1)) *
          Real.exp (20 * ∑ p ∈ (N !).primeFactors,
            (if 5 ≤ p then (p : ℝ) ^ (-(13 : ℝ) / 12) else 0)) := by
        rw [prod_mul_distrib, prod_mul_distrib, mul_sum, Real.exp_sum]
    _ ≤ 2 ^ 17 * 3 ^ 17 * Real.exp (20 * 12) := by
        gcongr
    _ ≤ wittSubspaceDef_176 := by
        rw [wittSubspaceDef_176, show (20 : ℝ) * 12 = 240 by norm_num]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [show (6 : ℝ) ^ 17 = 2 ^ 17 * 3 ^ 17 by norm_num]
        gcongr

end Corollaries.ConductorCount
