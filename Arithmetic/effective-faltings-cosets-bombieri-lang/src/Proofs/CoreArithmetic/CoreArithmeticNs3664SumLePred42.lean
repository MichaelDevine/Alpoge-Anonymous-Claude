module
public import Proofs.CoreArithmetic.CoreArithmeticNs3664CoreArithmetic1174

public section

namespace Corollaries.CoreArithmeticNs3664

open Finset

private noncomputable def IsSumLePred42 (n : ℕ) : ℝ := ∑ l ∈ n.primeFactors, (l : ℝ)⁻¹

private lemma sum_le_lem_994 (N : ℕ) :
    ∑ l ∈ Ioc 1 (N + 1), ((l : ℝ) ^ 2)⁻¹ ≤ 2 / 3 - 2 / (2 * N + 3) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_Ioc_succ_top (by omega)]
    have key : (((N + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 / (2 * N + 3) - 2 / (2 * (N + 1 : ℕ) + 3) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private lemma abs_sum_le_lem_228 (N : ℕ) : ∑ l ∈ Ioc 1 N, ((l : ℝ) ^ 2)⁻¹ ≤ 2 / 3 := by
  rcases N with _ | N
  · norm_num
  · exact (sum_le_lem_994 N).trans (by linarith [show (0 : ℝ) ≤ 2 / (2 * N + 3) by positivity])

private lemma sum_le_lem_1160 (N : ℕ) :
    ∑ n ∈ Ioc 0 N, IsSumLePred42 n ≤ 2 / 3 * N := by
  classical
  have hsum : ∀ n ∈ Ioc 0 N, IsSumLePred42 n =
      ∑ l ∈ Ioc 1 N, if l.Prime ∧ l ∣ n then (l : ℝ)⁻¹ else 0 := by
    intro n hn
    rw [mem_Ioc] at hn
    rw [IsSumLePred42, ← sum_filter]
    congr 1
    ext l
    simp only [mem_filter, mem_Ioc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hl, hln, -⟩
      exact ⟨⟨hl.one_lt, (Nat.le_of_dvd hn.1 hln).trans hn.2⟩, hl, hln⟩
    · rintro ⟨-, hl, hln⟩
      exact ⟨hl, hln, hn.1.ne'⟩
  rw [sum_congr rfl hsum, sum_comm]
  calc ∑ l ∈ Ioc 1 N, ∑ n ∈ Ioc 0 N, (if l.Prime ∧ l ∣ n then (l : ℝ)⁻¹ else 0)
      ≤ ∑ l ∈ Ioc 1 N, (N : ℝ) * ((l : ℝ) ^ 2)⁻¹ := by
        refine sum_le_sum fun l _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hcard : #{n ∈ Ioc 0 N | l.Prime ∧ l ∣ n} ≤ N / l := by
          rw [← Nat.Ioc_filter_dvd_card_eq_div]
          exact card_le_card fun n hn => by
            simp only [mem_filter] at hn ⊢
            exact ⟨hn.1, hn.2.2⟩
        calc (#{n ∈ Ioc 0 N | l.Prime ∧ l ∣ n} : ℝ) * (l : ℝ)⁻¹
            ≤ ((N / l : ℕ) : ℝ) * (l : ℝ)⁻¹ := by gcongr
          _ ≤ (N / l : ℝ) * (l : ℝ)⁻¹ := by gcongr; exact Nat.cast_div_le
          _ = N * ((l : ℝ) ^ 2)⁻¹ := by ring
    _ = N * ∑ l ∈ Ioc 1 N, ((l : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
    _ ≤ N * (2 / 3) := by gcongr; exact abs_sum_le_lem_228 N
    _ = 2 / 3 * N := by ring

private lemma core_arithmetic_exists_of_zmod_lem_4 {a n p : ℕ} (ha : 1 ≤ a) (hn : n ≠ 0)
    (hp : p ∣ a ^ n - 1) (h_step_hyp_30152 : orderOf (a : ZMod p) ≠ n) :
    ∃ l ∈ n.primeFactors, p ∣ a ^ (n / l) - 1 := by
  have hcast (k : ℕ) : p ∣ a ^ k - 1 ↔ orderOf (a : ZMod p) ∣ k := by
    rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff,
      Nat.cast_sub (Nat.one_le_pow _ _ ha), sub_eq_zero]
    push_cast
    rfl
  obtain ⟨k, hk⟩ := (hcast n).1 hp
  have schemes_curves_mem_lem_272 : k ≠ 1 := by
    rintro rfl
    exact h_step_hyp_30152 (by rw [hk, mul_one])
  obtain ⟨l, hl, j, rfl⟩ := Nat.exists_prime_and_dvd schemes_curves_mem_lem_272
  refine ⟨l, Nat.mem_primeFactors.2 ⟨hl, ⟨orderOf (a : ZMod p) * j, by rw [hk]; ring⟩, hn⟩, ?_⟩
  rw [hcast, hk, mul_left_comm, Nat.mul_div_cancel_left _ hl.pos]
  exact dvd_mul_right _ _

private lemma prime_sum_zmod_ne_zero_lem (m : ℕ) : prodDef_132 m ∣ m :=
  prod_primes_dvd m (fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).prime)
    fun _ hp => Nat.dvd_of_mem_primeFactors (mem_filter.1 hp).1

private lemma sum_le_of_prime_zmod_lem {a n : ℕ} (ha : 2 ≤ a) (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ a ^ n - 1 → ¬p ^ 2 ∣ a ^ n - 1 → orderOf (a : ZMod p) ≠ n) :
    prodDef_132 (a ^ n - 1) ≤ a ^ ∑ l ∈ n.primeFactors, n / l := by
  have hpos (l : ℕ) (hl : l ∈ n.primeFactors) : 0 < a ^ (n / l) - 1 := by
    have := Nat.one_lt_pow (Nat.div_pos (Nat.le_of_mem_primeFactors hl)
      (Nat.pos_of_mem_primeFactors hl)).ne' (by omega : 1 < a)
    omega
  calc prodDef_132 (a ^ n - 1) ≤ ∏ l ∈ n.primeFactors, (a ^ (n / l) - 1) := by
        refine Nat.le_of_dvd (prod_pos hpos) (prod_primes_dvd _
          (fun p hp => (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).prime) fun p hp => ?_)
        obtain ⟨hp, hp1⟩ := mem_filter.1 hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hdvd := Nat.dvd_of_mem_primeFactors hp
        have hsq : ¬p ^ 2 ∣ a ^ n - 1 := by
          rw [hpp.pow_dvd_iff_le_factorization (Nat.mem_primeFactors.1 hp).2.2, hp1]
          omega
        obtain ⟨l, hl, matrix_linear_eq_lem_8968⟩ :=
          core_arithmetic_exists_of_zmod_lem_4 (by omega) hn hdvd (h p hpp hdvd hsq)
        exact matrix_linear_eq_lem_8968.trans (dvd_prod_of_mem _ hl)
    _ ≤ ∏ l ∈ n.primeFactors, a ^ (n / l) := prod_le_prod fun _ _ => Nat.sub_le _ _
    _ = a ^ ∑ l ∈ n.primeFactors, n / l := prod_pow_eq_pow_sum _ _ _

private lemma prime_card_ncard_exists_lem (h_step_hyp_56470 : IsPrimeNePred8) {a N X : ℕ}
    (ha : 2 ≤ a) (hX : a ^ N ≤ X) :
    {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ ¬ p ^ 2 ∣ a ^ n - 1 ∧
      orderOf (a : ZMod p) = n}.ncard ≤
      ((Finset.range (X + 1)).filter
        (fun p => p.Prime ∧ ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1)).card := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun n => Classical.epsilon fun p : ℕ => p.Prime ∧
    p ∣ a ^ n - 1 ∧ ¬ p ^ 2 ∣ a ^ n - 1 ∧ orderOf (a : ZMod p) = n) ?_ ?_
  · rintro n ⟨hn, hnN, hex⟩
    obtain ⟨hp, hdvd, hsq, -⟩ := Classical.epsilon_spec hex
    have hpos : 0 < a ^ n - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega))
    have hle := (Nat.le_of_dvd hpos hdvd).trans
      ((Nat.sub_le _ _).trans ((Nat.pow_le_pow_right (by omega) hnN).trans hX))
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨by omega, hp, h_step_hyp_56470 a n _ ha hp hdvd hsq⟩
  · rintro m ⟨-, -, hm⟩ n ⟨-, -, hn⟩ h
    have hm' := (Classical.epsilon_spec hm).2.2.2
    have hn' := (Classical.epsilon_spec hn).2.2.2
    simp only at h
    rw [h] at hm'
    exact hm'.symm.trans hn'

private lemma prime_zmod_dvd_lem {K : ℕ} (hK : IsPolynomialRingsLePred152 (1 / 24) K)
    {a n : ℕ} (ha : 2 ≤ a) (hs : IsSumLePred42 n ≤ 5 / 6)
    (hn : 84 + 24 * Nat.log 2 K ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ ¬p ^ 2 ∣ a ^ n - 1 ∧ orderOf (a : ZMod p) = n := by
  by_contra! h
  have hn1 : 1 ≤ n := by omega
  have polynomial_rings_lt_lem_106 : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have ha0 : (0 : ℝ) < a := by linarith
  have matrix_linear_eq_lem_5150 : ((∑ l ∈ n.primeFactors, n / l : ℕ) : ℝ) = n * IsSumLePred42 n := by
    rw [IsSumLePred42, mul_sum, Nat.cast_sum]
    refine sum_congr rfl fun l hl => ?_
    rw [Nat.cast_div (Nat.dvd_of_mem_primeFactors hl)
      (by exact_mod_cast (Nat.pos_of_mem_primeFactors hl).ne'), div_eq_mul_inv]
  have hu : (prodDef_132 (a ^ n - 1) : ℝ) ≤ (a : ℝ) ^ ((n : ℝ) * (5 / 6)) :=
    calc (prodDef_132 (a ^ n - 1) : ℝ) ≤ ((a ^ ∑ l ∈ n.primeFactors, n / l : ℕ) : ℝ) := by
          exact_mod_cast sum_le_of_prime_zmod_lem ha (by omega) h
      _ = (a : ℝ) ^ ((n : ℝ) * IsSumLePred42 n) := by
          rw [← matrix_linear_eq_lem_5150, Real.rpow_natCast]
          push_cast
          rfl
      _ ≤ (a : ℝ) ^ ((n : ℝ) * (5 / 6)) := Real.rpow_le_rpow_of_exponent_le polynomial_rings_lt_lem_106 (by gcongr)
  have core_arithmetic_eq_lem_15176 := hK a n ha hn1
  have hm : ((a ^ n - 1 : ℕ) : ℝ) =
      prodDef_132 (a ^ n - 1) * (((a ^ n - 1) / prodDef_132 (a ^ n - 1) : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (prime_sum_zmod_ne_zero_lem _)]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (a : ℝ) ^ ((n : ℝ) - 1) ≤ ((a ^ n - 1 : ℕ) : ℝ) := by
    have hlt : a ^ (n - 1) < a ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [← Nat.cast_pred hn1, Real.rpow_natCast]
    exact_mod_cast Nat.le_sub_one_of_lt hlt
  have hsq : ((K : ℝ) * (a : ℝ) ^ 2) ^ 2 = (K : ℝ) ^ 2 * (a : ℝ) ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hsplit : (a : ℝ) ^ ((n : ℝ) - 1) =
      (a : ℝ) ^ ((n : ℝ) / 12 - 5) * (a : ℝ) ^ ((n : ℝ) * (5 / 6) + 4 + 2 * (1 / 24) * n) := by
    rw [← Real.rpow_add ha0]
    ring_nf
  have hrhs : (a : ℝ) ^ ((n : ℝ) * (5 / 6)) * (((K : ℝ) * (a : ℝ) ^ 2) ^ 2 *
      (a : ℝ) ^ (2 * (1 / 24) * (n : ℝ))) =
      (K : ℝ) ^ 2 * (a : ℝ) ^ ((n : ℝ) * (5 / 6) + 4 + 2 * (1 / 24) * n) := by
    rw [hsq, Real.rpow_add ha0, Real.rpow_add ha0]
    ring
  have h_step_hyp_19300 : (a : ℝ) ^ ((n : ℝ) / 12 - 5) ≤ (K : ℝ) ^ 2 := by
    have h_eq_hyp_1326 : (a : ℝ) ^ ((n : ℝ) - 1) ≤ (a : ℝ) ^ ((n : ℝ) * (5 / 6)) *
        (((K : ℝ) * (a : ℝ) ^ 2) ^ 2 * (a : ℝ) ^ (2 * (1 / 24) * (n : ℝ))) := by
      refine polynomial_rings_le_of_mvpoly_poly_lem_152.trans ?_
      rw [hm]
      gcongr
    rw [hsplit, hrhs] at h_eq_hyp_1326
    exact le_of_mul_le_mul_right h_eq_hyp_1326 (by positivity)
  have hK2 : (K : ℝ) ^ 2 < 2 ^ ((2 * Nat.log 2 K + 2 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) K
    have : K ^ 2 < 2 ^ (2 * Nat.log 2 K + 2) := by
      calc K ^ 2 < (2 ^ (Nat.log 2 K).succ) ^ 2 := Nat.pow_lt_pow_left hlt two_ne_zero
        _ = 2 ^ (2 * Nat.log 2 K + 2) := by rw [← pow_mul]; congr 1; omega
    exact_mod_cast this
  have ht : ((2 * Nat.log 2 K + 2 : ℕ) : ℝ) ≤ (n : ℝ) / 12 - 5 := by
    have : ((84 + 24 * Nat.log 2 K : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this ⊢
    linarith
  have h_step_hyp_51396 : (2 : ℝ) ^ ((2 * Nat.log 2 K + 2 : ℕ) : ℝ) ≤ (a : ℝ) ^ ((n : ℝ) / 12 - 5) :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht).trans
      (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast ha) ((Nat.cast_nonneg _).trans ht))
  linarith

theorem abs_eq_lem_592 : IsCoreArithmeticEqPred3044 := by
  classical
  intro K hK a X ha
  rw [show (1 : ℝ) / (((23 : ℕ) : ℝ) + 1) = 1 / 24 by norm_num] at hK
  rcases Nat.eq_zero_or_pos X with rfl | h_step_hyp_61424
  · simp
  set c := 84 + 24 * Nat.log 2 K with hc
  set N := Nat.log a X with h_step_hyp_57466
  set schemes_curves_prop_lem_1272 := {n ∈ Ioc 0 N | 5 / 6 < IsSumLePred42 n}
  set small := {n ∈ Ioc 0 N | n < c}
  set good := {n ∈ Ioc 0 N | IsSumLePred42 n ≤ 5 / 6 ∧ c ≤ n}
  have h_step_hyp_23802 : (#schemes_curves_prop_lem_1272 : ℝ) * (5 / 6) ≤ 2 / 3 * N :=
    calc (#schemes_curves_prop_lem_1272 : ℝ) * (5 / 6) = #schemes_curves_prop_lem_1272 • (5 / 6 : ℝ) := by rw [nsmul_eq_mul]
      _ ≤ ∑ n ∈ schemes_curves_prop_lem_1272, IsSumLePred42 n :=
          card_nsmul_le_sum _ _ _ fun n hn => (mem_filter.1 hn).2.le
      _ ≤ ∑ n ∈ Ioc 0 N, IsSumLePred42 n :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ =>
            sum_nonneg fun l _ => by positivity
      _ ≤ 2 / 3 * N := sum_le_lem_1160 N
  have h_step_hyp_47216 : #small ≤ c :=
    (card_le_card fun n hn => mem_range.2 (mem_filter.1 hn).2).trans (card_range c).le
  have hcard : N ≤ #schemes_curves_prop_lem_1272 + #small + #good := by
    have hcover : Ioc 0 N ⊆ schemes_curves_prop_lem_1272 ∪ small ∪ good := fun n hn => by
      simp only [schemes_curves_prop_lem_1272, small, good, mem_union, mem_filter, hn, true_and]
      by_cases h1 : 5 / 6 < IsSumLePred42 n
      · exact Or.inl (Or.inl h1)
      by_cases h2 : n < c
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨not_lt.1 h1, not_lt.1 h2⟩
    calc N = #(Ioc 0 N) := by simp
      _ ≤ #(schemes_curves_prop_lem_1272 ∪ small ∪ good) := card_le_card hcover
      _ ≤ #schemes_curves_prop_lem_1272 + #small + #good :=
          (card_union_le (schemes_curves_prop_lem_1272 ∪ small) good).trans (add_le_add_left (card_union_le schemes_curves_prop_lem_1272 small) _)
  have h_step_hyp_58940 : (good : Set ℕ) ⊆ {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧
      ¬p ^ 2 ∣ a ^ n - 1 ∧ orderOf (a : ZMod p) = n} := fun n hn => by
    simp only [good, coe_filter, mem_Ioc] at hn
    exact ⟨hn.1.1, hn.1.2, prime_zmod_dvd_lem hK ha hn.2.1 hn.2.2⟩
  have hfin : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧
      ¬p ^ 2 ∣ a ^ n - 1 ∧ orderOf (a : ZMod p) = n}.Finite :=
    (Set.finite_Iic N).subset fun n hn => hn.2.1
  have hprimes := (Set.ncard_le_ncard h_step_hyp_58940 hfin).trans (prime_card_ncard_exists_lem
    core_arithmetic_ne_zero_lem_62 ha (Nat.pow_log_le_self a h_step_hyp_61424.ne'))
  rw [Set.ncard_coe_finset] at hprimes
  have key : (N : ℝ) ≤ 5 * (#good + c) := by
    have h1 : (N : ℝ) ≤ #schemes_curves_prop_lem_1272 + #small + #good := by exact_mod_cast hcard
    have h2 : (#small : ℝ) ≤ c := by exact_mod_cast h_step_hyp_47216
    linarith
  have artin_galois_eq_lem_4406 : N ≤ 5 * (#good + c) := by exact_mod_cast key
  omega

end Corollaries.CoreArithmeticNs3664
