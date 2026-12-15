module
public import Proofs.AbelianHeights.CorollariesLogNormAbs

@[expose] public section

namespace Corollaries

private lemma log_sum_mem_lem_24 {n : ℕ} (hn : n ≠ 0) :
    ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p = Real.log n := by
  have coeff_ne_zero_of_val_lem : ∀ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) ≠ 0 := fun p hp => by
    exact_mod_cast (pow_pos (Nat.pos_of_mem_primeFactors hp) _).ne'
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Real.log_prod coeff_ne_zero_of_val_lem]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.cast_pow, Real.log_pow]

private lemma log_sum_ne_lem {n : ℕ} (hn : n ≠ 0) :
    ∑ p ∈ n.primeFactors, Real.log p ≤ Real.log n := by
  rw [← log_sum_mem_lem_24 hn]
  refine Finset.sum_le_sum fun p hp => ?_
  have h1 : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have h_eq_hyp_8490 : (1 : ℝ) ≤ n.factorization p := by exact_mod_cast h1
  have h2 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  nlinarith

private lemma log_sum_le_lem_80 {n : ℕ} (hn : n ≠ 0) :
    57 * ∑ p ∈ n.primeFactors with 56 < n.factorization p, Real.log p ≤ Real.log n := by
  rw [← log_sum_mem_lem_24 hn, Finset.mul_sum]
  calc ∑ p ∈ n.primeFactors with 56 < n.factorization p, 57 * Real.log p
      ≤ ∑ p ∈ n.primeFactors with 56 < n.factorization p,
          (n.factorization p : ℝ) * Real.log p := by
        refine Finset.sum_le_sum fun p hp => ?_
        have h0 := (Finset.mem_filter.1 hp).2
        have h1 : (57 : ℝ) ≤ n.factorization p := by
          exact_mod_cast (by omega : 57 ≤ n.factorization p)
        have h2 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
        nlinarith
    _ ≤ ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

private lemma witt_subspace_dvd_of_prime_lem_16 {p e : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3)
    {m z : ℤ} (hm : m ∣ 6 ^ 3) (h : (p : ℤ) ^ e ∣ m * z) : (p : ℤ) ^ e ∣ z := by
  have core_arithmetic_eq_lem_23628 : Nat.Coprime p (2 * 3) :=
    Nat.Coprime.mul_right ((Nat.coprime_primes hp Nat.prime_two).2 h2)
      ((Nat.coprime_primes hp Nat.prime_three).2 h3)
  have hc : IsCoprime ((p : ℤ) ^ e) (6 ^ 3) := by
    have := Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow e 3 core_arithmetic_eq_lem_23628)
    exact_mod_cast this
  exact (hc.of_isCoprime_of_dvd_right hm).dvd_of_dvd_mul_left h

private lemma witt_subspace_le_lem_956 {A B : ℤ} (hAB : IsPrimeDvdPred4 A B) :
    ∃ x y u : ℤ, 0 < u ∧ u ≤ 6 ∧ x * u ^ 4 = -12 * A ∧ y * u ^ 6 = 108 * B ∧
      IsPrimeDvdPred4 x y := by
  have h2 := hAB 2 Nat.prime_two
  have h3 := hAB 3 Nat.prime_three
  norm_num at h2 h3
  obtain ⟨x, y, u, hu0, h_ne_zero_hyp_1914, hx, hy, hx2, hx3⟩ : ∃ x y u : ℤ, 0 < u ∧ u ≤ 6 ∧
      x * u ^ 4 = -12 * A ∧ y * u ^ 6 = 108 * B ∧ ¬ ((16 : ℤ) ∣ x ∧ (64 : ℤ) ∣ y) ∧
      ¬ ((81 : ℤ) ∣ x ∧ (729 : ℤ) ∣ y) := by
    by_cases c2 : (16 : ℤ) ∣ 12 * A ∧ (64 : ℤ) ∣ 108 * B <;>
      by_cases matrix_linear_eq_lem_12938 : (81 : ℤ) ∣ 12 * A ∧ (729 : ℤ) ∣ 108 * B
    · refine ⟨-12 * A / 1296, 108 * B / 46656, 6, by norm_num, le_rfl, ?_, ?_, ?_, ?_⟩
      · rw [show (6 : ℤ) ^ 4 = 1296 by norm_num]; omega
      · rw [show (6 : ℤ) ^ 6 = 46656 by norm_num]; omega
      · omega
      · omega
    · refine ⟨-12 * A / 16, 108 * B / 64, 2, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
      · rw [show (2 : ℤ) ^ 4 = 16 by norm_num]; omega
      · rw [show (2 : ℤ) ^ 6 = 64 by norm_num]; omega
      · omega
      · omega
    · refine ⟨-12 * A / 81, 108 * B / 729, 3, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
      · rw [show (3 : ℤ) ^ 4 = 81 by norm_num]; omega
      · rw [show (3 : ℤ) ^ 6 = 729 by norm_num]; omega
      · omega
      · omega
    · refine ⟨-12 * A, 108 * B, 1, by norm_num, by norm_num, by ring, by ring, ?_, ?_⟩
      · omega
      · omega
  refine ⟨x, y, u, hu0, h_ne_zero_hyp_1914, hx, hy, fun p hp hxy => ?_⟩
  obtain ⟨h4, core_arithmetic_eq_lem_23628⟩ := hxy
  by_cases hp2 : p = 2
  · subst hp2
    norm_num at h4 core_arithmetic_eq_lem_23628
    exact hx2 ⟨h4, core_arithmetic_eq_lem_23628⟩
  by_cases hp3 : p = 3
  · subst hp3
    norm_num at h4 core_arithmetic_eq_lem_23628
    exact hx3 ⟨h4, core_arithmetic_eq_lem_23628⟩
  refine hAB p hp ⟨?_, ?_⟩
  · refine witt_subspace_dvd_of_prime_lem_16 hp hp2 hp3 (m := -12) (by norm_num) ?_
    rw [← hx]
    exact dvd_mul_of_dvd_left h4 _
  · refine witt_subspace_dvd_of_prime_lem_16 hp hp2 hp3 (m := 108) (by norm_num) ?_
    rw [← hy]
    exact dvd_mul_of_dvd_left core_arithmetic_eq_lem_23628 _

private lemma log_sum_le_lem_90 (x k : ℤ) :
    Real.log (prodDef_90 x k) ≤ 2 * ∑ p ∈ k.natAbs.primeFactors, Real.log p := by
  have coeff_ne_zero_of_val_lem : ∀ p ∈ k.natAbs.primeFactors,
      (((if (p : ℤ) ∣ x then p ^ 2 else p : ℕ)) : ℝ) ≠ 0 := fun p hp => by
    have := Nat.pos_of_mem_primeFactors hp
    split_ifs
    · exact_mod_cast (pow_pos this 2).ne'
    · exact_mod_cast this.ne'
  unfold prodDef_90
  rw [Nat.cast_prod, Real.log_prod coeff_ne_zero_of_val_lem, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have h0 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  split_ifs
  · rw [Nat.cast_pow, Real.log_pow]
    norm_num
  · linarith

private lemma abelian_heights_lt_lem_28 (x k : ℤ) : 0 < prodDef_90 x k := by
  unfold prodDef_90
  refine Finset.prod_pos fun p hp => ?_
  have := Nat.pos_of_mem_primeFactors hp
  split_ifs
  · positivity
  · exact this

private lemma log_sum_le_lem_170 (A B : ℤ) (hD : wittSubspaceDef_222 A B ≠ 0) :
    ∑ p ∈ (wittSubspaceDef_222 A B).natAbs.primeFactors, Real.log p ≤
      ∑ p ∈ IsPadicValLePred A B, Real.log p + ∑ p ∈ Finset.range 5, Real.log p +
        Real.log (wittSubspaceDef_222 A B).natAbs / 57 := by
  set D := wittSubspaceDef_222 A B with h_step_hyp_33764
  have hn : D.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hD
  have hsplit := Finset.sum_filter_add_sum_filter_not D.natAbs.primeFactors
    (fun p => 5 ≤ p ∧ padicValInt p D ≤ 56) (fun p => Real.log (p : ℝ))
  have h_step_hyp_22218 := Finset.sum_filter_add_sum_filter_not
    (D.natAbs.primeFactors.filter fun p => ¬ (5 ≤ p ∧ padicValInt p D ≤ 56))
    (fun p => p < 5) (fun p => Real.log (p : ℝ))
  have h_step_hyp_47216 : ∑ p ∈ (D.natAbs.primeFactors.filter
      fun p => ¬ (5 ≤ p ∧ padicValInt p D ≤ 56)).filter (fun p => p < 5), Real.log (p : ℝ) ≤
        ∑ p ∈ Finset.range 5, Real.log p := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
      fun p _ _ => Real.log_natCast_nonneg p
    exact Finset.mem_range.2 (Finset.mem_filter.1 hp).2
  have h_step_hyp_39496 : ∑ p ∈ (D.natAbs.primeFactors.filter
      fun p => ¬ (5 ≤ p ∧ padicValInt p D ≤ 56)).filter (fun p => ¬ p < 5), Real.log (p : ℝ) ≤
        ∑ p ∈ D.natAbs.primeFactors with 56 < D.natAbs.factorization p, Real.log p := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
      fun p _ _ => Real.log_natCast_nonneg p
    simp only [Finset.mem_filter] at hp ⊢
    obtain ⟨⟨hpf, hnot⟩, h5⟩ := hp
    refine ⟨hpf, ?_⟩
    have core_arithmetic_eq_lem_15176 : padicValInt p D = D.natAbs.factorization p := by
      rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hpf)]
      rfl
    omega
  have hh := log_sum_le_lem_80 hn
  have h_log_sum_mem_hyp_6 : ∑ p ∈ IsPadicValLePred A B, Real.log (p : ℝ) =
      ∑ p ∈ D.natAbs.primeFactors with 5 ≤ p ∧ padicValInt p D ≤ 56, Real.log (p : ℝ) := rfl
  rw [h_log_sum_mem_hyp_6]
  linarith


private lemma log_abs_le_lem_202 {t : ℝ} (ht : 0 ≤ t) : Real.log t ≤ t := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, Real.log_zero]
  · linarith [Real.log_le_sub_one_of_pos h]

theorem witt_subspace_eq_lem_2206 : IsAbelianHeightsEqPred62 := by
  intro K hK A B hD hAB
  obtain ⟨x, y, u, hu0, h_ne_zero_hyp_1914, hx, hy, hxy⟩ := witt_subspace_le_lem_956 hAB
  have hk : (x ^ 3 - y ^ 2) * u ^ 12 = -432 * wittSubspaceDef_222 A B := by
    have e : (x ^ 3 - y ^ 2) * u ^ 12 = (x * u ^ 4) ^ 3 - (y * u ^ 6) ^ 2 := by ring
    rw [e, hx, hy, wittSubspaceDef_222]
    ring
  have core_arithmetic_exists_lem_758 : x ^ 3 - y ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hk
    exact hD (by omega)
  have hH := hK x y (fun h => core_arithmetic_exists_lem_758 (by rw [h, sub_self])) hxy
  rw [show (1 - 5 * (1 / 50 : ℝ)) / 6 = 3 / 20 by norm_num,
    show (1 : ℝ) + 1 / 50 = 51 / 50 by norm_num] at hH
  set k := x ^ 3 - y ^ 2 with h_step_hyp_58644
  set Q : ℝ := (prodDef_90 x k : ℝ) with h_step_hyp_17932
  have h_step_hyp_9322 : 1 ≤ Q := by
    rw [h_step_hyp_17932]
    exact_mod_cast abelian_heights_lt_lem_28 x k
  set PolynomialRingsNs1530 : ℤ := max (max (|x| ^ 3) (y ^ 2)) |k| with h_le_hyp_7514
  have h_le_hyp_2412 : 1 ≤ PolynomialRingsNs1530 := le_trans (Int.one_le_abs core_arithmetic_exists_lem_758) (le_max_right _ _)
  have h_le_hyp_8524 : (1 : ℝ) ≤ (PolynomialRingsNs1530 : ℝ) := by exact_mod_cast h_le_hyp_2412
  have h_abs_le_hyp_248 : ((|x| ^ 3 : ℤ) : ℝ) ≤ (PolynomialRingsNs1530 : ℝ) := by
    exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
  have h_le_hyp_13086 : ((y ^ 2 : ℤ) : ℝ) ≤ (PolynomialRingsNs1530 : ℝ) := by
    exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
  push_cast at h_abs_le_hyp_248 h_le_hyp_13086
  have h_lt_hyp_1442 : 0 < (PolynomialRingsNs1530 : ℝ) ^ (3 / 20 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have h_ideal_norm_ideal_lt_hyp_12 : (0 : ℝ) < K := by
    rcases (Nat.cast_nonneg K : (0 : ℝ) ≤ K).eq_or_lt with h | h
    · rw [← h, zero_mul] at hH
      linarith
    · exact h
  have h_lt_hyp_2086 : 0 < Q ^ (51 / 50 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have h_log_hyp_368 : (3 / 20) * Real.log (PolynomialRingsNs1530 : ℝ) ≤ Real.log K + (51 / 50) * Real.log Q := by
    have h1 := Real.log_le_log h_lt_hyp_1442 hH
    rwa [Real.log_rpow (by linarith), Real.log_mul h_ideal_norm_ideal_lt_hyp_12.ne' h_lt_hyp_2086.ne',
      Real.log_rpow (by linarith)] at h1
  have h_le_hyp_6554 : (0 : ℝ) < u := by exact_mod_cast hu0
  have h_le_hyp_15354 : (u : ℝ) ≤ 6 := by exact_mod_cast h_ne_zero_hyp_1914
  have hxR : |(x : ℝ)| * (u : ℝ) ^ 4 = 12 * |(A : ℝ)| := by
    have := congrArg (fun t : ℤ => |(t : ℝ)|) hx
    simp only [Int.cast_mul, Int.cast_pow, abs_mul, abs_pow, abs_of_pos h_le_hyp_6554, Int.cast_neg] at this
    rw [this]
    norm_num
  have hyR : |(y : ℝ)| * (u : ℝ) ^ 6 = 108 * |(B : ℝ)| := by
    have := congrArg (fun t : ℤ => |(t : ℝ)|) hy
    simp only [Int.cast_mul, Int.cast_pow, abs_mul, abs_pow, abs_of_pos h_le_hyp_6554] at this
    rw [this]
    norm_num
  have h_lt_hyp_562 : (u : ℝ) ^ 4 ≤ 6 ^ 4 := pow_le_pow_left₀ h_le_hyp_6554.le h_le_hyp_15354 4
  have h_le_hyp_6360 : (u : ℝ) ^ 6 ≤ 6 ^ 6 := pow_le_pow_left₀ h_le_hyp_6554.le h_le_hyp_15354 6
  have h_step_hyp_5936 : |(A : ℝ)| ≤ 6 ^ 4 * |(x : ℝ)| := by
    have := abs_nonneg (x : ℝ)
    have := abs_nonneg (A : ℝ)
    nlinarith
  have h_le_hyp_1480 : |(B : ℝ)| ≤ 6 ^ 6 * |(y : ℝ)| := by
    have := abs_nonneg (y : ℝ)
    have := abs_nonneg (B : ℝ)
    nlinarith
  have val_fld_2980 : |(A : ℝ)| ^ 3 ≤ 6 ^ 12 * |(x : ℝ)| ^ 3 := by
    calc |(A : ℝ)| ^ 3 ≤ (6 ^ 4 * |(x : ℝ)|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h_step_hyp_5936 3
      _ = 6 ^ 12 * |(x : ℝ)| ^ 3 := by ring
  have val_fld_2436 : (B : ℝ) ^ 2 ≤ 6 ^ 12 * (y : ℝ) ^ 2 := by
    calc (B : ℝ) ^ 2 = |(B : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ (6 ^ 6 * |(y : ℝ)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h_le_hyp_1480 2
      _ = 6 ^ 12 * (y : ℝ) ^ 2 := by rw [mul_pow, sq_abs]; ring
  set M : ℝ := max (max (|(A : ℝ)| ^ 3) ((B : ℝ) ^ 2)) 2 with h_step_hyp_46418
  have matrix_eq_zero_lem_168 : logAbsDef A B = Real.log M := rfl
  have h_lt_hyp_276 : M ≤ 2 * 6 ^ 12 * (PolynomialRingsNs1530 : ℝ) := by
    refine max_le (max_le ?_ ?_) ?_ <;> nlinarith
  have hM1 : 1 ≤ M := le_trans (by norm_num) (le_max_right _ _)
  have h_le_hyp_8764 : Real.log M ≤ Real.log 2 + 12 * Real.log 6 + Real.log (PolynomialRingsNs1530 : ℝ) := by
    calc Real.log M ≤ Real.log (2 * 6 ^ 12 * (PolynomialRingsNs1530 : ℝ)) :=
          Real.log_le_log (by linarith) h_lt_hyp_276
      _ = Real.log 2 + 12 * Real.log 6 + Real.log (PolynomialRingsNs1530 : ℝ) := by
          rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num)
            (by positivity), Real.log_pow]
          push_cast
          ring
  have hD0 : (wittSubspaceDef_222 A B).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hD
  have hdvd : k.natAbs ∣ 432 * (wittSubspaceDef_222 A B).natAbs := by
    have : k ∣ 432 * wittSubspaceDef_222 A B := ⟨-u ^ 12, by linear_combination hk⟩
    have := Int.natAbs_dvd_natAbs.2 this
    rwa [Int.natAbs_mul] at this
  have hsub : k.natAbs.primeFactors ⊆
      (432 : ℕ).primeFactors ∪ (wittSubspaceDef_222 A B).natAbs.primeFactors := by
    rw [← Nat.primeFactors_mul (by norm_num) hD0]
    exact Nat.primeFactors_mono hdvd (by positivity)
  have h_eq_hyp_8506 : ∑ p ∈ k.natAbs.primeFactors, Real.log p ≤
      Real.log 432 + ∑ p ∈ (wittSubspaceDef_222 A B).natAbs.primeFactors, Real.log p := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun p : ℕ => Real.log (p : ℝ)) fun p _ _ => Real.log_natCast_nonneg p
    have h2 := Finset.sum_union_inter (s₁ := (432 : ℕ).primeFactors)
      (s₂ := (wittSubspaceDef_222 A B).natAbs.primeFactors) (f := fun p : ℕ => Real.log (p : ℝ))
    have h3 : 0 ≤ ∑ p ∈ (432 : ℕ).primeFactors ∩ (wittSubspaceDef_222 A B).natAbs.primeFactors,
        Real.log (p : ℝ) := Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
    have h4 := log_sum_ne_lem (n := 432) (by norm_num)
    push_cast at h4
    linarith
  have h_finrank_hyp_62 := log_sum_le_lem_90 x k
  have h_step_hyp_56438 := log_sum_le_lem_170 A B hD
  have h_le_hyp_1704 : Real.log (wittSubspaceDef_222 A B).natAbs ≤ Real.log 31 + Real.log M := by
    have habs : ((wittSubspaceDef_222 A B).natAbs : ℝ) ≤ 31 * M := by
      rw [Nat.cast_natAbs, wittSubspaceDef_222]
      push_cast
      have h1 : |(A : ℝ)| ^ 3 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
      have h2 : (B : ℝ) ^ 2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
      calc |4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2| ≤ |4 * (A : ℝ) ^ 3| + |27 * (B : ℝ) ^ 2| :=
            abs_add_le _ _
        _ = 4 * |(A : ℝ)| ^ 3 + 27 * (B : ℝ) ^ 2 := by
            rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (B : ℝ))]
            norm_num
        _ ≤ 31 * M := by linarith
    have hpos : (0 : ℝ) < (wittSubspaceDef_222 A B).natAbs := by exact_mod_cast Nat.pos_of_ne_zero hD0
    calc Real.log (wittSubspaceDef_222 A B).natAbs ≤ Real.log (31 * M) := Real.log_le_log hpos habs
      _ = Real.log 31 + Real.log M := Real.log_mul (by norm_num) (by linarith)
  have h_lt_hyp_1466 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have h_log_hyp_88 : Real.log 432 = 4 * Real.log 2 + 3 * Real.log 3 := by
    rw [show (432 : ℝ) = 2 ^ 4 * 3 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have val_fld_2704 : ∑ p ∈ Finset.range 5, Real.log (p : ℝ) ≤ 10 := by
    calc ∑ p ∈ Finset.range 5, Real.log (p : ℝ) ≤ ∑ p ∈ Finset.range 5, (p : ℝ) :=
          Finset.sum_le_sum fun p _ => log_abs_le_lem_202 (Nat.cast_nonneg p)
      _ = 10 := by
          simp only [Finset.sum_range_succ, Finset.sum_range_zero]
          norm_num
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := log_abs_le_lem_202 (by norm_num : (0 : ℝ) ≤ 2)
  have h_log_le_hyp_540 := log_abs_le_lem_202 (by norm_num : (0 : ℝ) ≤ 3)
  have h_le_hyp_9492 := log_abs_le_lem_202 (by norm_num : (0 : ℝ) ≤ 6)
  have h_le_hyp_14852 := log_abs_le_lem_202 (by norm_num : (0 : ℝ) ≤ 31)
  have h_eq_hyp_1922 := log_abs_le_lem_202 (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
  have h31 : 0 ≤ Real.log 31 := Real.log_nonneg (by norm_num)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h_le_hyp_4022 : 0 ≤ ∑ p ∈ IsPadicValLePred A B, Real.log (p : ℝ) :=
    Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  rw [matrix_eq_zero_lem_168, abelianHeightsDef_782]
  push_cast
  linarith

end Corollaries
