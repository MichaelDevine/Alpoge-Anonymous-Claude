module
public import Proofs.WittSubspace.CorollariesAbelianHeights798

public section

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

theorem witt_subspace_eq_lem_3384 : IsWittSubspaceEqPred1270 := by
  intro h_eq_hyp_1224
  obtain ⟨C, hC⟩ := h_eq_hyp_1224 1 one_pos
  refine ⟨(Real.log 2 + 12 * Real.log 6 + Real.log (max C 1) + 14 * Real.log 432 +
    14 * ∑ p ∈ Finset.range 5, Real.log p + Real.log 31) / 14, fun A B hD hAB => ?_⟩
  obtain ⟨x, y, u, hu0, h_ne_zero_hyp_1914, hx, hy, hxy⟩ := witt_subspace_le_lem_956 hAB
  have hk : (x ^ 3 - y ^ 2) * u ^ 12 = -432 * wittSubspaceDef_222 A B := by
    have e : (x ^ 3 - y ^ 2) * u ^ 12 = (x * u ^ 4) ^ 3 - (y * u ^ 6) ^ 2 := by ring
    rw [e, hx, hy, wittSubspaceDef_222]
    ring
  have core_arithmetic_exists_lem_758 : x ^ 3 - y ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hk
    exact hD (by omega)
  have hH := hC x y (fun h => core_arithmetic_exists_lem_758 (by rw [h, sub_self])) hxy
  rw [show (6 : ℝ) + 1 = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hH
  push_cast at hH
  set k := x ^ 3 - y ^ 2 with h_step_hyp_58644
  set Q : ℝ := (prodDef_90 x k : ℝ) with h_step_hyp_17932
  have h_step_hyp_9322 : 1 ≤ Q := by
    rw [h_step_hyp_17932]
    exact_mod_cast abelian_heights_lt_lem_28 x k
  have h_le_hyp_9634 : 1 ≤ Q ^ 7 := one_le_pow₀ h_step_hyp_9322
  set C₁ := max C 1 with hC₁
  have h_le_hyp_10612 : 1 ≤ C₁ := le_max_right _ _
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
  have h_step_hyp_48178 : |(x : ℝ)| ^ 3 ≤ C * Q ^ 7 :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have h_step_hyp_10622 : (y : ℝ) ^ 2 ≤ C * Q ^ 7 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have h_det_ne_zero_hyp_2 : C * Q ^ 7 ≤ C₁ * Q ^ 7 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have h_lt_hyp_276 : M ≤ 2 * 6 ^ 12 * C₁ * Q ^ 7 := by
    have h1 : 1 ≤ C₁ * Q ^ 7 := one_le_mul_of_one_le_of_one_le h_le_hyp_10612 h_le_hyp_9634
    refine max_le (max_le ?_ ?_) ?_ <;> nlinarith
  have hM1 : 1 ≤ M := le_trans (by norm_num) (le_max_right _ _)
  have h_le_hyp_8764 : Real.log M ≤ Real.log 2 + 12 * Real.log 6 + Real.log C₁ + 7 * Real.log Q := by
    calc Real.log M ≤ Real.log (2 * 6 ^ 12 * C₁ * Q ^ 7) :=
          Real.log_le_log (by linarith) h_lt_hyp_276
      _ = Real.log 2 + 12 * Real.log 6 + Real.log C₁ + 7 * Real.log Q := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
            (by positivity), Real.log_mul (by norm_num) (by norm_num), Real.log_pow,
            Real.log_pow]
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
  have h31 : 0 ≤ Real.log 31 := Real.log_nonneg (by norm_num)
  rw [matrix_eq_zero_lem_168]
  linarith

end Corollaries
