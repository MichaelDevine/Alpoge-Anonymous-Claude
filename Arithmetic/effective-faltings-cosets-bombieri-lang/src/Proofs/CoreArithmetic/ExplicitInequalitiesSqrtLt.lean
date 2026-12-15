module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic2026

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries Arithmetic2.CoreArithmeticNs1844 Finset

namespace CoreArithmeticNs3122

private lemma sqrt_lt_lem (m : ℕ) : prodDef_132 m ∣ m :=
  prod_primes_dvd m (fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).prime)
    fun _ hp => Nat.dvd_of_mem_primeFactors (mem_filter.1 hp).1

private lemma sqrt_lt_lem_14 : (1 : ℝ) < (1 + Real.sqrt 5) / 2 := by
  have : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma sqrt_sum_prod_le_lem (h_log_norm_eventually_hyp : CoreArithmeticNs1112) (n : ℕ) :
    ((∏ l ∈ n.primeFactors, Nat.fib (n / l) : ℕ) : ℝ) ≤
      ((1 + Real.sqrt 5) / 2) ^ ((n : ℝ) * ∑ l ∈ n.primeFactors, (1 / l : ℝ)) := by
  have hφ := sqrt_lt_lem_14
  set φ := (1 + Real.sqrt 5) / 2
  have core_arithmetic_exists_lem_630 : ∀ l ∈ n.primeFactors, (Nat.fib (n / l) : ℝ) ≤ φ ^ (n / l) := fun l hl => by
    have h_ne_zero_hyp_608 : 0 < l := Nat.pos_of_mem_primeFactors hl
    have hle : l ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (by rintro rfl; simp at hl))
      (Nat.dvd_of_mem_primeFactors hl)
    exact (h_log_norm_eventually_hyp (n / l) (Nat.div_pos hle h_ne_zero_hyp_608)).2
  calc ((∏ l ∈ n.primeFactors, Nat.fib (n / l) : ℕ) : ℝ)
      = ∏ l ∈ n.primeFactors, (Nat.fib (n / l) : ℝ) := by push_cast; rfl
    _ ≤ ∏ l ∈ n.primeFactors, φ ^ (n / l) :=
        prod_le_prod₀ (fun _ _ => by positivity) core_arithmetic_exists_lem_630
    _ = φ ^ (∑ l ∈ n.primeFactors, n / l) := prod_pow_eq_pow_sum _ _ _
    _ = φ ^ ((∑ l ∈ n.primeFactors, n / l : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ φ ^ ((n : ℝ) * ∑ l ∈ n.primeFactors, (1 / l : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hφ.le
        rw [Nat.cast_sum, mul_sum]
        refine sum_le_sum fun l _ => ?_
        rw [mul_one_div]
        exact Nat.cast_div_le

private lemma log_sqrt_sum_le_lem (h_step_hyp_56470 : CoreArithmeticNs3400) (h_log_norm_eventually_hyp : CoreArithmeticNs1112)
    {C : ℝ} (val_fld_5610 : 1 ≤ C) {n : ℕ} (hn : 1 ≤ n) (hno : ∀ p : ℕ, ¬ IsPrimeLePred102 p n)
    (deriv_coeff_nat_deg_le_lem_6 : ((Nat.fib n / prodDef_132 (Nat.fib n) : ℕ) : ℝ) ≤ C * (Nat.fib n : ℝ) ^ (1 / 16 : ℝ)) :
    15 / 16 * ((n : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) - Real.log 3) ≤
      (n : ℝ) * (∑ l ∈ n.primeFactors, (1 / l : ℝ)) * Real.log ((1 + Real.sqrt 5) / 2) +
        Real.log C := by
  have hφ := sqrt_lt_lem_14
  set φ := (1 + Real.sqrt 5) / 2
  set S := ∑ l ∈ n.primeFactors, (1 / l : ℝ)
  set F := (Nat.fib n : ℝ)
  have val_fld_1424 : 1 ≤ F := by
    have h : 1 ≤ Nat.fib n := Nat.fib_pos.2 hn
    show (1 : ℝ) ≤ (Nat.fib n : ℝ)
    exact_mod_cast h
  have hF0 : 0 < F := by linarith
  have val_fld_5594 : 0 < C := by linarith
  have hsplit : F = (prodDef_132 (Nat.fib n) : ℝ) *
      ((Nat.fib n / prodDef_132 (Nat.fib n) : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (sqrt_lt_lem _)]
  have h_step_hyp_4904 : (prodDef_132 (Nat.fib n) : ℝ) ≤
      ((∏ l ∈ n.primeFactors, Nat.fib (n / l) : ℕ) : ℝ) := by
    exact_mod_cast h_step_hyp_56470 n hn hno
  have hE : (prodDef_132 (Nat.fib n) : ℝ) ≤ φ ^ ((n : ℝ) * S) :=
    h_step_hyp_4904.trans (sqrt_sum_prod_le_lem h_log_norm_eventually_hyp n)
  have mvpoly_poly_ideal_exists_lem_42 : F ≤ φ ^ ((n : ℝ) * S) * (C * F ^ (1 / 16 : ℝ)) := by
    rw [hsplit] at deriv_coeff_nat_deg_le_lem_6 ⊢
    exact mul_le_mul hE deriv_coeff_nat_deg_le_lem_6 (Nat.cast_nonneg _) (by positivity)
  have h_log_le_hyp_278 : Real.log F ≤ (n : ℝ) * S * Real.log φ + Real.log C +
      1 / 16 * Real.log F := by
    have h := Real.log_le_log hF0 mvpoly_poly_ideal_exists_lem_42
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul val_fld_5594.ne' (by positivity),
      Real.log_rpow (by linarith) _, Real.log_rpow hF0 _] at h
    linarith
  have h_log_le_hyp_794 : (n : ℝ) * Real.log φ ≤ Real.log 3 + Real.log F := by
    have h := Real.log_le_log (by positivity) (h_log_norm_eventually_hyp n hn).1
    rw [Real.log_pow, Real.log_mul (by norm_num) hF0.ne'] at h
    exact h
  linarith

private lemma sqrt_le_lem_28 : (3 / 2 : ℝ) ≤ (1 + Real.sqrt 5) / 2 := by
  have : (2 : ℝ) ≤ Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

private lemma log_sqrt_le_lem_18 : (1 / 3 : ℝ) ≤ Real.log ((1 + Real.sqrt 5) / 2) := by
  have hφ := sqrt_le_lem_28
  have h := Real.one_sub_inv_le_log_of_pos (x := (1 + Real.sqrt 5) / 2) (by linarith)
  have hinv : ((1 + Real.sqrt 5) / 2)⁻¹ ≤ 2 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  linarith

private lemma log_exp_le_lem_26 (C : ℕ) {n : ℕ} (hn : 48 * C + 101 ≤ n) :
    16 * (Real.log (max (C : ℝ) 1) + Real.log 3) ≤
      (n : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) := by
  have hL := log_sqrt_le_lem_18
  have val_fld_5594 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have h_log_hyp_572 : Real.log (max (C : ℝ) 1) ≤ C := by
    have := Real.log_le_sub_one_of_pos (x := max (C : ℝ) 1) (by positivity)
    have : max (C : ℝ) 1 ≤ C + 1 := max_le (by linarith) (by linarith)
    linarith
  have h_log_le_hyp_354 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (x := (3 : ℝ)) (by norm_num)
    linarith
  have hn' : 48 * (C : ℝ) + 101 ≤ n := by exact_mod_cast hn
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end CoreArithmeticNs3122

open CoreArithmeticNs3122 in
theorem core_arithmetic_eq_lem_22926 : CoreArithmeticNs3122 := by
  intro C₀ hC₀ h_step_hyp_56470 h_card_hyp_132 h_log_norm_eventually_hyp N hN
  set C := max (C₀ : ℝ) 1
  have val_fld_5610 : 1 ≤ C := le_max_right _ _
  have hφ := sqrt_lt_lem_14
  set φ := (1 + Real.sqrt 5) / 2
  have hL : 0 < Real.log φ := Real.log_pos hφ
  set M := 48 * C₀ + 101
  set good := {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ IsPrimeLePred102 p n}
  set schemes_curves_prop_lem_1272 := {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (7 / 8 : ℝ) ≤ ∑ l ∈ n.primeFactors, (1 / l : ℝ)}
  set small := Set.Icc 1 M
  have h_eq_hyp_6426 : ∀ n : ℕ, M < n → (∀ p : ℕ, ¬ IsPrimeLePred102 p n) →
      (7 / 8 : ℝ) ≤ ∑ l ∈ n.primeFactors, (1 / l : ℝ) := fun n h_le_hyp_11278 hno => by
    have hn : 1 ≤ n := by omega
    have hb := log_sqrt_sum_le_lem h_step_hyp_56470 h_log_norm_eventually_hyp val_fld_5610 hn hno
      ((hC₀ n hn).trans (by gcongr; exact le_max_left _ _))
    have prop_fld_1452 : 16 * (Real.log C + Real.log 3) ≤ n * Real.log φ := log_exp_le_lem_26 C₀ h_le_hyp_11278.le
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := by exact_mod_cast hn
    by_contra hS
    push Not at hS
    have : (n : ℝ) * (∑ l ∈ n.primeFactors, (1 / l : ℝ)) * Real.log φ <
        n * (7 / 8) * Real.log φ := by gcongr
    nlinarith
  have hcover : Set.Icc 1 N ⊆ good ∪ schemes_curves_prop_lem_1272 ∪ small := fun n hn => by
    obtain ⟨hn1, hnN⟩ := hn
    by_cases h_le_hyp_11278 : n ≤ M
    · exact Or.inr ⟨hn1, h_le_hyp_11278⟩
    by_cases hg : ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ IsPrimeLePred102 p n
    · exact Or.inl (Or.inl ⟨hn1, hnN, hg⟩)
    refine Or.inl (Or.inr ⟨hn1, hnN, h_eq_hyp_6426 n (by omega) fun p hp => ?_⟩)
    have h5 : 5 ≤ M := by omega
    by_cases hp2 : p = 2
    · subst hp2
      exact hp.2.2.2 3 (by norm_num) (by omega) (by decide)
    by_cases prop_fld_1748 : p = 5
    · subst prop_fld_1748
      exact hp.2.2.2 5 (by norm_num) (by omega) (by decide)
    exact hg ⟨p, hp2, prop_fld_1748, hp⟩
  have hfin : (good ∪ schemes_curves_prop_lem_1272 ∪ small).Finite :=
    (((Set.finite_Iic N).subset fun n hn => hn.2.1).union
      ((Set.finite_Iic N).subset fun n hn => hn.2.1)).union (Set.finite_Icc 1 M)
  have h_card_eq_hyp_50 : ∀ K : ℕ, (Set.Icc 1 K).ncard = K := fun K => by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
  have core_arithmetic_le_lem_1278 : (N : ℝ) ≤ good.ncard + schemes_curves_prop_lem_1272.ncard + M := by
    have h1 := Set.ncard_le_ncard hcover hfin
    have h2 := Set.ncard_union_le (good ∪ schemes_curves_prop_lem_1272) small
    have h3 := Set.ncard_union_le good schemes_curves_prop_lem_1272
    rw [h_card_eq_hyp_50] at h1
    rw [h_card_eq_hyp_50] at h2
    have h : N ≤ good.ncard + schemes_curves_prop_lem_1272.ncard + M := by omega
    exact_mod_cast h
  have h_step_hyp_23802 : (schemes_curves_prop_lem_1272.ncard : ℝ) ≤ 16 / 21 * N := h_card_hyp_132 N
  have hNM : (27 * M : ℝ) ≤ N := by
    have : 27 * M ≤ N := hN
    exact_mod_cast this
  linarith

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
