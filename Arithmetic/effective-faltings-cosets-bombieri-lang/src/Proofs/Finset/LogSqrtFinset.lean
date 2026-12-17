module
public import Proofs.Computability.PrimeLogComputable2

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019 aux_sym_5167.AuxNs3164 Finset

namespace AuxNs5347

private lemma aux_lem_2170 (m : ℕ) : prodDef_62 m ∣ m :=
  prod_primes_dvd m (fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).prime)
    fun _ hp => Nat.dvd_of_mem_primeFactors (mem_filter.1 hp).1

private lemma sqrt_lt_lem_3 : (1 : ℝ) < (1 + Real.sqrt 5) / 2 := by
  have : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma sqrt_sum_le_lem (h_step_41657 : AuxNs2011) (n : ℕ) :
    ((∏ l ∈ n.primeFactors, Nat.fib (n / l) : ℕ) : ℝ) ≤
      ((1 + Real.sqrt 5) / 2) ^ ((n : ℝ) * ∑ l ∈ n.primeFactors, (1 / l : ℝ)) := by
  have hφ := sqrt_lt_lem_3
  set φ := (1 + Real.sqrt 5) / 2
  have aux_sym_5024 : ∀ l ∈ n.primeFactors, (Nat.fib (n / l) : ℝ) ≤ φ ^ (n / l) := fun l hl => by
    have h_step_17229 : 0 < l := Nat.pos_of_mem_primeFactors hl
    have hle : l ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (by rintro rfl; simp at hl))
      (Nat.dvd_of_mem_primeFactors hl)
    exact (h_step_41657 (n / l) (Nat.div_pos hle h_step_17229)).2
  calc ((∏ l ∈ n.primeFactors, Nat.fib (n / l) : ℕ) : ℝ)
      = ∏ l ∈ n.primeFactors, (Nat.fib (n / l) : ℝ) := by push_cast; rfl
    _ ≤ ∏ l ∈ n.primeFactors, φ ^ (n / l) :=
        prod_le_prod₀ (fun _ _ => by positivity) aux_sym_5024
    _ = φ ^ (∑ l ∈ n.primeFactors, n / l) := prod_pow_eq_pow_sum _ _ _
    _ = φ ^ ((∑ l ∈ n.primeFactors, n / l : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ φ ^ ((n : ℝ) * ∑ l ∈ n.primeFactors, (1 / l : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hφ.le
        rw [Nat.cast_sum, mul_sum]
        refine sum_le_sum fun l _ => ?_
        rw [mul_one_div]
        exact Nat.cast_div_le

private lemma log_sqrt_le_lem_51 (h_step_49974 : AuxNs5784) (h_step_41657 : AuxNs2011)
    {C : ℝ} (aux_sym_9197 : 1 ≤ C) {n : ℕ} (hn : 1 ≤ n) (hno : ∀ p : ℕ, ¬ primeDef_162 p n)
    (aux_sym_5406 : ((Nat.fib n / prodDef_62 (Nat.fib n) : ℕ) : ℝ) ≤ C * (Nat.fib n : ℝ) ^ (1 / 16 : ℝ)) :
    15 / 16 * ((n : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) - Real.log 3) ≤
      (n : ℝ) * (∑ l ∈ n.primeFactors, (1 / l : ℝ)) * Real.log ((1 + Real.sqrt 5) / 2) +
        Real.log C := by
  have hφ := sqrt_lt_lem_3
  set φ := (1 + Real.sqrt 5) / 2
  set S := ∑ l ∈ n.primeFactors, (1 / l : ℝ)
  set F := (Nat.fib n : ℝ)
  have aux_sym_2568 : 1 ≤ F := by
    have h : 1 ≤ Nat.fib n := Nat.fib_pos.2 hn
    show (1 : ℝ) ≤ (Nat.fib n : ℝ)
    exact_mod_cast h
  have hF0 : 0 < F := by linarith
  have aux_sym_9176 : 0 < C := by linarith
  have hsplit : F = (prodDef_62 (Nat.fib n) : ℝ) *
      ((Nat.fib n / prodDef_62 (Nat.fib n) : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (aux_lem_2170 _)]
  have h_step_4308 : (prodDef_62 (Nat.fib n) : ℝ) ≤
      ((∏ l ∈ n.primeFactors, Nat.fib (n / l) : ℕ) : ℝ) := by
    exact_mod_cast h_step_49974 n hn hno
  have hE : (prodDef_62 (Nat.fib n) : ℝ) ≤ φ ^ ((n : ℝ) * S) :=
    h_step_4308.trans (sqrt_sum_le_lem h_step_41657 n)
  have aux_sym_10764 : F ≤ φ ^ ((n : ℝ) * S) * (C * F ^ (1 / 16 : ℝ)) := by
    rw [hsplit] at aux_sym_5406 ⊢
    exact mul_le_mul hE aux_sym_5406 (Nat.cast_nonneg _) (by positivity)
  have h_step_14334 : Real.log F ≤ (n : ℝ) * S * Real.log φ + Real.log C +
      1 / 16 * Real.log F := by
    have h := Real.log_le_log hF0 aux_sym_10764
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul aux_sym_9176.ne' (by positivity),
      Real.log_rpow (by linarith) _, Real.log_rpow hF0 _] at h
    linarith
  have h_step_38630 : (n : ℝ) * Real.log φ ≤ Real.log 3 + Real.log F := by
    have h := Real.log_le_log (by positivity) (h_step_41657 n hn).1
    rw [Real.log_pow, Real.log_mul (by norm_num) hF0.ne'] at h
    exact h
  linarith

private lemma sqrt_le_lem_15 : (3 / 2 : ℝ) ≤ (1 + Real.sqrt 5) / 2 := by
  have : (2 : ℝ) ≤ Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

private lemma log_sqrt_le_lem_30 : (1 / 3 : ℝ) ≤ Real.log ((1 + Real.sqrt 5) / 2) := by
  have hφ := sqrt_le_lem_15
  have h := Real.one_sub_inv_le_log_of_pos (x := (1 + Real.sqrt 5) / 2) (by linarith)
  have hinv : ((1 + Real.sqrt 5) / 2)⁻¹ ≤ 2 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  linarith

private lemma log_le_lem_106 (C : ℕ) {n : ℕ} (hn : 48 * C + 101 ≤ n) :
    16 * (Real.log (max (C : ℝ) 1) + Real.log 3) ≤
      (n : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) := by
  have hL := log_sqrt_le_lem_30
  have aux_sym_9176 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have h_step_55170 : Real.log (max (C : ℝ) 1) ≤ C := by
    have := Real.log_le_sub_one_of_pos (x := max (C : ℝ) 1) (by positivity)
    have : max (C : ℝ) 1 ≤ C + 1 := max_le (by linarith) (by linarith)
    linarith
  have h_step_17757 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (x := (3 : ℝ)) (by norm_num)
    linarith
  have hn' : 48 * (C : ℝ) + 101 ≤ n := by exact_mod_cast hn
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end AuxNs5347

open AuxNs5347 in
theorem aux_lem_29627 : AuxNs5347 := by
  intro C₀ hC₀ h_step_49974 h_step_40890 h_step_41657 N hN
  set C := max (C₀ : ℝ) 1
  have aux_sym_9197 : 1 ≤ C := le_max_right _ _
  have hφ := sqrt_lt_lem_3
  set φ := (1 + Real.sqrt 5) / 2
  have hL : 0 < Real.log φ := Real.log_pos hφ
  set M := 48 * C₀ + 101
  set good := {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ primeDef_162 p n}
  set aux_sym_8494 := {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (7 / 8 : ℝ) ≤ ∑ l ∈ n.primeFactors, (1 / l : ℝ)}
  set small := Set.Icc 1 M
  have h_step_37040 : ∀ n : ℕ, M < n → (∀ p : ℕ, ¬ primeDef_162 p n) →
      (7 / 8 : ℝ) ≤ ∑ l ∈ n.primeFactors, (1 / l : ℝ) := fun n h_step_40366 hno => by
    have hn : 1 ≤ n := by omega
    have hb := log_sqrt_le_lem_51 h_step_49974 h_step_41657 aux_sym_9197 hn hno
      ((hC₀ n hn).trans (by gcongr; exact le_max_left _ _))
    have aux_sym_6924 : 16 * (Real.log C + Real.log 3) ≤ n * Real.log φ := log_le_lem_106 C₀ h_step_40366.le
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have aux_sym_1930 : (0 : ℝ) < n := by exact_mod_cast hn
    by_contra hS
    push Not at hS
    have : (n : ℝ) * (∑ l ∈ n.primeFactors, (1 / l : ℝ)) * Real.log φ <
        n * (7 / 8) * Real.log φ := by gcongr
    nlinarith
  have hcover : Set.Icc 1 N ⊆ good ∪ aux_sym_8494 ∪ small := fun n hn => by
    obtain ⟨hn1, hnN⟩ := hn
    by_cases h_step_40366 : n ≤ M
    · exact Or.inr ⟨hn1, h_step_40366⟩
    by_cases hg : ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ primeDef_162 p n
    · exact Or.inl (Or.inl ⟨hn1, hnN, hg⟩)
    refine Or.inl (Or.inr ⟨hn1, hnN, h_step_37040 n (by omega) fun p hp => ?_⟩)
    have h5 : 5 ≤ M := by omega
    by_cases hp2 : p = 2
    · subst hp2
      exact hp.2.2.2 3 (by norm_num) (by omega) (by decide)
    by_cases aux_sym_8215 : p = 5
    · subst aux_sym_8215
      exact hp.2.2.2 5 (by norm_num) (by omega) (by decide)
    exact hg ⟨p, hp2, aux_sym_8215, hp⟩
  have hfin : (good ∪ aux_sym_8494 ∪ small).Finite :=
    (((Set.finite_Iic N).subset fun n hn => hn.2.1).union
      ((Set.finite_Iic N).subset fun n hn => hn.2.1)).union (Set.finite_Icc 1 M)
  have h_step_32804 : ∀ K : ℕ, (Set.Icc 1 K).ncard = K := fun K => by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
  have aux_sym_2138 : (N : ℝ) ≤ good.ncard + aux_sym_8494.ncard + M := by
    have h1 := Set.ncard_le_ncard hcover hfin
    have h2 := Set.ncard_union_le (good ∪ aux_sym_8494) small
    have h3 := Set.ncard_union_le good aux_sym_8494
    rw [h_step_32804] at h1
    rw [h_step_32804] at h2
    have h : N ≤ good.ncard + aux_sym_8494.ncard + M := by omega
    exact_mod_cast h
  have h_step_21078 : (aux_sym_8494.ncard : ℝ) ≤ 16 / 21 * N := h_step_40890 N
  have hNM : (27 * M : ℝ) ≤ N := by
    have : 27 * M ≤ N := hN
    exact_mod_cast this
  linarith

end aux_sym_5167.AuxNs3164.AuxNs3439
