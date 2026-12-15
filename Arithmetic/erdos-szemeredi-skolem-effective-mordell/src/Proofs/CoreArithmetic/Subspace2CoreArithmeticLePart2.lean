module
public import Proofs.CombinatoricsGraph.Subspace2ExpLePred28

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open AbcStatement Corollaries Filter

private lemma core_arithmetic_le_lem_2314 (a : ℕ) : 0 < naturalRadical a :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma core_arithmetic_le_lem_6736 {a : ℕ} (ha : 0 < a) : naturalRadical a ≤ a :=
  Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)

private lemma abs_le_lem_2344 (a b : ℕ) : naturalRadical (a * b) ≤ naturalRadical a * naturalRadical b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_mul]; exact Nat.le_mul_of_pos_right _ (core_arithmetic_le_lem_2314 b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero]; exact Nat.le_mul_of_pos_left _ (core_arithmetic_le_lem_2314 a)
  unfold naturalRadical
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma core_arithmetic_le_lem_4896 {a : ℕ} (ha : 0 < a) {k : ℕ} (hk : k ≠ 0) : naturalRadical (a ^ k) ≤ a := by
  unfold naturalRadical
  rw [Nat.primeFactors_pow a hk]
  exact core_arithmetic_le_lem_6736 ha

private def coreArithmeticDef_2854 (m : ℕ) : Fin 4 → ℤ := ![1, (m : ℤ) ^ 3, 3 * m * (m + 1), -((m : ℤ) + 1) ^ 3]

private lemma core_arithmetic_eq_lem_12852 (m : ℕ) : coreArithmeticDef_2854 m 0 = 1 := rfl
private lemma core_arithmetic_eq_lem_24884 (m : ℕ) : coreArithmeticDef_2854 m 1 = (m : ℤ) ^ 3 := rfl
private lemma core_arithmetic_eq_lem_496 (m : ℕ) : coreArithmeticDef_2854 m 2 = 3 * m * (m + 1) := rfl
private lemma sum_eq_zero_lem_188 (m : ℕ) : coreArithmeticDef_2854 m 3 = -((m : ℤ) + 1) ^ 3 := rfl

private lemma sum_eq_zero_lem_186 (m : ℕ) : ∑ i, coreArithmeticDef_2854 m i = 0 := by
  rw [Fin.sum_univ_four, core_arithmetic_eq_lem_12852, core_arithmetic_eq_lem_24884, core_arithmetic_eq_lem_496, sum_eq_zero_lem_188]
  ring

private lemma core_arithmetic_dvd_lem_70 (m : ℕ) : Finset.univ.gcd (coreArithmeticDef_2854 m) = 1 := by
  have h : Finset.univ.gcd (coreArithmeticDef_2854 m) ∣ 1 := by
    have := Finset.gcd_dvd (s := Finset.univ) (f := coreArithmeticDef_2854 m) (Finset.mem_univ 0)
    rwa [core_arithmetic_eq_lem_12852] at this
  rw [← Finset.normalize_gcd, normalize_eq_one]
  exact isUnit_of_dvd_one h

private lemma core_arithmetic_lt_lem_458 {m : ℕ} (hm : 1 ≤ m) (i : Fin 4) (hi : i ≠ 3) : 0 < coreArithmeticDef_2854 m i := by
  have h0 : (0 : ℤ) < m := by exact_mod_cast hm
  fin_cases i
  · rw [show ((⟨0, by norm_num⟩ : Fin 4)) = 0 from rfl, core_arithmetic_eq_lem_12852]; norm_num
  · rw [show ((⟨1, by norm_num⟩ : Fin 4)) = 1 from rfl, core_arithmetic_eq_lem_24884]; exact pow_pos h0 3
  · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = 2 from rfl, core_arithmetic_eq_lem_496]; positivity
  · exact absurd rfl hi

private lemma sum_lt_lem_134 {m : ℕ} (hm : 1 ≤ m) (t : Finset (Fin 4)) (ht : t.Nonempty)
    (h3 : (3 : Fin 4) ∉ t) : 0 < ∑ i ∈ t, coreArithmeticDef_2854 m i :=
  Finset.sum_pos (fun i hi => core_arithmetic_lt_lem_458 hm i (fun h => h3 (h ▸ hi))) ht

private lemma core_arithmetic_prop_lem_748 {m : ℕ} (hm : 1 ≤ m) :
    Corollaries.IsSumNeZeroPred34 (coreArithmeticDef_2854 m) := by
  intro s hs artin_galois_eq_lem_9628
  by_cases h3 : (3 : Fin 4) ∈ s
  · have hc : sᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      exact artin_galois_eq_lem_9628 ((Finset.compl_eq_empty_iff s).mp h)
    have hpos := sum_lt_lem_134 hm sᶜ hc (fun h => (Finset.mem_compl.mp h) h3)
    have matrix_linear_le_lem_250 := Finset.sum_compl_add_sum s (coreArithmeticDef_2854 m)
    rw [sum_eq_zero_lem_186] at matrix_linear_le_lem_250
    intro h0
    rw [h0] at matrix_linear_le_lem_250
    linarith
  · exact (sum_lt_lem_134 hm s hs h3).ne'

private lemma prod_eq_lem_110 (m : ℕ) :
    (∏ j, coreArithmeticDef_2854 m j).natAbs = 3 * m ^ 4 * (m + 1) ^ 4 := by
  have h : ∏ j, coreArithmeticDef_2854 m j = -((3 * m ^ 4 * (m + 1) ^ 4 : ℕ) : ℤ) := by
    rw [Fin.prod_univ_four, core_arithmetic_eq_lem_12852, core_arithmetic_eq_lem_24884, core_arithmetic_eq_lem_496, sum_eq_zero_lem_188]
    push_cast
    ring
  rw [h, Int.natAbs_neg, Int.natAbs_natCast]

private lemma prod_le_lem_222 {k : ℕ} (hk : 1 ≤ k) :
    naturalRadical (∏ j, coreArithmeticDef_2854 (4 ^ k - 1) j).natAbs ≤ 6 * (4 ^ k - 1) := by
  have h4 : 4 ≤ 4 ^ k := le_self_pow (by norm_num : (1 : ℕ) ≤ 4) (by omega : k ≠ 0)
  have hm1 : 4 ^ k - 1 + 1 = 4 ^ k := by omega
  have hm0 : 0 < 4 ^ k - 1 := by omega
  have h2 : naturalRadical ((4 ^ k - 1 + 1) ^ 4) ≤ 2 := by
    rw [hm1, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact core_arithmetic_le_lem_4896 (by norm_num) (by positivity)
  rw [prod_eq_lem_110]
  calc naturalRadical (3 * (4 ^ k - 1) ^ 4 * (4 ^ k - 1 + 1) ^ 4)
      ≤ naturalRadical (3 * (4 ^ k - 1) ^ 4) * naturalRadical ((4 ^ k - 1 + 1) ^ 4) := abs_le_lem_2344 _ _
    _ ≤ (naturalRadical 3 * naturalRadical ((4 ^ k - 1) ^ 4)) * 2 := Nat.mul_le_mul (abs_le_lem_2344 _ _) h2
    _ ≤ (3 * (4 ^ k - 1)) * 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (core_arithmetic_le_lem_6736 (by norm_num))
          (core_arithmetic_le_lem_4896 hm0 (by norm_num)))
    _ = 6 * (4 ^ k - 1) := by ring

theorem core_arithmetic_eq_lem_3278 : IsExpLePred28 := by
  intro κ C hκ hN
  set κ' := max κ 0
  set C' := max C 1
  have hδ : 0 < 3 - κ' := by
    have := max_lt hκ (by norm_num : (0 : ℝ) < 3)
    linarith
  have h_le_hyp_1552 : Tendsto (fun k : ℕ => ((4 ^ k - 1 : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    have : k < 4 ^ k := Nat.lt_pow_self (by norm_num : 1 < 4)
    exact_mod_cast (by omega : k ≤ 4 ^ k - 1)
  obtain ⟨k, schemes_curves_mem_lem_272, h_eq_hyp_6070⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_rpow_atTop hδ).comp h_le_hyp_1552).eventually_gt_atTop (C' * 6 ^ κ'))).exists
  simp only [Function.comp_apply] at h_eq_hyp_6070
  have h4 : 4 ≤ 4 ^ k := le_self_pow (by norm_num : (1 : ℕ) ≤ 4) (by omega : k ≠ 0)
  have hm1 : 1 ≤ 4 ^ k - 1 := by omega
  have h_integral_hyp_2 := prod_le_lem_222 schemes_curves_mem_lem_272
  have h := hN (coreArithmeticDef_2854 (4 ^ k - 1)) (sum_eq_zero_lem_186 _) (core_arithmetic_dvd_lem_70 _)
    (core_arithmetic_prop_lem_748 hm1) 1
  rw [core_arithmetic_eq_lem_24884] at h
  set m := 4 ^ k - 1
  set R : ℝ := (naturalRadical (∏ j, coreArithmeticDef_2854 m j).natAbs : ℝ) with hR
  have hx0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hR1 : (1 : ℝ) ≤ R := by rw [hR]; exact Nat.one_le_cast.mpr (core_arithmetic_le_lem_2314 _)
  have h_eq_hyp_5282 : R ≤ 6 * (m : ℝ) := by rw [hR]; exact_mod_cast h_integral_hyp_2
  have val_fld_5610 : (1 : ℝ) ≤ C' := le_max_right _ _
  have habs : |(((m : ℤ) ^ 3 : ℤ) : ℝ)| = (m : ℝ) ^ 3 := by
    push_cast
    exact abs_of_nonneg (by positivity)
  rw [habs] at h
  have e1 : R ^ κ ≤ R ^ κ' := Real.rpow_le_rpow_of_exponent_le hR1 (le_max_left _ _)
  have e2 : R ^ κ' ≤ (6 * (m : ℝ)) ^ κ' := Real.rpow_le_rpow (by linarith) h_eq_hyp_5282 (le_max_right _ _)
  have matrix_linear_eq_lem_9940 : (6 * (m : ℝ)) ^ κ' = 6 ^ κ' * (m : ℝ) ^ κ' := Real.mul_rpow (by norm_num) hx0.le
  have matrix_linear_eq_lem_662 : C * R ^ κ ≤ C' * R ^ κ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
  have matrix_linear_eq_lem_8308 : (m : ℝ) ^ 3 = (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' := by
    rw [← Real.rpow_add hx0, sub_add_cancel, ← Real.rpow_natCast]
    norm_num
  have hpos : 0 < (m : ℝ) ^ κ' := Real.rpow_pos_of_pos hx0 _
  have key : (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' ≤ (C' * 6 ^ κ') * (m : ℝ) ^ κ' := by
    calc (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' = (m : ℝ) ^ 3 := matrix_linear_eq_lem_8308.symm
      _ ≤ C * R ^ κ := h
      _ ≤ C' * R ^ κ := matrix_linear_eq_lem_662
      _ ≤ C' * R ^ κ' := mul_le_mul_of_nonneg_left e1 (by linarith)
      _ ≤ C' * ((6 * (m : ℝ)) ^ κ') := mul_le_mul_of_nonneg_left e2 (by linarith)
      _ = (C' * 6 ^ κ') * (m : ℝ) ^ κ' := by rw [matrix_linear_eq_lem_9940]; ring
  have := le_of_mul_le_mul_right key hpos
  linarith

end Arithmetic2.Roth.Subspace2
