module
public import Proofs.NumberField.NumberFieldExpLog2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_4157 AuxNs3019 Filter

private lemma aux_lt_lem_468 (a : ℕ) : 0 < aux_sym_9553 a :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma aux_le_lem_10538 {a : ℕ} (ha : 0 < a) : aux_sym_9553 a ≤ a :=
  Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)

private lemma aux_le_lem_10208 (a b : ℕ) : aux_sym_9553 (a * b) ≤ aux_sym_9553 a * aux_sym_9553 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_mul]; exact Nat.le_mul_of_pos_right _ (aux_lt_lem_468 b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero]; exact Nat.le_mul_of_pos_left _ (aux_lt_lem_468 a)
  unfold aux_sym_9553
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma aux_le_lem_7583 {a : ℕ} (ha : 0 < a) {k : ℕ} (hk : k ≠ 0) : aux_sym_9553 (a ^ k) ≤ a := by
  unfold aux_sym_9553
  rw [Nat.primeFactors_pow a hk]
  exact aux_le_lem_10538 ha

private def aux_decl_1004 (m : ℕ) : Fin 4 → ℤ := ![1, (m : ℤ) ^ 3, 3 * m * (m + 1), -((m : ℤ) + 1) ^ 3]

private lemma aux_eq_lem_8281 (m : ℕ) : aux_decl_1004 m 0 = 1 := rfl
private lemma aux_eq_lem_16045 (m : ℕ) : aux_decl_1004 m 1 = (m : ℤ) ^ 3 := rfl
private lemma aux_eq_lem_423 (m : ℕ) : aux_decl_1004 m 2 = 3 * m * (m + 1) := rfl
private lemma aux_eq_lem_10773 (m : ℕ) : aux_decl_1004 m 3 = -((m : ℤ) + 1) ^ 3 := rfl

private lemma sum_eq_zero_lem_36 (m : ℕ) : ∑ i, aux_decl_1004 m i = 0 := by
  rw [Fin.sum_univ_four, aux_eq_lem_8281, aux_eq_lem_16045, aux_eq_lem_423, aux_eq_lem_10773]
  ring

private lemma finset_eq_lem_69 (m : ℕ) : Finset.univ.gcd (aux_decl_1004 m) = 1 := by
  have h : Finset.univ.gcd (aux_decl_1004 m) ∣ 1 := by
    have := Finset.gcd_dvd (s := Finset.univ) (f := aux_decl_1004 m) (Finset.mem_univ 0)
    rwa [aux_eq_lem_8281] at this
  rw [← Finset.normalize_gcd, normalize_eq_one]
  exact isUnit_of_dvd_one h

private lemma aux_lt_lem_705 {m : ℕ} (hm : 1 ≤ m) (i : Fin 4) (hi : i ≠ 3) : 0 < aux_decl_1004 m i := by
  have h0 : (0 : ℤ) < m := by exact_mod_cast hm
  fin_cases i
  · rw [show ((⟨0, by norm_num⟩ : Fin 4)) = 0 from rfl, aux_eq_lem_8281]; norm_num
  · rw [show ((⟨1, by norm_num⟩ : Fin 4)) = 1 from rfl, aux_eq_lem_16045]; exact pow_pos h0 3
  · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = 2 from rfl, aux_eq_lem_423]; positivity
  · exact absurd rfl hi

private lemma sum_lt_of_finset_lem_9 {m : ℕ} (hm : 1 ≤ m) (t : Finset (Fin 4)) (ht : t.Nonempty)
    (h3 : (3 : Fin 4) ∉ t) : 0 < ∑ i ∈ t, aux_decl_1004 m i :=
  Finset.sum_pos (fun i hi => aux_lt_lem_705 hm i (fun h => h3 (h ▸ hi))) ht

private lemma aux_lem_6200 {m : ℕ} (hm : 1 ≤ m) :
    AuxNs3019.finsetSumDef_128 (aux_decl_1004 m) := by
  intro s hs aux_sym_10045
  by_cases h3 : (3 : Fin 4) ∈ s
  · have hc : sᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      exact aux_sym_10045 ((Finset.compl_eq_empty_iff s).mp h)
    have hpos := sum_lt_of_finset_lem_9 hm sᶜ hc (fun h => (Finset.mem_compl.mp h) h3)
    have aux_sym_1264 := Finset.sum_compl_add_sum s (aux_decl_1004 m)
    rw [sum_eq_zero_lem_36] at aux_sym_1264
    intro h0
    rw [h0] at aux_sym_1264
    linarith
  · exact (sum_lt_of_finset_lem_9 hm s hs h3).ne'

private lemma prod_eq_lem_27 (m : ℕ) :
    (∏ j, aux_decl_1004 m j).natAbs = 3 * m ^ 4 * (m + 1) ^ 4 := by
  have h : ∏ j, aux_decl_1004 m j = -((3 * m ^ 4 * (m + 1) ^ 4 : ℕ) : ℤ) := by
    rw [Fin.prod_univ_four, aux_eq_lem_8281, aux_eq_lem_16045, aux_eq_lem_423, aux_eq_lem_10773]
    push_cast
    ring
  rw [h, Int.natAbs_neg, Int.natAbs_natCast]

private lemma prod_le_lem_51 {k : ℕ} (hk : 1 ≤ k) :
    aux_sym_9553 (∏ j, aux_decl_1004 (4 ^ k - 1) j).natAbs ≤ 6 * (4 ^ k - 1) := by
  have h4 : 4 ≤ 4 ^ k := le_self_pow (by norm_num : (1 : ℕ) ≤ 4) (by omega : k ≠ 0)
  have hm1 : 4 ^ k - 1 + 1 = 4 ^ k := by omega
  have hm0 : 0 < 4 ^ k - 1 := by omega
  have h2 : aux_sym_9553 ((4 ^ k - 1 + 1) ^ 4) ≤ 2 := by
    rw [hm1, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact aux_le_lem_7583 (by norm_num) (by positivity)
  rw [prod_eq_lem_27]
  calc aux_sym_9553 (3 * (4 ^ k - 1) ^ 4 * (4 ^ k - 1 + 1) ^ 4)
      ≤ aux_sym_9553 (3 * (4 ^ k - 1) ^ 4) * aux_sym_9553 ((4 ^ k - 1 + 1) ^ 4) := aux_le_lem_10208 _ _
    _ ≤ (aux_sym_9553 3 * aux_sym_9553 ((4 ^ k - 1) ^ 4)) * 2 := Nat.mul_le_mul (aux_le_lem_10208 _ _) h2
    _ ≤ (3 * (4 ^ k - 1)) * 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (aux_le_lem_10538 (by norm_num))
          (aux_le_lem_7583 hm0 (by norm_num)))
    _ = 6 * (4 ^ k - 1) := by ring

theorem aux_lem_4281 : auxDef_13434 := by
  intro κ C hκ hN
  set κ' := max κ 0
  set C' := max C 1
  have hδ : 0 < 3 - κ' := by
    have := max_lt hκ (by norm_num : (0 : ℝ) < 3)
    linarith
  have h_step_5714 : Tendsto (fun k : ℕ => ((4 ^ k - 1 : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    have : k < 4 ^ k := Nat.lt_pow_self (by norm_num : 1 < 4)
    exact_mod_cast (by omega : k ≤ 4 ^ k - 1)
  obtain ⟨k, aux_sym_6640, h_step_34892⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_rpow_atTop hδ).comp h_step_5714).eventually_gt_atTop (C' * 6 ^ κ'))).exists
  simp only [Function.comp_apply] at h_step_34892
  have h4 : 4 ≤ 4 ^ k := le_self_pow (by norm_num : (1 : ℕ) ≤ 4) (by omega : k ≠ 0)
  have hm1 : 1 ≤ 4 ^ k - 1 := by omega
  have h_step_3470 := prod_le_lem_51 aux_sym_6640
  have h := hN (aux_decl_1004 (4 ^ k - 1)) (sum_eq_zero_lem_36 _) (finset_eq_lem_69 _)
    (aux_lem_6200 hm1) 1
  rw [aux_eq_lem_16045] at h
  set m := 4 ^ k - 1
  set R : ℝ := (aux_sym_9553 (∏ j, aux_decl_1004 m j).natAbs : ℝ) with hR
  have hx0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hR1 : (1 : ℝ) ≤ R := by rw [hR]; exact Nat.one_le_cast.mpr (aux_lt_lem_468 _)
  have h_step_30505 : R ≤ 6 * (m : ℝ) := by rw [hR]; exact_mod_cast h_step_3470
  have aux_sym_9197 : (1 : ℝ) ≤ C' := le_max_right _ _
  have habs : |(((m : ℤ) ^ 3 : ℤ) : ℝ)| = (m : ℝ) ^ 3 := by
    push_cast
    exact abs_of_nonneg (by positivity)
  rw [habs] at h
  have e1 : R ^ κ ≤ R ^ κ' := Real.rpow_le_rpow_of_exponent_le hR1 (le_max_left _ _)
  have e2 : R ^ κ' ≤ (6 * (m : ℝ)) ^ κ' := Real.rpow_le_rpow (by linarith) h_step_30505 (le_max_right _ _)
  have aux_sym_7858 : (6 * (m : ℝ)) ^ κ' = 6 ^ κ' * (m : ℝ) ^ κ' := Real.mul_rpow (by norm_num) hx0.le
  have aux_sym_755 : C * R ^ κ ≤ C' * R ^ κ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
  have aux_sym_6595 : (m : ℝ) ^ 3 = (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' := by
    rw [← Real.rpow_add hx0, sub_add_cancel, ← Real.rpow_natCast]
    norm_num
  have hpos : 0 < (m : ℝ) ^ κ' := Real.rpow_pos_of_pos hx0 _
  have key : (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' ≤ (C' * 6 ^ κ') * (m : ℝ) ^ κ' := by
    calc (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' = (m : ℝ) ^ 3 := aux_sym_6595.symm
      _ ≤ C * R ^ κ := h
      _ ≤ C' * R ^ κ := aux_sym_755
      _ ≤ C' * R ^ κ' := mul_le_mul_of_nonneg_left e1 (by linarith)
      _ ≤ C' * ((6 * (m : ℝ)) ^ κ') := mul_le_mul_of_nonneg_left e2 (by linarith)
      _ = (C' * 6 ^ κ') * (m : ℝ) ^ κ' := by rw [aux_sym_7858]; ring
  have := le_of_mul_le_mul_right key hpos
  linarith

end aux_sym_5167.AuxNs191.AuxNs380
