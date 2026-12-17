import Proofs.MvPolynomial.MvpolyAlgHomPrime2

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs4199

section Pow
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {S S' W Z : Submodule K A}

theorem aux_le_lem_10339 (h : S ≤ W) (h' : S' ≤ W) (a b : ℕ) : (S ⊔ S') ^ (a + b) ≤ S ^ a * W ^ b ⊔ S' ^ b * W ^ a := by
  have hW : S ⊔ S' ≤ W := sup_le h h'
  induction a generalizing b with
  | zero =>
    rw [zero_add, pow_zero, one_mul]
    exact le_sup_of_le_left (pow_le_pow_left' hW b)
  | succ a iha =>
    induction b with
    | zero =>
      rw [add_zero, pow_zero S', one_mul]
      exact le_sup_of_le_right (pow_le_pow_left' hW _)
    | succ b ihb =>
      rw [← add_assoc, pow_succ', Submodule.sup_mul]
      refine sup_le ?_ ?_
      · rw [show a + 1 + b = a + (b + 1) by omega]
        refine (mul_le_mul' le_rfl (iha (b + 1))).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup (le_of_eq (by ring)) ((mul_le_mul' h le_rfl).trans (le_of_eq (by ring)))
      · refine (mul_le_mul' le_rfl ihb).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup ((mul_le_mul' h' le_rfl).trans (le_of_eq (by ring))) (le_of_eq (by ring))

theorem prod_mem_lem_20 {m : ℕ} {P : Fin m → A} (h : ∀ a, P a ∈ S) : ∏ a, P a ∈ S ^ m := by
  induction m with
  | zero => simp [Submodule.one_le.1 le_rfl]
  | succ m ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact Submodule.mul_mem_mul (h 0) (ih fun a => h _)

theorem le_of_prod_lem_7 {m : ℕ} (h : ∀ P : Fin m → A, (∀ a, P a ∈ S) → ∏ a, P a ∈ Z) : S ^ m ≤ Z := by
  induction m generalizing Z with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using h (fun _ => 0) fun a => a.elim0
  | succ m ih =>
    rw [pow_succ', Submodule.mul_le]
    intro x hx y hy
    refine ih (Z := Z.comap (LinearMap.mulLeft K x)) (fun P hP => ?_) hy
    have := h (Fin.cons x P) (Fin.cases hx hP)
    rwa [Fin.prod_univ_succ] at this
end Pow

section Num
variable {k s : ℕ} (hk : 1 ≤ k)
include hk

theorem aux_lt_lem_1218 : 0 < aux_sym_5202 k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold aux_sym_5202; positivity

theorem aux_sym_177 : 0 < aux_sym_2158 k / (k : ℝ) ^ 2 ∧ aux_sym_2158 k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ h
  unfold aux_sym_2158
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem aux_lt_lem_606 (j : ℕ) : 0 < aux_sym_6769 k s (j + 1) := by
  have := aux_lt_lem_1218 hk
  have := (aux_sym_177 hk).1
  rw [aux_sym_6769, if_neg (Nat.succ_ne_zero j)]
  positivity

theorem aux_le_lem_4568 {j : ℕ} (hj : j < s) : 12 * aux_sym_6769 k s j ≤ aux_sym_6769 k s (j + 1) := by
  cases j with
  | zero => rw [aux_sym_6769, if_pos rfl, mul_zero]; exact (aux_lt_lem_606 hk 0).le
  | succ j =>
    have e : aux_sym_6769 k s (j + 1) = aux_sym_6769 k s (j + 1 + 1) * (aux_sym_2158 k / (k : ℝ) ^ 2) := by
      rw [aux_sym_6769, aux_sym_6769, if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero _),
        show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
    have := mul_le_mul_of_nonneg_left (aux_sym_177 hk).2 (aux_lt_lem_606 (s := s) hk (j + 1)).le
    linarith

theorem finset_sum_le_lem_28 {j : ℕ} (hj : j ≤ s) : ∑ i ∈ Finset.range j, aux_sym_6769 k s (i + 1) ≤ 2 * aux_sym_6769 k s j := by
  induction j with
  | zero => simp [aux_sym_6769]
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := aux_le_lem_4568 hk (show j < s by omega)
    have h3 := aux_lt_lem_606 (s := s) hk j
    rw [Finset.sum_range_succ]
    linarith

theorem aux_le_lem_1124 (j : ℕ) : aux_sym_5202 k * aux_sym_6769 k s j ≤ 1 / 4 := by
  have hq := aux_lt_lem_1218 hk
  rw [aux_sym_6769]
  split_ifs
  · norm_num
  · have h1 : (aux_sym_2158 k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 := pow_le_one₀ (aux_sym_177 hk).1.le (by linarith [(aux_sym_177 hk).2])
    have e : aux_sym_5202 k * (1 / (4 * aux_sym_5202 k) * (aux_sym_2158 k / (k : ℝ) ^ 2) ^ (s - j)) = 1 / 4 * (aux_sym_2158 k / (k : ℝ) ^ 2) ^ (s - j) := by
      field_simp
    rw [e]
    linarith

theorem aux_eq_lem_7111 : auxDef_12410 k s = aux_sym_6769 k s 1 * (aux_sym_2158 k / (k : ℝ) ^ 2) / 20 := by
  rw [auxDef_12410]; ring

theorem aux_lt_lem_454 : 0 < auxDef_12410 k s := by
  have := aux_lt_lem_606 (s := s) hk 0
  have := (aux_sym_177 hk).1
  rw [aux_eq_lem_7111 hk]; positivity

theorem aux_le_lem_4751 {j : ℕ} (hj : j < s) : 240 * auxDef_12410 k s ≤ aux_sym_6769 k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (aux_sym_177 hk).2 (aux_lt_lem_606 (s := s) hk 0).le
    rw [aux_eq_lem_7111 hk]
    linarith
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := aux_le_lem_4568 hk hj
    have h3 := aux_lt_lem_606 (s := s) hk j
    linarith

omit hk in
theorem aux_eq_lem_8654 {j : ℕ} (hj : j < s) : finsetSumDef_30 k s j = finsetSumDef_30 k s (j + 1) + aux_sym_5202 k * aux_sym_6769 k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [finsetSumDef_30, finsetSumDef_30, e, Finset.sum_insert (by simp)]
  ring

theorem aux_le_lem_8336 {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : finsetSumDef_30 k s j ≤ finsetSumDef_30 k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := aux_eq_lem_8654 (k := k) (show j < s by omega)
    have := mul_pos (aux_lt_lem_1218 hk) (aux_lt_lem_606 (s := s) hk j)
    linarith [ih (by omega)]

theorem aux_lem_14459 (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : finsetSumDef_30 k s j ≤ 2 / 3 := by
  refine (aux_le_lem_8336 hk (Nat.zero_le j) hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, aux_sym_6769 k s i = ∑ i ∈ Finset.range s, aux_sym_6769 k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (aux_sym_6769 k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (finset_sum_le_lem_28 hk (le_refl s)) (aux_lt_lem_1218 hk).le
  have h2 := aux_le_lem_1124 (s := s) hk s
  have h3 := aux_le_lem_4751 hk hs
  have h4 := aux_le_lem_1124 (s := s) hk (0 + 1)
  have h5 : 1 ≤ aux_sym_5202 k := by
    have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold aux_sym_5202; nlinarith
  have aux_sym_10106 := le_mul_of_one_le_left (aux_lt_lem_606 (s := s) hk 0).le h5
  rw [finsetSumDef_30, e]
  linarith

theorem aux_le_lem_4435 {i j : ℕ} (h : i < j) (hj : j ≤ s) : auxDef_10970 k s j + 2 * auxDef_12410 k s ≤ auxDef_10970 k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (aux_lt_lem_454 (s := s) hk).le
  unfold auxDef_10970
  linarith

theorem aux_le_lem_1891 (hs : s ≤ k) : 3 ≤ auxDef_12410 k s * aux_sym_5464 k := by
  have aux_sym_6142 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have e : auxDef_12410 k s = 1 / ((960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    have e1 : aux_sym_2158 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by rw [aux_sym_2158]; field_simp
    rw [aux_eq_lem_7111 hk, aux_sym_6769, if_neg one_ne_zero, e1, aux_sym_5202, one_div_pow]
    push_cast
    field_simp
    ring
  have ha : k < 2 ^ k := Nat.lt_two_pow_self
  have key : 3 * (960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1)) ≤ aux_sym_5464 k := by
    obtain ⟨a, hb⟩ : ∃ a, a = 2 ^ k := ⟨_, rfl⟩
    have h4 : k ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left (hb ▸ ha.le) 4
    have h2 : k ^ 2 + k ≤ 2 * a ^ 2 := by rw [← hb] at ha; nlinarith
    have h5 : (12 * k ^ 4) ^ (s - 1) ≤ (16 * a ^ 4) ^ k :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by rw [hb]; positivity) (by omega))
    have aux_sym_10106 : 3 * (960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1)) ≤ 4096 * (2 * a ^ 2) * a ^ 4 * (16 * a ^ 4) ^ k := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h2) h4) h5
    have h7 : 4096 * (2 * a ^ 2) * a ^ 4 * (16 * a ^ 4) ^ k = 2 ^ (13 + k * 2 + k * 4 + (4 + k * 4) * k) := by
      rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_add, pow_mul, ← hb]
      ring
    refine aux_sym_10106.trans (h7.le.trans (Nat.pow_le_pow_right two_pos ?_))
    have h_step_21241 : 2 ^ (k * 2 + 5) ≤ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right two_pos (by rw [pow_add]; omega)
    refine le_trans ?_ h_step_21241
    rw [pow_add, pow_mul, ← hb]
    rw [← hb] at ha
    nlinarith
  rw [e, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact_mod_cast key
end Num

end aux_sym_5167.aux_sym_10514.AuxNs4199
