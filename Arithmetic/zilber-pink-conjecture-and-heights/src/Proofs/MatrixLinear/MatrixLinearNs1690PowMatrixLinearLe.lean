import Proofs.PolynomialRings.ConstantTuplePolynomialRings244

open scoped BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.MatrixLinearNs1690

section Pow
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {S S' W Z : Submodule K A}

theorem matrix_linear_le_lem_2394 (h : S ≤ W) (h' : S' ≤ W) (a b : ℕ) : (S ⊔ S') ^ (a + b) ≤ S ^ a * W ^ b ⊔ S' ^ b * W ^ a := by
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

theorem submodule_abs_prod_le_lem {m : ℕ} {P : Fin m → A} (h : ∀ a, P a ∈ S) : ∏ a, P a ∈ S ^ m := by
  induction m with
  | zero => simp [Submodule.one_le.1 le_rfl]
  | succ m ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact Submodule.mul_mem_mul (h 0) (ih fun a => h _)

theorem submodule_abs_le_of_prod_lem {m : ℕ} (h : ∀ P : Fin m → A, (∀ a, P a ∈ S) → ∏ a, P a ∈ Z) : S ^ m ≤ Z := by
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

theorem matrix_linear_lt_lem_420 : 0 < mvpoly_poly_tot_deg_eq_lem_16 k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold mvpoly_poly_tot_deg_eq_lem_16; positivity

theorem artin_galois_eq_lem_56 : 0 < polynomialRingsDef_244 k / (k : ℝ) ^ 2 ∧ polynomialRingsDef_244 k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ h
  unfold polynomialRingsDef_244
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem matrix_linear_lt_lem_214 (j : ℕ) : 0 < mvpoly_poly_coeff_le_lem_92 k s (j + 1) := by
  have := matrix_linear_lt_lem_420 hk
  have := (artin_galois_eq_lem_56 hk).1
  rw [mvpoly_poly_coeff_le_lem_92, if_neg (Nat.succ_ne_zero j)]
  positivity

theorem abs_le_lem_1030 {j : ℕ} (hj : j < s) : 12 * mvpoly_poly_coeff_le_lem_92 k s j ≤ mvpoly_poly_coeff_le_lem_92 k s (j + 1) := by
  cases j with
  | zero => rw [mvpoly_poly_coeff_le_lem_92, if_pos rfl, mul_zero]; exact (matrix_linear_lt_lem_214 hk 0).le
  | succ j =>
    have e : mvpoly_poly_coeff_le_lem_92 k s (j + 1) = mvpoly_poly_coeff_le_lem_92 k s (j + 1 + 1) * (polynomialRingsDef_244 k / (k : ℝ) ^ 2) := by
      rw [mvpoly_poly_coeff_le_lem_92, mvpoly_poly_coeff_le_lem_92, if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero _),
        show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
    have := mul_le_mul_of_nonneg_left (artin_galois_eq_lem_56 hk).2 (matrix_linear_lt_lem_214 (s := s) hk (j + 1)).le
    linarith

theorem abs_sum_le_lem_58 {j : ℕ} (hj : j ≤ s) : ∑ i ∈ Finset.range j, mvpoly_poly_coeff_le_lem_92 k s (i + 1) ≤ 2 * mvpoly_poly_coeff_le_lem_92 k s j := by
  induction j with
  | zero => simp [mvpoly_poly_coeff_le_lem_92]
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := abs_le_lem_1030 hk (show j < s by omega)
    have h3 := matrix_linear_lt_lem_214 (s := s) hk j
    rw [Finset.sum_range_succ]
    linarith

theorem matrix_linear_le_lem_268 (j : ℕ) : mvpoly_poly_tot_deg_eq_lem_16 k * mvpoly_poly_coeff_le_lem_92 k s j ≤ 1 / 4 := by
  have hq := matrix_linear_lt_lem_420 hk
  rw [mvpoly_poly_coeff_le_lem_92]
  split_ifs
  · norm_num
  · have h1 : (polynomialRingsDef_244 k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 := pow_le_one₀ (artin_galois_eq_lem_56 hk).1.le (by linarith [(artin_galois_eq_lem_56 hk).2])
    have e : mvpoly_poly_tot_deg_eq_lem_16 k * (1 / (4 * mvpoly_poly_tot_deg_eq_lem_16 k) * (polynomialRingsDef_244 k / (k : ℝ) ^ 2) ^ (s - j)) = 1 / 4 * (polynomialRingsDef_244 k / (k : ℝ) ^ 2) ^ (s - j) := by
      field_simp
    rw [e]
    linarith

theorem sum_eq_lem_1106 : artinGaloisDef_1422 k s = mvpoly_poly_coeff_le_lem_92 k s 1 * (polynomialRingsDef_244 k / (k : ℝ) ^ 2) / 20 := by
  rw [artinGaloisDef_1422]; ring

theorem matrix_linear_lt_lem_154 : 0 < artinGaloisDef_1422 k s := by
  have := matrix_linear_lt_lem_214 (s := s) hk 0
  have := (artin_galois_eq_lem_56 hk).1
  rw [sum_eq_lem_1106 hk]; positivity

theorem convex_measure_le_lem_1936 {j : ℕ} (hj : j < s) : 240 * artinGaloisDef_1422 k s ≤ mvpoly_poly_coeff_le_lem_92 k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (artin_galois_eq_lem_56 hk).2 (matrix_linear_lt_lem_214 (s := s) hk 0).le
    rw [sum_eq_lem_1106 hk]
    linarith
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := abs_le_lem_1030 hk hj
    have h3 := matrix_linear_lt_lem_214 (s := s) hk j
    linarith

omit hk in
theorem matrix_linear_eq_lem_7432 {j : ℕ} (hj : j < s) : sumDef_160 k s j = sumDef_160 k s (j + 1) + mvpoly_poly_tot_deg_eq_lem_16 k * mvpoly_poly_coeff_le_lem_92 k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [sumDef_160, sumDef_160, e, Finset.sum_insert (by simp)]
  ring

theorem abs_le_lem_1924 {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : sumDef_160 k s j ≤ sumDef_160 k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := matrix_linear_eq_lem_7432 (k := k) (show j < s by omega)
    have := mul_pos (matrix_linear_lt_lem_420 hk) (matrix_linear_lt_lem_214 (s := s) hk j)
    linarith [ih (by omega)]

theorem mono_le_lem_54 (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : sumDef_160 k s j ≤ 2 / 3 := by
  refine (abs_le_lem_1924 hk (Nat.zero_le j) hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, mvpoly_poly_coeff_le_lem_92 k s i = ∑ i ∈ Finset.range s, mvpoly_poly_coeff_le_lem_92 k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (mvpoly_poly_coeff_le_lem_92 k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (abs_sum_le_lem_58 hk (le_refl s)) (matrix_linear_lt_lem_420 hk).le
  have h2 := matrix_linear_le_lem_268 (s := s) hk s
  have h3 := convex_measure_le_lem_1936 hk hs
  have h4 := matrix_linear_le_lem_268 (s := s) hk (0 + 1)
  have h5 : 1 ≤ mvpoly_poly_tot_deg_eq_lem_16 k := by
    have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold mvpoly_poly_tot_deg_eq_lem_16; nlinarith
  have core_arithmetic_eq_lem_23628 := le_mul_of_one_le_left (matrix_linear_lt_lem_214 (s := s) hk 0).le h5
  rw [sumDef_160, e]
  linarith

theorem matrix_linear_le_lem_1042 {i j : ℕ} (h : i < j) (hj : j ≤ s) : polynomialRingsDef_974 k s j + 2 * artinGaloisDef_1422 k s ≤ polynomialRingsDef_974 k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (matrix_linear_lt_lem_154 (s := s) hk).le
  unfold polynomialRingsDef_974
  linarith

theorem matrix_linear_le_lem_474 (hs : s ≤ k) : 3 ≤ artinGaloisDef_1422 k s * constantSizeC k := by
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have e : artinGaloisDef_1422 k s = 1 / ((960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    have e1 : polynomialRingsDef_244 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by rw [polynomialRingsDef_244]; field_simp
    rw [sum_eq_lem_1106 hk, mvpoly_poly_coeff_le_lem_92, if_neg one_ne_zero, e1, mvpoly_poly_tot_deg_eq_lem_16, one_div_pow]
    push_cast
    field_simp
    ring
  have ha : k < 2 ^ k := Nat.lt_two_pow_self
  have key : 3 * (960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1)) ≤ constantSizeC k := by
    obtain ⟨a, hb⟩ : ∃ a, a = 2 ^ k := ⟨_, rfl⟩
    have h4 : k ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left (hb ▸ ha.le) 4
    have h2 : k ^ 2 + k ≤ 2 * a ^ 2 := by rw [← hb] at ha; nlinarith
    have h5 : (12 * k ^ 4) ^ (s - 1) ≤ (16 * a ^ 4) ^ k :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by rw [hb]; positivity) (by omega))
    have core_arithmetic_eq_lem_23628 : 3 * (960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1)) ≤ 4096 * (2 * a ^ 2) * a ^ 4 * (16 * a ^ 4) ^ k := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h2) h4) h5
    have h7 : 4096 * (2 * a ^ 2) * a ^ 4 * (16 * a ^ 4) ^ k = 2 ^ (13 + k * 2 + k * 4 + (4 + k * 4) * k) := by
      rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_add, pow_mul, ← hb]
      ring
    refine core_arithmetic_eq_lem_23628.trans (h7.le.trans (Nat.pow_le_pow_right two_pos ?_))
    have h_dvd_hyp_98 : 2 ^ (k * 2 + 5) ≤ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right two_pos (by rw [pow_add]; omega)
    refine le_trans ?_ h_dvd_hyp_98
    rw [pow_add, pow_mul, ← hb]
    rw [← hb] at ha
    nlinarith
  rw [e, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact_mod_cast key
end Num

end Arithmetic2.ConstantTuple.MatrixLinearNs1690
