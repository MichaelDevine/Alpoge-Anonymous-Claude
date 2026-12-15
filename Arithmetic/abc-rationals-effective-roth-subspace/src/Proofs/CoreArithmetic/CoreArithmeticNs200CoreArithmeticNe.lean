import Proofs.MatrixLinear.CoreArithmeticNs200PrimeStruct82

section

noncomputable section
namespace ExplicitBounds.CoreArithmeticNs200

theorem core_arithmetic_ne_zero_lem_212 (k s j : ℕ) : 0 ≤ polynomialRingsDef_958 k s j := by
  unfold polynomialRingsDef_958 polynomialRingsDef_1106 polynomialRingsDef_1178
  split_ifs <;> positivity

private theorem core_arithmetic_eq_lem_24916 {k s j : ℕ} (hj : j ≠ 0) :
    polynomialRingsDef_958 k s j = 1 / (4 * polynomialRingsDef_1106 k) * (polynomialRingsDef_1178 k / (k : ℝ) ^ 2) ^ (s - j) := by
  simp only [polynomialRingsDef_958, hj, ↓reduceIte]

theorem core_arithmetic_le_lem_1894 (k : ℕ) : 0 ≤ polynomialRingsDef_1178 k := by
  unfold polynomialRingsDef_1178; positivity

theorem core_arithmetic_lt_lem_58 {k : ℕ} (hk : 1 ≤ k) : 0 < polynomialRingsDef_1178 k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold polynomialRingsDef_1178; positivity

section PolynomialRingsNs2322
variable {ι κ φ : Type} {n s k : ℕ}

theorem core_arithmetic_le_lem_6654 (hn : 0 < n) (l : PolynomialRingsNs2322 ι κ φ s) : primeDef_182 ι κ φ n s l ≤ n := by
  unfold primeDef_182; split <;> omega

end PolynomialRingsNs2322

section WittSubspaceNs1034
variable {k s : ℕ} (hk : 1 ≤ k)
include hk

theorem core_arithmetic_lt_lem_278 : 0 < polynomialRingsDef_1106 k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold polynomialRingsDef_1106; positivity

theorem core_arithmetic_le_lem_6494 :
    0 < polynomialRingsDef_1178 k / (k : ℝ) ^ 2 ∧ polynomialRingsDef_1178 k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hk)
  unfold polynomialRingsDef_1178
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem core_arithmetic_lt_lem_96 (j : ℕ) : 0 < polynomialRingsDef_958 k s (j + 1) := by
  have := core_arithmetic_lt_lem_278 hk
  have := (core_arithmetic_le_lem_6494 hk).1
  rw [core_arithmetic_eq_lem_24916 j.succ_ne_zero]
  positivity

theorem abs_le_lem_1080 {j : ℕ} (hj : j < s) : 12 * polynomialRingsDef_958 k s j ≤ polynomialRingsDef_958 k s (j + 1) := by
  rcases j with _ | j
  · simpa [polynomialRingsDef_958] using (core_arithmetic_lt_lem_96 (s := s) hk 0).le
  have e : polynomialRingsDef_958 k s (j + 1) =
      polynomialRingsDef_958 k s (j + 1 + 1) * (polynomialRingsDef_1178 k / (k : ℝ) ^ 2) := by
    rw [core_arithmetic_eq_lem_24916 j.succ_ne_zero, core_arithmetic_eq_lem_24916 (j + 1).succ_ne_zero,
      show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
  have := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_6494 hk).2
    (core_arithmetic_lt_lem_96 (s := s) hk (j + 1)).le
  linarith

theorem sum_le_lem_298 {j : ℕ} (hj : j ≤ s) :
    ∑ i ∈ Finset.range j, polynomialRingsDef_958 k s (i + 1) ≤ 2 * polynomialRingsDef_958 k s j := by
  induction j with
  | zero => simp [polynomialRingsDef_958]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    linarith [ih (by omega), abs_le_lem_1080 hk (show j < s by omega), core_arithmetic_ne_zero_lem_212 k s j]

theorem core_arithmetic_le_lem_4782 (j : ℕ) : polynomialRingsDef_1106 k * polynomialRingsDef_958 k s j ≤ 1 / 4 := by
  have hq := core_arithmetic_lt_lem_278 hk
  obtain ⟨h0, h12⟩ := core_arithmetic_le_lem_6494 hk
  rw [polynomialRingsDef_958]
  split_ifs
  · norm_num
  · have h1 : (polynomialRingsDef_1178 k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 := pow_le_one₀ h0.le (by linarith)
    have e : polynomialRingsDef_1106 k / (4 * polynomialRingsDef_1106 k) = 1 / 4 := by field_simp
    rw [← mul_assoc, mul_one_div, e]
    linarith

theorem core_arithmetic_eq_lem_550 : polynomialRingsDef_56 k s = polynomialRingsDef_958 k s 1 * (polynomialRingsDef_1178 k / (k : ℝ) ^ 2) / 20 := by
  rw [polynomialRingsDef_56]; ring

theorem core_arithmetic_lt_lem_780 : 0 < polynomialRingsDef_56 k s := by
  have := core_arithmetic_lt_lem_96 (s := s) hk 0
  have := (core_arithmetic_le_lem_6494 hk).1
  rw [core_arithmetic_eq_lem_550 hk]; positivity

theorem core_arithmetic_le_lem_1634 {j : ℕ} (hj : j < s) :
    240 * polynomialRingsDef_56 k s ≤ polynomialRingsDef_958 k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_6494 hk).2
      (core_arithmetic_lt_lem_96 (s := s) hk 0).le
    rw [core_arithmetic_eq_lem_550 hk]
    linarith
  | succ j ih =>
    linarith [ih (by omega), abs_le_lem_1080 hk hj, core_arithmetic_lt_lem_96 (s := s) hk j]

omit hk in
theorem core_arithmetic_eq_lem_10896 {j : ℕ} (hj : j < s) :
    sumDef_214 k s j = sumDef_214 k s (j + 1) + polynomialRingsDef_1106 k * polynomialRingsDef_958 k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [sumDef_214, sumDef_214, e, Finset.sum_insert (by simp)]
  ring

theorem abs_le_lem_238 {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : sumDef_214 k s j ≤ sumDef_214 k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := core_arithmetic_eq_lem_10896 (k := k) (show j < s by omega)
    have := mul_pos (core_arithmetic_lt_lem_278 hk) (core_arithmetic_lt_lem_96 (s := s) hk j)
    linarith [ih (by omega)]

theorem sum_le_lem_232 (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : sumDef_214 k s j ≤ 2 / 3 := by
  refine (abs_le_lem_238 hk j.zero_le hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, polynomialRingsDef_958 k s i =
      ∑ i ∈ Finset.range s, polynomialRingsDef_958 k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (polynomialRingsDef_958 k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (sum_le_lem_298 (s := s) hk le_rfl) (core_arithmetic_lt_lem_278 hk).le
  have h5 : 1 ≤ polynomialRingsDef_1106 k := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold polynomialRingsDef_1106; nlinarith
  have core_arithmetic_eq_lem_23628 := le_mul_of_one_le_left (core_arithmetic_lt_lem_96 (s := s) hk 0).le h5
  rw [sumDef_214, e]
  linarith [core_arithmetic_le_lem_4782 (s := s) hk s, core_arithmetic_le_lem_4782 (s := s) hk 1,
    core_arithmetic_le_lem_1634 hk hs]

theorem core_arithmetic_le_lem_2302 {i j : ℕ} (h : i < j) (hj : j ≤ s) :
    polynomialRingsDef_1194 k s j + 2 * polynomialRingsDef_56 k s ≤ polynomialRingsDef_1194 k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by
    exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (core_arithmetic_lt_lem_780 (s := s) hk).le
  unfold polynomialRingsDef_1194
  linarith

end WittSubspaceNs1034

end ExplicitBounds.CoreArithmeticNs200
