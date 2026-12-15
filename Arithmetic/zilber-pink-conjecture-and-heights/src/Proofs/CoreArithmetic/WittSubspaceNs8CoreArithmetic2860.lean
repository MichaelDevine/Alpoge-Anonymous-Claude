module
public import Proofs.CoreArithmetic.WittSubspaceNs8CoreArithmetic2056

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.WittSubspaceNs8

open AnalyticZeroFree.CoreArithmeticNs3406

def coreArithmeticDef_2860 (γ e : ℝ) : ℕ := coreArithmeticDef_2056 γ e + 2

def coreArithmeticDef_814 (γ e : ℝ) (i : ℕ) : ℝ := (coreArithmeticDef_2860 γ e : ℝ) ^ 2 - ((i : ℝ) + 1 / 2) ^ 2

def IsCoreArithmeticLePred264 (γ e : ℝ) : ℝ := 1 - 1 / (2 * (coreArithmeticDef_2860 γ e : ℝ) ^ 2)

namespace CoreArithmeticNs220

theorem core_arithmetic_le_lem_5396 {a b : ℝ} (h : b ≤ a) : max a 0 - max b 0 ≤ a - b := by
  have h1 : max a 0 ≤ max b 0 + (a - b) :=
    max_le (by linarith [le_max_left b 0]) (by linarith [le_max_right b 0])
  linarith

theorem core_arithmetic_le_lem_2944 (γ e : ℝ) (N : ℕ) : card_exists_lem_2 γ e (N + 1) = matrixLinearDef_20 γ e (card_exists_lem_2 γ e N) :=
  Function.iterate_succ_apply' (matrixLinearDef_20 γ e) N 0

theorem core_arithmetic_le_lem_2396 {γ e : ℝ} {om matrix_linear_mem_lem_1432 : ℕ → ℝ} (h : om ≤ matrix_linear_mem_lem_1432) (i : ℕ) :
    matrixLinearDef_20 γ e matrix_linear_mem_lem_1432 i - matrixLinearDef_20 γ e om i ≤
      ((matrix_linear_mem_lem_1432 (i - 1) - om (i - 1)) + 2 * (matrix_linear_mem_lem_1432 i - om i) + (matrix_linear_mem_lem_1432 (i + 1) - om (i + 1))) / 4 := by
  have hp : IsCoreArithmeticIffPred82 γ matrix_linear_mem_lem_1432 i - IsCoreArithmeticIffPred82 γ om i = matrix_linear_mem_lem_1432 (i - 1) - om (i - 1) := by
    unfold IsCoreArithmeticIffPred82
    split_ifs with hi
    · subst hi
      simp
    · rfl
  have hX : convexMeasureDef_308 γ e matrix_linear_mem_lem_1432 i - convexMeasureDef_308 γ e om i ≤ ((matrix_linear_mem_lem_1432 (i - 1) - om (i - 1)) + (matrix_linear_mem_lem_1432 i - om i)) / 2 := by
    unfold convexMeasureDef_308
    have h1 := h i
    have h2 := h (i - 1)
    have := core_arithmetic_le_lem_5396 (a := (IsCoreArithmeticIffPred82 γ matrix_linear_mem_lem_1432 i + matrix_linear_mem_lem_1432 i) / 2 - e) (b := (IsCoreArithmeticIffPred82 γ om i + om i) / 2 - e)
      (by linarith)
    linarith
  have hY : convexMeasureDef_146 e matrix_linear_mem_lem_1432 i - convexMeasureDef_146 e om i ≤ ((matrix_linear_mem_lem_1432 i - om i) + (matrix_linear_mem_lem_1432 (i + 1) - om (i + 1))) / 2 := by
    unfold convexMeasureDef_146
    have h1 := h i
    have h2 := h (i + 1)
    have := core_arithmetic_le_lem_5396 (a := (matrix_linear_mem_lem_1432 i + matrix_linear_mem_lem_1432 (i + 1)) / 2 - e) (b := (om i + om (i + 1)) / 2 - e)
      (by linarith)
    linarith
  unfold matrixLinearDef_20
  linarith

theorem core_arithmetic_le_lem_2752 (γ e : ℝ) : (coreArithmeticDef_2860 γ e : ℝ) = coreArithmeticDef_2056 γ e + 2 := by
  simp only [coreArithmeticDef_2860, Nat.cast_add, Nat.cast_ofNat]

theorem core_arithmetic_le_lem_6510 (γ e : ℝ) (i : ℕ) : coreArithmeticDef_814 γ e i ≤ (coreArithmeticDef_2860 γ e : ℝ) ^ 2 := by
  simp only [coreArithmeticDef_814]
  nlinarith [sq_nonneg ((i : ℝ) + 1 / 2)]

theorem core_arithmetic_le_lem_240 {γ e : ℝ} {i : ℕ} (hi : i ≤ coreArithmeticDef_2056 γ e + 1) : 0 ≤ coreArithmeticDef_814 γ e i := by
  simp only [coreArithmeticDef_814, core_arithmetic_le_lem_2752]
  have hi' : (i : ℝ) ≤ coreArithmeticDef_2056 γ e + 1 := by exact_mod_cast hi
  have h1 : (i : ℝ) + 1 / 2 ≤ coreArithmeticDef_2056 γ e + 2 := by linarith
  have h2 : (0 : ℝ) ≤ (i : ℝ) + 1 / 2 := by positivity
  nlinarith [mul_le_mul h1 h1 h2 (by positivity : (0 : ℝ) ≤ coreArithmeticDef_2056 γ e + 2)]

theorem core_arithmetic_le_lem_4168 {γ e : ℝ} {i : ℕ} (hi : i ≤ coreArithmeticDef_2056 γ e) : 1 ≤ coreArithmeticDef_814 γ e i := by
  simp only [coreArithmeticDef_814, core_arithmetic_le_lem_2752]
  have hi' : (i : ℝ) ≤ coreArithmeticDef_2056 γ e := by exact_mod_cast hi
  have h1 : (i : ℝ) + 1 / 2 ≤ coreArithmeticDef_2056 γ e + 1 / 2 := by linarith
  have h2 : (0 : ℝ) ≤ (i : ℝ) + 1 / 2 := by positivity
  have h0 : (0 : ℝ) ≤ coreArithmeticDef_2056 γ e := by positivity
  nlinarith [mul_le_mul h1 h1 h2 (by positivity : (0 : ℝ) ≤ coreArithmeticDef_2056 γ e + 1 / 2)]

theorem core_arithmetic_eq_lem_10282 (γ e : ℝ) (i : ℕ) :
    (coreArithmeticDef_814 γ e (i - 1) + 2 * coreArithmeticDef_814 γ e i + coreArithmeticDef_814 γ e (i + 1)) / 4 =
      coreArithmeticDef_814 γ e i - 1 / 2 := by
  rcases i with _ | i
  · simp only [coreArithmeticDef_814, zero_tsub, zero_add, Nat.cast_zero, Nat.cast_one]
    ring
  · simp only [coreArithmeticDef_814, Nat.add_sub_cancel]
    push_cast
    ring

theorem core_arithmetic_le_lem_1572 (γ e : ℝ) : 0 ≤ IsCoreArithmeticLePred264 γ e := by
  simp only [IsCoreArithmeticLePred264, core_arithmetic_le_lem_2752]
  have h0 : (0 : ℝ) ≤ coreArithmeticDef_2056 γ e := by positivity
  have : 1 / (2 * ((coreArithmeticDef_2056 γ e : ℝ) + 2) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  linarith

theorem core_arithmetic_le_lem_4590 (γ e : ℝ) (i : ℕ) :
    coreArithmeticDef_814 γ e i - 1 / 2 ≤ IsCoreArithmeticLePred264 γ e * coreArithmeticDef_814 γ e i := by
  have hM : 0 < (coreArithmeticDef_2860 γ e : ℝ) ^ 2 := by
    rw [core_arithmetic_le_lem_2752]
    positivity
  have hle := core_arithmetic_le_lem_6510 γ e i
  have log_height_le_lem_26 : coreArithmeticDef_814 γ e i / (2 * (coreArithmeticDef_2860 γ e : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have heq : IsCoreArithmeticLePred264 γ e * coreArithmeticDef_814 γ e i =
      coreArithmeticDef_814 γ e i - coreArithmeticDef_814 γ e i / (2 * (coreArithmeticDef_2860 γ e : ℝ) ^ 2) := by
    simp only [IsCoreArithmeticLePred264]
    ring
  linarith

theorem core_arithmetic_le_lem_4980 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (n : ℕ) :
    ∀ i : ℕ, i ≤ coreArithmeticDef_2056 γ e + 1 →
      IsCoreArithmeticLePred202 γ e i - card_exists_lem_2 γ e n i ≤ γ ^ 2 / (8 * e) * IsCoreArithmeticLePred264 γ e ^ n * coreArithmeticDef_814 γ e i := by
  have hK : 0 ≤ γ ^ 2 / (8 * e) := div_nonneg (sq_nonneg γ) (by positivity)
  have hρ := core_arithmetic_le_lem_1572 γ e
  induction n with
  | zero =>
    intro i hi
    by_cases hib : coreArithmeticDef_2056 γ e ≤ i
    · rw [core_arithmetic_eq_zero_lem_698 hib, core_arithmetic_eq_zero_lem_162 hγ he 0 hib, sub_self]
      exact mul_nonneg (mul_nonneg hK (pow_nonneg hρ 0)) (core_arithmetic_le_lem_240 hi)
    · push_neg at hib
      have h_step_hyp_57742 : card_exists_lem_2 γ e 0 i = 0 := rfl
      rw [h_step_hyp_57742, sub_zero, pow_zero, mul_one]
      have hsq := core_arithmetic_le_lem_4792 hγ he i
      have hm : max (γ - 4 * e * i) 0 ≤ γ := max_le (by nlinarith [Nat.cast_nonneg (α := ℝ) i]) hγ
      have matrix_linear_eq_zero_lem_508 : (max (γ - 4 * e * i) 0) ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ (le_max_right _ _) hm 2
      have hfix : IsCoreArithmeticLePred202 γ e i ≤ γ ^ 2 / (8 * e) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      exact le_trans hfix (le_mul_of_one_le_right hK (core_arithmetic_le_lem_4168 hib.le))
  | succ n ih =>
    intro i hi
    by_cases hib : coreArithmeticDef_2056 γ e ≤ i
    · rw [core_arithmetic_eq_zero_lem_698 hib, core_arithmetic_eq_zero_lem_162 hγ he (n + 1) hib, sub_self]
      exact mul_nonneg (mul_nonneg hK (pow_nonneg hρ _)) (core_arithmetic_le_lem_240 hi)
    · push_neg at hib
      have ht := core_arithmetic_le_lem_2396 (γ := γ) (e := e) (abs_le_lem_1608 hγ he n) i
      rw [core_arithmetic_eq_lem_4592 hγ he] at ht
      rw [core_arithmetic_le_lem_2944]
      have h1 := ih (i - 1) (by omega)
      have h2 := ih i (by omega)
      have h3 := ih (i + 1) (by omega)
      have hm := core_arithmetic_eq_lem_10282 γ e i
      have hr := core_arithmetic_le_lem_4590 γ e i
      have h_le_hyp_1650 : 0 ≤ γ ^ 2 / (8 * e) * IsCoreArithmeticLePred264 γ e ^ n := mul_nonneg hK (pow_nonneg hρ n)
      calc IsCoreArithmeticLePred202 γ e i - matrixLinearDef_20 γ e (card_exists_lem_2 γ e n) i
          ≤ ((IsCoreArithmeticLePred202 γ e (i - 1) - card_exists_lem_2 γ e n (i - 1)) + 2 * (IsCoreArithmeticLePred202 γ e i - card_exists_lem_2 γ e n i) +
              (IsCoreArithmeticLePred202 γ e (i + 1) - card_exists_lem_2 γ e n (i + 1))) / 4 := ht
        _ ≤ (γ ^ 2 / (8 * e) * IsCoreArithmeticLePred264 γ e ^ n * coreArithmeticDef_814 γ e (i - 1) +
              2 * (γ ^ 2 / (8 * e) * IsCoreArithmeticLePred264 γ e ^ n * coreArithmeticDef_814 γ e i) +
              γ ^ 2 / (8 * e) * IsCoreArithmeticLePred264 γ e ^ n * coreArithmeticDef_814 γ e (i + 1)) / 4 := by linarith
        _ = γ ^ 2 / (8 * e) * IsCoreArithmeticLePred264 γ e ^ n *
              ((coreArithmeticDef_814 γ e (i - 1) + 2 * coreArithmeticDef_814 γ e i + coreArithmeticDef_814 γ e (i + 1)) / 4) := by ring
        _ = γ ^ 2 / (8 * e) * IsCoreArithmeticLePred264 γ e ^ n * (coreArithmeticDef_814 γ e i - 1 / 2) := by rw [hm]
        _ ≤ γ ^ 2 / (8 * e) * IsCoreArithmeticLePred264 γ e ^ n * (IsCoreArithmeticLePred264 γ e * coreArithmeticDef_814 γ e i) :=
            mul_le_mul_of_nonneg_left hr h_le_hyp_1650
        _ = γ ^ 2 / (8 * e) * IsCoreArithmeticLePred264 γ e ^ (n + 1) * coreArithmeticDef_814 γ e i := by ring

end CoreArithmeticNs220

open CoreArithmeticNs220

theorem core_arithmetic_le_lem_1390 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (n : ℕ) {i : ℕ}
    (hi : i ≤ coreArithmeticDef_2056 γ e) :
    IsCoreArithmeticLePred202 γ e i - card_exists_lem_2 γ e n i ≤ γ ^ 2 / (8 * e) * IsCoreArithmeticLePred264 γ e ^ n * coreArithmeticDef_814 γ e i :=
  core_arithmetic_le_lem_4980 hγ he n i (by omega)

def combinatorics_graph_le_lem_1572 (B : ℕ) : ℕ := ⌈2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4)⌉₊

namespace CoreArithmeticNs220

theorem core_arithmetic_le_lem_2954 {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (h_le_hyp_8336 : 0 ≤ γ)
    (h_mem_hyp_3356 : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n : ℕ} (hn : combinatorics_graph_le_lem_1572 B ≤ n) :
    IsCoreArithmeticLePred264 γ e ^ n ≤ (24 * ((B : ℝ) + 4) ^ 4)⁻¹ := by
  have he0 : 0 < e := by rw [he]; positivity
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  set P : ℝ := (B : ℝ) + 4 with hP
  set N : ℝ := (coreArithmeticDef_2860 γ e : ℝ) with h_step_hyp_57466
  have h_le_hyp_4398 : N = coreArithmeticDef_2056 γ e + 2 := core_arithmetic_le_lem_2752 γ e
  have hb : (coreArithmeticDef_2056 γ e : ℝ) ≤ γ / (4 * e) + 1 / 2 := by
    unfold coreArithmeticDef_2056
    exact Nat.floor_le (by have := div_nonneg h_le_hyp_8336 (by positivity : (0 : ℝ) ≤ 4 * e); linarith)
  have val_fld_4070 : 0 < N := by rw [h_le_hyp_4398]; positivity
  have h_eq_zero_hyp_4 : N ≤ P := by rw [h_le_hyp_4398, hP]; linarith
  have h_le_hyp_5426 : N ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by linarith) h_eq_zero_hyp_4 2
  set x : ℝ := 1 / (2 * N ^ 2) with hx
  have h_step_hyp_18246 : 0 < 2 * N ^ 2 := mul_pos two_pos (pow_pos val_fld_4070 2)
  have hx0 : 0 < x := by rw [hx]; exact div_pos one_pos h_step_hyp_18246
  have hρ : IsCoreArithmeticLePred264 γ e = 1 - x := by simp only [IsCoreArithmeticLePred264, hx, h_step_hyp_57466]
  have h_lt_hyp_894 : 0 ≤ 1 - x := hρ ▸ core_arithmetic_le_lem_1572 γ e
  have h_le_hyp_1860 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have deriv_coeff_nat_deg_le_lem_6 : (1 - x) ^ n ≤ Real.exp (-x) ^ n := pow_le_pow_left₀ h_lt_hyp_894 h_le_hyp_1860 n
  rw [← Real.exp_nat_mul] at deriv_coeff_nat_deg_le_lem_6
  have h_step_hyp_23492 : (1 : ℝ) ≤ 24 * P ^ 4 := by
    have : (1 : ℝ) ≤ P ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have h_le_hyp_4022 : 0 ≤ Real.log (24 * P ^ 4) := Real.log_nonneg h_step_hyp_23492
  have hr : 2 * P ^ 2 * Real.log (24 * P ^ 4) ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (2 * P ^ 2 * Real.log (24 * P ^ 4))
    have h2 : (combinatorics_graph_le_lem_1572 B : ℝ) ≤ n := by exact_mod_cast hn
    unfold combinatorics_graph_le_lem_1572 at h2
    rw [← hP] at h2
    linarith
  have hL : Real.log (24 * P ^ 4) ≤ n * x := by
    rw [hx, mul_one_div, le_div_iff₀ h_step_hyp_18246]
    nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_5426 h_le_hyp_4022]
  have matrix_linear_eq_lem_5150 : Real.exp (n * -x) ≤ Real.exp (-Real.log (24 * P ^ 4)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, Real.exp_log (by positivity)] at matrix_linear_eq_lem_5150
  rw [hρ]
  exact le_trans deriv_coeff_nat_deg_le_lem_6 matrix_linear_eq_lem_5150

theorem matrix_linear_le_lem_1738 {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (h_le_hyp_8336 : 0 ≤ γ)
    (hγ : γ ≤ 7 / 3) (h_mem_hyp_3356 : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n : ℕ} (hn : combinatorics_graph_le_lem_1572 B ≤ n) {i : ℕ}
    (hi : i ≤ coreArithmeticDef_2056 γ e) :
    γ ^ 2 * IsCoreArithmeticLePred264 γ e ^ n * coreArithmeticDef_814 γ e i ≤ e ^ 2 := by
  have he0 : 0 < e := by rw [he]; positivity
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  set P : ℝ := (B : ℝ) + 4 with hP
  have h_lt_hyp_200 : 0 < P := by rw [hP]; positivity
  have hR := core_arithmetic_le_lem_2954 hB he h_le_hyp_8336 h_mem_hyp_3356 hn
  rw [← hP] at hR
  have h_ne_zero_hyp_34 : 0 ≤ coreArithmeticDef_814 γ e i := core_arithmetic_le_lem_240 (by omega)
  have hb : (coreArithmeticDef_2056 γ e : ℝ) ≤ γ / (4 * e) + 1 / 2 := by
    unfold coreArithmeticDef_2056
    exact Nat.floor_le (by have := div_nonneg h_le_hyp_8336 (by positivity : (0 : ℝ) ≤ 4 * e); linarith)
  have h_eq_zero_hyp_4 : (coreArithmeticDef_2860 γ e : ℝ) ≤ P := by rw [core_arithmetic_le_lem_2752, hP]; linarith
  have h_step_hyp_41756 : coreArithmeticDef_814 γ e i ≤ P ^ 2 :=
    le_trans (core_arithmetic_le_lem_6510 γ e i) (pow_le_pow_left₀ (by positivity) h_eq_zero_hyp_4 2)
  have s1 : γ ^ 2 * IsCoreArithmeticLePred264 γ e ^ n * coreArithmeticDef_814 γ e i ≤ γ ^ 2 * (24 * P ^ 4)⁻¹ * P ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hR (sq_nonneg γ)) h_step_hyp_41756 h_ne_zero_hyp_34 (by positivity)
  have s2 : γ ^ 2 * (24 * P ^ 4)⁻¹ * P ^ 2 = γ ^ 2 / (24 * P ^ 2) := by
    field_simp
  have matrix_linear_eq_lem_6442 : e ^ 2 = 1 / (2 * (B : ℝ) + 2) ^ 2 := by rw [he, div_pow, one_pow]
  have witt_subspace_eq_lem_2272 : γ ^ 2 / (24 * P ^ 2) ≤ e ^ 2 := by
    rw [matrix_linear_eq_lem_6442, div_le_div_iff₀ (by positivity) (by positivity)]
    have h_step_hyp_56298 : γ ^ 2 ≤ 49 / 9 := by nlinarith
    have h_le_hyp_5894 : (2 * (B : ℝ) + 2) ^ 2 ≤ 4 * P ^ 2 := by rw [hP]; nlinarith
    have := mul_le_mul_of_nonneg_right h_step_hyp_56298 (sq_nonneg (2 * (B : ℝ) + 2))
    nlinarith [sq_nonneg P]
  linarith

end CoreArithmeticNs220

theorem core_arithmetic_le_lem_252 {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (h_le_hyp_8336 : 0 ≤ γ)
    (hγ : γ ≤ 7 / 3) (h_mem_hyp_3356 : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n : ℕ} (hn : combinatorics_graph_le_lem_1572 B ≤ n) (i : ℕ) :
    (max (γ - 4 * e * (i + 1 / 2) - e) 0) ^ 2 ≤ 8 * e * card_exists_lem_2 γ e n i ∧
      8 * e * card_exists_lem_2 γ e n i ≤ (max (γ - 4 * e * i) 0) ^ 2 := by
  have he0 : 0 < e := by rw [he]; positivity
  have h_le_hyp_14826 : 0 ≤ card_exists_lem_2 γ e n i := mono_abs_le_lem_28 γ e n i
  refine ⟨?_, le_trans (mul_le_mul_of_nonneg_left (abs_le_lem_1608 h_le_hyp_8336 he0 n i) (by positivity))
    (core_arithmetic_le_lem_4792 h_le_hyp_8336 he0 i)⟩
  have hsq := core_arithmetic_le_lem_3828 h_le_hyp_8336 he0 i
  by_cases hae : γ - 4 * e * (i + 1 / 2) - e ≤ 0
  · rw [max_eq_right hae]
    nlinarith
  · push_neg at hae
    have ha : 0 ≤ γ - 4 * e * (i + 1 / 2) := by linarith
    rw [max_eq_left hae.le]
    rw [max_eq_left ha] at hsq
    by_cases hib : i ≤ coreArithmeticDef_2056 γ e
    · have hr := core_arithmetic_le_lem_1390 h_le_hyp_8336 he0 n hib
      have h_step_hyp_22378 := matrix_linear_le_lem_1738 hB he h_le_hyp_8336 hγ h_mem_hyp_3356 hn hib
      have h_step_hyp_44772 : 8 * e * (γ ^ 2 / (8 * e)) = γ ^ 2 := by field_simp
      have h_dvd_hyp_98 : 8 * e * (IsCoreArithmeticLePred202 γ e i - card_exists_lem_2 γ e n i) ≤
          γ ^ 2 * IsCoreArithmeticLePred264 γ e ^ n * coreArithmeticDef_814 γ e i := by
        calc 8 * e * (IsCoreArithmeticLePred202 γ e i - card_exists_lem_2 γ e n i)
            ≤ 8 * e * (γ ^ 2 / (8 * e) * IsCoreArithmeticLePred264 γ e ^ n * coreArithmeticDef_814 γ e i) :=
              mul_le_mul_of_nonneg_left hr (by positivity)
          _ = 8 * e * (γ ^ 2 / (8 * e)) * (IsCoreArithmeticLePred264 γ e ^ n * coreArithmeticDef_814 γ e i) := by ring
          _ = γ ^ 2 * IsCoreArithmeticLePred264 γ e ^ n * coreArithmeticDef_814 γ e i := by rw [h_step_hyp_44772]; ring
      nlinarith [mul_nonneg he0.le hae.le]
    · push_neg at hib
      rw [core_arithmetic_eq_zero_lem_698 hib.le, mul_zero] at hsq
      nlinarith

end AnalyticZeroFree.WittSubspaceNs8
