module
public import Proofs.LinearRecurrence.CorollariesCoprimeSeparableCoeffPart4
public import Proofs.LinearRecurrence.CorollariesLinearRecurrenceExists
public import Mathlib.Algebra.CubicDiscriminant

@[expose] public section

namespace Corollaries

open Real Polynomial AbcStatement NumberField

def IsLinearRecurrenceLePred28 (E X₀ : ℕ) : Prop :=
  ∀ x : ℝ, (X₀ : ℝ) ≤ x → ∀ m₁ m₂ m₃ : ℕ, x ≤ m₁ → m₁ < m₂ → m₂ < m₃ →
    (m₃ : ℝ) ≤ x + x ^ (1 / ((E : ℝ) + 1)) →
      ¬ (IsPrimeDvdPred22 (m₁ : ℤ) ∧ IsPrimeDvdPred22 (m₂ : ℤ) ∧ IsPrimeDvdPred22 (m₃ : ℤ))

def linearRecurrenceDef_16 (M : ℕ → ℕ → ℕ) : ℕ := 16 * M 3 3 + 15

def linearRecurrenceDef_222 (M : ℕ → ℕ → ℕ) : ℕ := 2 ^ 16 * 3 ^ (8 * M 3 3)

private lemma abs_le_lem_1862 {x y : ℤ} (hx : IsPrimeDvdPred22 x) (hy : IsPrimeDvdPred22 y) :
    IsPrimeDvdPred22 (x * y) := by
  intro p hp hd
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
  · exact (hx p hp h).mul_right y
  · exact (hy p hp h).mul_left x

private lemma exp_le_lem_430 (m : ℕ) : 1 ≤ naturalRadical m :=
  Finset.one_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le

private lemma core_arithmetic_le_of_prime_lem_98 {x : ℤ} (hx0 : x ≠ 0) (hx : IsPrimeDvdPred22 x) :
    naturalRadical x.natAbs ^ 2 ≤ x.natAbs := by
  have hn : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx0
  unfold naturalRadical
  rw [← Finset.prod_pow]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_le_prod fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd : (p : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  have h2 : p ^ 2 ∣ x.natAbs := Int.natCast_dvd.mp (by exact_mod_cast hx p hpr hd)
  exact (hpr.pow_dvd_iff_le_factorization hn).mp h2

private noncomputable def natDegDef_4 (a b : ℤ) : ℤ[X] := (⟨1, a + b, a * b, 0⟩ : Cubic ℤ).toPoly

private lemma nat_deg_eq_lem_172 (a b : ℤ) : (natDegDef_4 a b).natDegree = 3 :=
  Cubic.natDegree_of_a_ne_zero one_ne_zero

private lemma linear_recurrence_eq_lem_662 (a b m : ℤ) : (natDegDef_4 a b).eval m = m * (m + a) * (m + b) := by
  simp [natDegDef_4, Cubic.toPoly]
  ring

private lemma core_arithmetic_eq_lem_23878 (f : ℤ[X]) (m : ℤ) : coeffNatDegSumDef_18 f m 1 = f.eval m := by
  rw [coeffNatDegSumDef_18, eval_eq_sum_range]
  simp

private lemma separable_prop_lem_12 {a b : ℤ} (ha : 0 < a) (hab : a < b) :
    ((natDegDef_4 a b).map (Int.castRingHom ℚ)).Separable := by
  have h : (natDegDef_4 a b).map (Int.castRingHom ℚ) =
      ∏ i : Fin 3, (X - C (![0, -(a : ℚ), -(b : ℚ)] i)) := by
    simp [natDegDef_4, Cubic.toPoly, Fin.prod_univ_three]
    ring
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hab' : (a : ℚ) < b := by exact_mod_cast hab
  rw [h, separable_prod_X_sub_C_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

private lemma coeff_abs_le_lem_2 {a b : ℤ} (ha : 0 < a) (hab : a < b) (i : ℕ) :
    |(natDegDef_4 a b).coeff i| ≤ 2 * b ^ 2 := by
  have hb1 : 1 ≤ b := by omega
  rcases i with _ | _ | _ | _ | i
  · rw [natDegDef_4, Cubic.coeff_eq_d]
    simp
    positivity
  · rw [natDegDef_4, Cubic.coeff_eq_c]
    dsimp only
    rw [abs_of_pos (mul_pos ha (by omega))]
    nlinarith
  · rw [natDegDef_4, Cubic.coeff_eq_b]
    dsimp only
    rw [abs_of_pos (by omega)]
    nlinarith
  · rw [natDegDef_4, Cubic.coeff_eq_a]
    simp
    nlinarith
  · rw [natDegDef_4, Cubic.coeff_eq_zero (by omega)]
    simp
    positivity

theorem linear_recurrence_prop_lem_16 {M : ℕ → ℕ → ℕ} (h : IsCoprimeSeparableCoeffNeZeroPred M) :
    IsLinearRecurrenceLePred28 (linearRecurrenceDef_16 M) (linearRecurrenceDef_222 M) := by
  intro x hx m₁ m₂ m₃ hx1 h12 h23 h3 ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩
  set A : ℕ := M 3 3 with h_step_hyp_60346
  have hE : ((linearRecurrenceDef_16 M : ℕ) : ℝ) + 1 = 16 * ((A : ℝ) + 1) := by
    simp only [linearRecurrenceDef_16, h_step_hyp_60346]
    push_cast
    ring
  set η : ℝ := 1 / ((linearRecurrenceDef_16 M : ℝ) + 1) with hη
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have h_lt_hyp_1032 : 0 < η := by rw [hη, hE]; positivity
  have h_step_hyp_18174 : η * (16 * ((A : ℝ) + 1)) = 1 := by rw [hη, hE]; field_simp
  have h_le_hyp_6070 : η ≤ 1 := by nlinarith
  have h_step_hyp_17392 : (A : ℝ) * η ≤ 1 / 16 := by nlinarith
  have h_log_eq_hyp_6 : 0 < log 2 := log_pos (by norm_num)
  have h_le_hyp_10386 : log 2 ≤ log 3 := log_le_log (by norm_num) (by norm_num)
  have h_step_hyp_61424 : 0 < linearRecurrenceDef_222 M := by unfold linearRecurrenceDef_222; positivity
  have hX1 : (1 : ℝ) ≤ linearRecurrenceDef_222 M := by exact_mod_cast h_step_hyp_61424
  have h_log_le_hyp_386 : log (linearRecurrenceDef_222 M : ℝ) = 16 * log 2 + 8 * A * log 3 := by
    simp only [linearRecurrenceDef_222, h_step_hyp_60346]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, log_mul (by positivity) (by positivity), log_pow,
      log_pow]
    push_cast
    ring
  have hx0 : 0 < x := by linarith
  have h_le_hyp_2638 : 1 ≤ x := by linarith
  set t : ℝ := (m₁ : ℝ) with ht
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by linarith
  have hm₁ : 0 < m₁ := by exact_mod_cast (show (0 : ℝ) < m₁ by linarith)
  have h_eq_hyp_6714 : (m₁ : ℝ) < m₂ := by exact_mod_cast h12
  have h_eq_hyp_7186 : (m₂ : ℝ) < m₃ := by exact_mod_cast h23
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x ^ η := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := hy ▸ one_le_rpow h_le_hyp_2638 h_lt_hyp_1032.le
  have hyx : y ≤ x := by
    have := rpow_le_rpow_of_exponent_le h_le_hyp_2638 h_le_hyp_6070
    rwa [rpow_one, ← hy] at this
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = (m₂ : ℤ) - m₁ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = (m₃ : ℤ) - m₁ := ⟨_, rfl⟩
  have ha0 : 0 < a := by omega
  have hab : a < b := by omega
  have hby : (b : ℝ) ≤ y := by
    rw [hb]
    push_cast
    linarith
  set H : ℕ := 2 * (m₃ - m₁) ^ 2 with h_step_hyp_47006
  have h_step_hyp_60686 : (H : ℤ) = 2 * b ^ 2 := by
    rw [h_step_hyp_47006, hb]
    push_cast [Nat.cast_sub (show m₁ ≤ m₃ by omega)]
    ring
  have h_step_hyp_49376 : 2 ≤ H := by rw [h_step_hyp_47006]; nlinarith [show 1 ≤ m₃ - m₁ by omega]
  have h_matrix_mem_hyp_2 : (H : ℝ) ≤ 2 * y ^ 2 := by
    have h_step_hyp_50364 : (H : ℝ) = 2 * (b : ℝ) ^ 2 := by exact_mod_cast h_step_hyp_60686
    have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ b := by exact_mod_cast (show (0 : ℤ) ≤ b by omega)
    rw [h_step_hyp_50364]
    nlinarith
  have h_ne_zero_hyp_280 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hN : 1 * coeffNatDegSumDef_18 (natDegDef_4 a b) m₁ 1 = ((m₁ * m₂ * m₃ : ℕ) : ℤ) := by
    rw [one_mul, core_arithmetic_eq_lem_23878, linear_recurrence_eq_lem_662, ha, hb]
    push_cast
    ring
  have val_fld_4070 : m₁ * m₂ * m₃ ≠ 0 := (Nat.mul_pos (Nat.mul_pos hm₁ (by omega)) (by omega)).ne'
  have key := h (natDegDef_4 a b) (separable_prop_lem_12 ha0 hab) H 3 h_step_hyp_49376
    (fun i => h_step_hyp_60686 ▸ coeff_abs_le_lem_2 ha0 hab i) m₁ 1 isCoprime_one_right
    (by rw [hN]; exact_mod_cast val_fld_4070)
  rw [hN, Int.natAbs_natCast, nat_deg_eq_lem_172] at key
  have hmax : max |((m₁ : ℤ) : ℝ)| |((1 : ℤ) : ℝ)| = t := by
    simp only [Int.cast_natCast, Int.cast_one, abs_one]
    rw [abs_of_pos (by linarith), max_eq_left core_arithmetic_eq_lem_1284]
  rw [hmax, show ((3 : ℕ) : ℝ) - 1 - 1 / ((3 : ℕ) + 1) = 7 / 4 by norm_num] at key
  set R : ℝ := (naturalRadical (m₁ * m₂ * m₃) : ℝ) with hR
  have hR1 : 1 ≤ R := by
    have := exp_le_lem_430 (m₁ * m₂ * m₃)
    rw [hR]
    exact_mod_cast this
  have deriv_coeff_nat_deg_le_lem_6 : IsPrimeDvdPred22 ((m₁ * m₂ * m₃ : ℕ) : ℤ) := by
    push_cast
    exact abs_le_lem_1862 (abs_le_lem_1862 p1 p2) core_arithmetic_ne_zero_lem_70
  have hsq := core_arithmetic_le_of_prime_lem_98 (by exact_mod_cast val_fld_4070) deriv_coeff_nat_deg_le_lem_6
  rw [Int.natAbs_natCast] at hsq
  have h_sqrt_le_hyp_24 : R ^ 2 ≤ t * m₂ * m₃ := by
    rw [hR, ht]
    exact_mod_cast hsq
  have h_le_hyp_13718 : (m₃ : ℝ) ≤ 2 * t := by linarith
  have h_le_hyp_10670 : (m₂ : ℝ) * m₃ ≤ (2 * t) * (2 * t) :=
    mul_le_mul (by linarith) h_le_hyp_13718 (by positivity) (by positivity)
  have h_le_hyp_15456 : R ^ 2 ≤ 8 * t ^ 3 := by nlinarith
  set L := log t with hL
  have hxL : log x ≤ L := log_le_log hx0 hx1
  have h_le_hyp_4022 : 16 * log 2 + 8 * A * log 3 ≤ L := by
    have := log_le_log (by positivity) hx
    rw [h_log_le_hyp_386] at this
    linarith
  have h1 : 7 / 4 * L ≤ A * log H + log R := by
    have := log_le_log (by positivity) key
    rwa [log_rpow (by linarith), log_mul (by positivity) (by positivity), log_pow] at this
  have h3 : log H ≤ log 2 + 2 * (η * log x) := by
    have := log_le_log h_ne_zero_hyp_280 h_matrix_mem_hyp_2
    rwa [log_mul (by norm_num) (by positivity), log_pow, hy, log_rpow hx0] at this
  have h2 : A * log H ≤ A * (log 2 + 2 * (η * log x)) := mul_le_mul_of_nonneg_left h3 h_ne_zero_hyp_1368
  have h5 : A * (η * log x) ≤ A * (η * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxL h_lt_hyp_1032.le) h_ne_zero_hyp_1368
  have core_arithmetic_eq_lem_23628 : 2 * log R ≤ log 8 + 3 * L := by
    have := log_le_log (by positivity) h_le_hyp_15456
    rwa [log_pow, log_mul (by norm_num) (by positivity), log_pow] at this
  have h_dvd_hyp_98 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    norm_num
  have h7 : A * (η * L) ≤ L / 16 := by
    have := mul_le_mul_of_nonneg_right h_step_hyp_17392 (show 0 ≤ L from log_nonneg core_arithmetic_eq_lem_1284)
    linarith only [this]
  have h_eq_hyp_32 : A * log 2 ≤ A * log 3 := mul_le_mul_of_nonneg_left h_le_hyp_10386 h_ne_zero_hyp_1368
  linarith only [h1, h2, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32, h_le_hyp_4022, h_log_eq_hyp_6]

theorem linear_recurrence_le_lem_24 {M M' : ℕ → ℕ → ℕ} (hMM' : ∀ q n, M q n ≤ M' q n) :
    linearRecurrenceDef_16 M ≤ linearRecurrenceDef_16 M' ∧
      linearRecurrenceDef_222 M ≤ linearRecurrenceDef_222 M' := by
  have h := hMM' 3 3
  refine ⟨by unfold linearRecurrenceDef_16; omega, ?_⟩
  unfold linearRecurrenceDef_222
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem linear_recurrence_prop_lem_188 {E X₀ : ℕ}
    (h : IsLinearRecurrenceLePred28 E X₀) : IsLinearRecurrenceExistsPred20 :=
  ⟨1 / ((E : ℝ) + 1), by positivity, X₀, h⟩

end Corollaries
