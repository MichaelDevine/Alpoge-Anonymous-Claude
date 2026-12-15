module
public import Mathlib

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
namespace Chain2

theorem core_arithmetic_le_lem_452 {B d d' h_step_hyp_14860 h_le_hyp_5312 h_step_hyp_31324 ex : ℝ} (hB : B ≤ d * (h_step_hyp_14860 + h_le_hyp_5312) + ex) (hQ : 2 * h_step_hyp_14860 ≤ h_step_hyp_31324)
    (hd' : 0 ≤ d') : B + h_step_hyp_14860 * (2 * d' - d) ≤ d' * h_step_hyp_31324 + d * h_le_hyp_5312 + ex := by
  nlinarith [mul_le_mul_of_nonneg_left hQ hd']

def coreArithmeticDef_1048 (b q : ℕ) (j : ℕ) : ℕ := (fun x => Nat.sqrt x * b)^[j] q

theorem core_arithmetic_eq_lem_18846 (b q : ℕ) : coreArithmeticDef_1048 b q 0 = q := rfl

theorem core_arithmetic_le_lem_4304 (b q j : ℕ) : coreArithmeticDef_1048 b q (j + 1) = Nat.sqrt (coreArithmeticDef_1048 b q j) * b := by
  unfold coreArithmeticDef_1048
  rw [Function.iterate_succ_apply']

theorem abs_le_lem_360 {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) : 1 ≤ coreArithmeticDef_1048 b q j := by
  induction j with
  | zero => simpa [core_arithmetic_eq_lem_18846] using hq
  | succ j ih =>
    rw [core_arithmetic_le_lem_4304]
    have : 1 ≤ Nat.sqrt (coreArithmeticDef_1048 b q j) := Nat.le_sqrt.mpr (by simpa using ih)
    nlinarith

theorem log_abs_le_lem_90 (x : ℕ) : 2 * Real.log (Nat.sqrt x) ≤ Real.log x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have hs1 : 1 ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by omega)
  have hs0 : (0 : ℝ) < Nat.sqrt x := by exact_mod_cast hs1
  have hsq : ((Nat.sqrt x : ℝ)) ^ 2 ≤ x := by exact_mod_cast Nat.sqrt_le' x
  calc 2 * Real.log (Nat.sqrt x) = Real.log ((Nat.sqrt x : ℝ) ^ 2) := by
        rw [Real.log_pow]; push_cast; ring
    _ ≤ Real.log x := Real.log_le_log (by positivity) hsq

theorem log_le_lem_50 {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) :
    Real.log (coreArithmeticDef_1048 b q (j + 1)) - 2 * Real.log b ≤ (Real.log (coreArithmeticDef_1048 b q j) - 2 * Real.log b) / 2 := by
  rw [core_arithmetic_le_lem_4304]
  have hx1 : 1 ≤ coreArithmeticDef_1048 b q j := abs_le_lem_360 hb hq j
  have hs1 : 1 ≤ Nat.sqrt (coreArithmeticDef_1048 b q j) := Nat.le_sqrt.mpr (by simpa using hx1)
  have hs0 : (0 : ℝ) < Nat.sqrt (coreArithmeticDef_1048 b q j) := by exact_mod_cast hs1
  have polynomial_rings_eq_lem_496 : (0 : ℝ) < b := by exact_mod_cast hb
  have h2 := log_abs_le_lem_90 (coreArithmeticDef_1048 b q j)
  push_cast
  rw [Real.log_mul hs0.ne' polynomial_rings_eq_lem_496.ne']
  linarith

theorem log_le_lem_84 {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) :
    Real.log (coreArithmeticDef_1048 b q j) - 2 * Real.log b ≤ (Real.log q - 2 * Real.log b) / 2 ^ j := by
  induction j with
  | zero => simp [core_arithmetic_eq_lem_18846]
  | succ j ih =>
    calc Real.log (coreArithmeticDef_1048 b q (j + 1)) - 2 * Real.log b
        ≤ (Real.log (coreArithmeticDef_1048 b q j) - 2 * Real.log b) / 2 := log_le_lem_50 hb hq j
      _ ≤ ((Real.log q - 2 * Real.log b) / 2 ^ j) / 2 := by linarith
      _ = (Real.log q - 2 * Real.log b) / 2 ^ (j + 1) := by rw [pow_succ]; field_simp

theorem core_arithmetic_lt_of_log_lem_4 {b q N : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q)
    (h : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b) : coreArithmeticDef_1048 b q N < b ^ 4 := by
  have hle := log_le_lem_84 hb hq N
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  have h1 : (Real.log q - 2 * Real.log b) / 2 ^ N < 2 * Real.log b := by
    rw [div_lt_iff₀ hN]; linarith
  have hlt : Real.log (coreArithmeticDef_1048 b q N) < Real.log ((b : ℝ) ^ 4) := by
    rw [Real.log_pow]; push_cast; linarith
  by_contra hc
  push_neg at hc
  have h_step_hyp_38566 : (0 : ℝ) < (b : ℝ) ^ 4 := by positivity
  have : Real.log ((b : ℝ) ^ 4) ≤ Real.log (coreArithmeticDef_1048 b q N) :=
    Real.log_le_log h_step_hyp_38566 (by exact_mod_cast hc)
  linarith

theorem core_arithmetic_exists_of_log_lem_2 {b q N : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q)
    (h : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b) :
    ∃ i ≤ N, coreArithmeticDef_1048 b q i < b ^ 4 ∧ ∀ j < i, b ^ 4 ≤ coreArithmeticDef_1048 b q j := by
  classical
  have hex : ∃ i, coreArithmeticDef_1048 b q i < b ^ 4 := ⟨N, core_arithmetic_lt_of_log_lem_4 hb hq h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (core_arithmetic_lt_of_log_lem_4 hb hq h), Nat.find_spec hex, fun j hj => ?_⟩
  exact not_lt.mp (Nat.find_min hex hj)

theorem core_arithmetic_le_lem_1656 {b q j : ℕ} (h : b ^ 4 ≤ coreArithmeticDef_1048 b q j) : b ^ 3 ≤ coreArithmeticDef_1048 b q (j + 1) := by
  rw [core_arithmetic_le_lem_4304]
  have : b ^ 2 ≤ Nat.sqrt (coreArithmeticDef_1048 b q j) := Nat.le_sqrt.mpr (by nlinarith [h])
  calc b ^ 3 = b ^ 2 * b := by ring
    _ ≤ Nat.sqrt (coreArithmeticDef_1048 b q   j) * b := Nat.mul_le_mul_right b this

end Chain2
end AnalyticZeroFree
