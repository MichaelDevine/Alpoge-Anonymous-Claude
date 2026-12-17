module
public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_9833
namespace AuxNs423

theorem aux_le_lem_593 {B d d' h_step_13107 h_step_19073 h_step_27638 ex : ℝ} (hB : B ≤ d * (h_step_13107 + h_step_19073) + ex) (hQ : 2 * h_step_13107 ≤ h_step_27638)
    (hd' : 0 ≤ d') : B + h_step_13107 * (2 * d' - d) ≤ d' * h_step_27638 + d * h_step_19073 + ex := by
  nlinarith [mul_le_mul_of_nonneg_left hQ hd']

def sqrtDef_7 (b q : ℕ) (j : ℕ) : ℕ := (fun x => Nat.sqrt x * b)^[j] q

theorem aux_eq_lem_12180 (b q : ℕ) : sqrtDef_7 b q 0 = q := rfl

theorem sqrt_eq_lem_5 (b q j : ℕ) : sqrtDef_7 b q (j + 1) = Nat.sqrt (sqrtDef_7 b q j) * b := by
  unfold sqrtDef_7
  rw [Function.iterate_succ_apply']

theorem aux_le_lem_1630 {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) : 1 ≤ sqrtDef_7 b q j := by
  induction j with
  | zero => simpa [aux_eq_lem_12180] using hq
  | succ j ih =>
    rw [sqrt_eq_lem_5]
    have : 1 ≤ Nat.sqrt (sqrtDef_7 b q j) := Nat.le_sqrt.mpr (by simpa using ih)
    nlinarith

theorem log_sqrt_le_lem_44 (x : ℕ) : 2 * Real.log (Nat.sqrt x) ≤ Real.log x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have hs1 : 1 ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by omega)
  have hs0 : (0 : ℝ) < Nat.sqrt x := by exact_mod_cast hs1
  have hsq : ((Nat.sqrt x : ℝ)) ^ 2 ≤ x := by exact_mod_cast Nat.sqrt_le' x
  calc 2 * Real.log (Nat.sqrt x) = Real.log ((Nat.sqrt x : ℝ) ^ 2) := by
        rw [Real.log_pow]; push_cast; ring
    _ ≤ Real.log x := Real.log_le_log (by positivity) hsq

theorem log_le_lem_20 {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) :
    Real.log (sqrtDef_7 b q (j + 1)) - 2 * Real.log b ≤ (Real.log (sqrtDef_7 b q j) - 2 * Real.log b) / 2 := by
  rw [sqrt_eq_lem_5]
  have hx1 : 1 ≤ sqrtDef_7 b q j := aux_le_lem_1630 hb hq j
  have hs1 : 1 ≤ Nat.sqrt (sqrtDef_7 b q j) := Nat.le_sqrt.mpr (by simpa using hx1)
  have hs0 : (0 : ℝ) < Nat.sqrt (sqrtDef_7 b q j) := by exact_mod_cast hs1
  have aux_sym_989 : (0 : ℝ) < b := by exact_mod_cast hb
  have h2 := log_sqrt_le_lem_44 (sqrtDef_7 b q j)
  push_cast
  rw [Real.log_mul hs0.ne' aux_sym_989.ne']
  linarith

theorem log_le_lem_33 {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) :
    Real.log (sqrtDef_7 b q j) - 2 * Real.log b ≤ (Real.log q - 2 * Real.log b) / 2 ^ j := by
  induction j with
  | zero => simp [aux_eq_lem_12180]
  | succ j ih =>
    calc Real.log (sqrtDef_7 b q (j + 1)) - 2 * Real.log b
        ≤ (Real.log (sqrtDef_7 b q j) - 2 * Real.log b) / 2 := log_le_lem_20 hb hq j
      _ ≤ ((Real.log q - 2 * Real.log b) / 2 ^ j) / 2 := by linarith
      _ = (Real.log q - 2 * Real.log b) / 2 ^ (j + 1) := by rw [pow_succ]; field_simp

theorem lt_of_log_lem_3 {b q N : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q)
    (h : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b) : sqrtDef_7 b q N < b ^ 4 := by
  have hle := log_le_lem_33 hb hq N
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  have h1 : (Real.log q - 2 * Real.log b) / 2 ^ N < 2 * Real.log b := by
    rw [div_lt_iff₀ hN]; linarith
  have hlt : Real.log (sqrtDef_7 b q N) < Real.log ((b : ℝ) ^ 4) := by
    rw [Real.log_pow]; push_cast; linarith
  by_contra hc
  push_neg at hc
  have h_step_34045 : (0 : ℝ) < (b : ℝ) ^ 4 := by positivity
  have : Real.log ((b : ℝ) ^ 4) ≤ Real.log (sqrtDef_7 b q N) :=
    Real.log_le_log h_step_34045 (by exact_mod_cast hc)
  linarith

theorem le_of_log_lem_66 {b q N : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q)
    (h : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b) :
    ∃ i ≤ N, sqrtDef_7 b q i < b ^ 4 ∧ ∀ j < i, b ^ 4 ≤ sqrtDef_7 b q j := by
  classical
  have hex : ∃ i, sqrtDef_7 b q i < b ^ 4 := ⟨N, lt_of_log_lem_3 hb hq h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (lt_of_log_lem_3 hb hq h), Nat.find_spec hex, fun j hj => ?_⟩
  exact not_lt.mp (Nat.find_min hex hj)

theorem aux_le_lem_2408 {b q j : ℕ} (h : b ^ 4 ≤ sqrtDef_7 b q j) : b ^ 3 ≤ sqrtDef_7 b q (j + 1) := by
  rw [sqrt_eq_lem_5]
  have : b ^ 2 ≤ Nat.sqrt (sqrtDef_7 b q j) := Nat.le_sqrt.mpr (by nlinarith [h])
  calc b ^ 3 = b ^ 2 * b := by ring
    _ ≤ Nat.sqrt (sqrtDef_7 b q   j) * b := Nat.mul_le_mul_right b this

end AuxNs423
end aux_sym_9833
