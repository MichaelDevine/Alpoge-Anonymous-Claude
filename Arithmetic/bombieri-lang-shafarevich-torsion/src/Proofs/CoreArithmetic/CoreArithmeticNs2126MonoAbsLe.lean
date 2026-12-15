import Proofs.WittSubspace.PointBoundsMatrixLinearQuotients

noncomputable section
namespace Arithmetic2.PointBounds.CoreArithmeticNs2126
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open AbcStatement (tower)

private theorem mono_abs_le_lem_16 (h x : ℕ) : tower (h + 1) x = 2 ^ tower h x := rfl

private theorem core_arithmetic_le_lem_5722 : ∀ h : ℕ, Monotone (tower h)
  | 0 => fun _ _ hab => hab
  | h + 1 => fun a b hab => by
    rw [mono_abs_le_lem_16, mono_abs_le_lem_16]
    exact Nat.pow_le_pow_right (by norm_num) (core_arithmetic_le_lem_5722 h hab)

private theorem core_arithmetic_le_lem_5170 : ∀ h x : ℕ, x ≤ tower h x
  | 0, _ => le_rfl
  | h + 1, x => by
    rw [mono_abs_le_lem_16]
    exact (core_arithmetic_le_lem_5170 h x).trans (Nat.lt_two_pow_self).le

private theorem core_arithmetic_le_lem_5842 {x : ℕ} (hx : 1 ≤ x) : 4 * (tower 3 x + 1) ≤ tower 3 (x + 1) := by
  have h3 : tower 3 (x + 1) = 2 ^ (tower 2 x) ^ 2 := by
    show 2 ^ 2 ^ 2 ^ (x + 1) = 2 ^ (2 ^ 2 ^ x) ^ 2
    rw [pow_succ 2 x, pow_mul]
  have h2 : tower 3 x = 2 ^ tower 2 x := rfl
  have hx2 : 2 ≤ 2 ^ x := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx
  have hT : 4 ≤ tower 2 x := by
    show 4 ≤ 2 ^ 2 ^ x
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx2
  have hsq : tower 2 x + 3 ≤ tower 2 x ^ 2 := by nlinarith
  have deriv_coeff_nat_deg_le_lem_6 : 2 ^ (tower 2 x + 3) ≤ 2 ^ tower 2 x ^ 2 := Nat.pow_le_pow_right (by norm_num) hsq
  have h1 : 1 ≤ 2 ^ tower 2 x := Nat.one_le_two_pow
  rw [pow_add] at deriv_coeff_nat_deg_le_lem_6
  rw [h3, h2]
  norm_num at deriv_coeff_nat_deg_le_lem_6
  linarith

private theorem core_arithmetic_le_lem_5782 {u v : ℕ} (h : u ≤ 5 * v) (core_arithmetic_eq_lem_15176 : 1 ≤ v) : u ^ 3 + 1 ≤ 126 * v ^ 3 := by
  have h1 : u ^ 3 ≤ (5 * v) ^ 3 := Nat.pow_le_pow_left h 3
  have h2 : 1 ≤ v ^ 3 := Nat.one_le_pow _ _ core_arithmetic_eq_lem_15176
  nlinarith

private theorem core_arithmetic_le_lem_2812 {p q : ℕ} (h : p ≤ 126 ^ 5 * q) (hq : 1 ≤ q) :
    10 ^ 15 * p + 1 ≤ 10 ^ 26 * q := by
  nlinarith

private theorem core_arithmetic_le_lem_2284 (g : ℕ) :
    10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 + 1 ≤ 10 ^ 26 * (g + 1) ^ 30 := by
  have core_arithmetic_eq_lem_15176 : 1 ≤ (g + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have ha : (g + 2) ^ 2 + 1 ≤ 5 * (g + 1) ^ 2 := by nlinarith
  have hb := core_arithmetic_le_lem_5782 ha core_arithmetic_eq_lem_15176
  have hc : (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 ≤ 126 ^ 5 * (g + 1) ^ 30 := by
    calc (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 ≤ (126 * ((g + 1) ^ 2) ^ 3) ^ 5 := Nat.pow_le_pow_left hb 5
      _ = 126 ^ 5 * (g + 1) ^ 30 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  exact core_arithmetic_le_lem_2812 hc (Nat.one_le_pow _ _ (by omega))

private theorem core_arithmetic_le_lem_5744 (g : ℕ) : g ≤ 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := by
  calc g ≤ (g + 2) ^ 2 + 1 := by nlinarith
    _ ≤ ((g + 2) ^ 2 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    _ ≤ ((g + 2) ^ 2 + 1) ^ 3 + 1 := Nat.le_succ _
    _ ≤ (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    _ ≤ 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := Nat.le_mul_of_pos_left _ (by norm_num)

theorem core_arithmetic_le_lem_1794 (g : ℕ) :
    4 * (tower 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) ≤ tower 3 (10 ^ 26 * (g + 1) ^ 30) := by
  have hx : 1 ≤ 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := by
    have : 0 < 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := by positivity
    exact this
  exact (core_arithmetic_le_lem_5842 hx).trans (core_arithmetic_le_lem_5722 3 (core_arithmetic_le_lem_2284 g))

private theorem core_arithmetic_le_lem_2464 (hS : WittSubspaceStruct50) (F : Type) [Field F] [NumberField F] :
    (∀ B : ℕ, (B : ℝ) ≤ artinGaloisDef_10 B F) ∧ (∀ B B' : ℕ, B ≤ B' → artinGaloisDef_10 B F ≤ artinGaloisDef_10 B' F) ∧
      ∀ B : ℕ, 4 * artinGaloisDef_10 B F ≤ artinGaloisDef_10 (4 * B) F := by
  obtain ⟨-, hL⟩ := hS F
  refine ⟨fun B => ?_, fun B B' hB => ?_, fun B => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hL B
    rw [h2]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1
  · obtain ⟨h1, h2, h3⟩ := hL B
    obtain ⟨-, h2', -⟩ := hL B'
    rw [h2, h2']
    exact mul_le_mul (by exact_mod_cast hB) (h3 B' hB) (by linarith) (Nat.cast_nonneg _)
  · obtain ⟨-, h2, h3⟩ := hL B
    obtain ⟨-, h2', -⟩ := hL (4 * B)
    rw [h2, h2']
    push_cast
    have := mul_le_mul_of_nonneg_left (h3 (4 * B) (by omega)) (by positivity : (0 : ℝ) ≤ 4 * B)
    linarith

private theorem log_le_lem_668 (hS : WittSubspaceStruct50) {n c C : ℕ} (hc : n + 1 ≤ c) (hC : 4 * c ≤ C) (F : Type)
    [Field F] [NumberField F] : 2 * Real.log (n + 1) + 2 * artinGaloisDef_10 c F ≤ artinGaloisDef_10 C F := by
  obtain ⟨ideal_mem_lem_130, hmono, hmul⟩ := core_arithmetic_le_lem_2464 hS F
  have diff_on_diff_exists_lem_8 : Real.log (n + 1) ≤ n + 1 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h1 : ((n : ℝ) + 1) ≤ c := by exact_mod_cast hc
  have h2 := ideal_mem_lem_130 c
  have h3 := hmul c
  have h4 := hmono _ _ hC
  linarith

theorem log_le_lem_60 (hS : WittSubspaceStruct50) {g n : ℕ} (hn : n ≤ g) (F : Type) [Field F]
    [NumberField F] :
    2 * Real.log (n + 1) + 2 * artinGaloisDef_10 (tower 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) F ≤
      artinGaloisDef_10 (tower 3 (10 ^ 26 * (g + 1) ^ 30)) F :=
  log_le_lem_668 hS (Nat.add_le_add_right (hn.trans ((core_arithmetic_le_lem_5744 g).trans (core_arithmetic_le_lem_5170 3 _))) 1)
    (core_arithmetic_le_lem_1794 g) F

end Arithmetic2.PointBounds.CoreArithmeticNs2126
