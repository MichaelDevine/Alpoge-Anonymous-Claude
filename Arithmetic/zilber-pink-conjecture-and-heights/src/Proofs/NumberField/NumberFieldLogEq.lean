import Proofs.NumberField.NumberFieldPlaceMvpoly13

noncomputable section
namespace aux_sym_5167.AuxNs395.AuxNs3655
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_4157 (aux_sym_8097)

private theorem aux_eq_lem_9961 (h x : ℕ) : aux_sym_8097 (h + 1) x = 2 ^ aux_sym_8097 h x := rfl

private theorem aux_lem_28060 : ∀ h : ℕ, Monotone (aux_sym_8097 h)
  | 0 => fun _ _ hab => hab
  | h + 1 => fun a b hab => by
    rw [aux_eq_lem_9961, aux_eq_lem_9961]
    exact Nat.pow_le_pow_right (by norm_num) (aux_lem_28060 h hab)

private theorem aux_le_lem_8039 : ∀ h x : ℕ, x ≤ aux_sym_8097 h x
  | 0, _ => le_rfl
  | h + 1, x => by
    rw [aux_eq_lem_9961]
    exact (aux_le_lem_8039 h x).trans (Nat.lt_two_pow_self).le

private theorem aux_le_lem_9209 {x : ℕ} (hx : 1 ≤ x) : 4 * (aux_sym_8097 3 x + 1) ≤ aux_sym_8097 3 (x + 1) := by
  have h3 : aux_sym_8097 3 (x + 1) = 2 ^ (aux_sym_8097 2 x) ^ 2 := by
    show 2 ^ 2 ^ 2 ^ (x + 1) = 2 ^ (2 ^ 2 ^ x) ^ 2
    rw [pow_succ 2 x, pow_mul]
  have h2 : aux_sym_8097 3 x = 2 ^ aux_sym_8097 2 x := rfl
  have hx2 : 2 ≤ 2 ^ x := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx
  have hT : 4 ≤ aux_sym_8097 2 x := by
    show 4 ≤ 2 ^ 2 ^ x
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx2
  have hsq : aux_sym_8097 2 x + 3 ≤ aux_sym_8097 2 x ^ 2 := by nlinarith
  have aux_sym_5406 : 2 ^ (aux_sym_8097 2 x + 3) ≤ 2 ^ aux_sym_8097 2 x ^ 2 := Nat.pow_le_pow_right (by norm_num) hsq
  have h1 : 1 ≤ 2 ^ aux_sym_8097 2 x := Nat.one_le_two_pow
  rw [pow_add] at aux_sym_5406
  rw [h3, h2]
  norm_num at aux_sym_5406
  linarith

private theorem aux_le_lem_9104 {u v : ℕ} (h : u ≤ 5 * v) (aux_sym_6589 : 1 ≤ v) : u ^ 3 + 1 ≤ 126 * v ^ 3 := by
  have h1 : u ^ 3 ≤ (5 * v) ^ 3 := Nat.pow_le_pow_left h 3
  have h2 : 1 ≤ v ^ 3 := Nat.one_le_pow _ _ aux_sym_6589
  nlinarith

private theorem aux_le_lem_4280 {p q : ℕ} (h : p ≤ 126 ^ 5 * q) (hq : 1 ≤ q) :
    10 ^ 15 * p + 1 ≤ 10 ^ 26 * q := by
  nlinarith

private theorem aux_le_lem_3457 (g : ℕ) :
    10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 + 1 ≤ 10 ^ 26 * (g + 1) ^ 30 := by
  have aux_sym_6589 : 1 ≤ (g + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have ha : (g + 2) ^ 2 + 1 ≤ 5 * (g + 1) ^ 2 := by nlinarith
  have hb := aux_le_lem_9104 ha aux_sym_6589
  have hc : (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 ≤ 126 ^ 5 * (g + 1) ^ 30 := by
    calc (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 ≤ (126 * ((g + 1) ^ 2) ^ 3) ^ 5 := Nat.pow_le_pow_left hb 5
      _ = 126 ^ 5 * (g + 1) ^ 30 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  exact aux_le_lem_4280 hc (Nat.one_le_pow _ _ (by omega))

private theorem aux_le_lem_9065 (g : ℕ) : g ≤ 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := by
  calc g ≤ (g + 2) ^ 2 + 1 := by nlinarith
    _ ≤ ((g + 2) ^ 2 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    _ ≤ ((g + 2) ^ 2 + 1) ^ 3 + 1 := Nat.le_succ _
    _ ≤ (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    _ ≤ 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := Nat.le_mul_of_pos_left _ (by norm_num)

theorem aux_le_lem_2679 (g : ℕ) :
    4 * (aux_sym_8097 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) ≤ aux_sym_8097 3 (10 ^ 26 * (g + 1) ^ 30) := by
  have hx : 1 ≤ 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := by
    have : 0 < 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := by positivity
    exact this
  exact (aux_le_lem_9209 hx).trans (aux_lem_28060 3 (aux_le_lem_3457 g))

private theorem le_of_number_field_lem_44 (hS : numberFieldDef_42) (F : Type) [Field F] [NumberField F] :
    (∀ B : ℕ, (B : ℝ) ≤ auxDef_26 B F) ∧ (∀ B B' : ℕ, B ≤ B' → auxDef_26 B F ≤ auxDef_26 B' F) ∧
      ∀ B : ℕ, 4 * auxDef_26 B F ≤ auxDef_26 (4 * B) F := by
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

private theorem log_le_of_number_field_lem_18 (hS : numberFieldDef_42) {n c C : ℕ} (hc : n + 1 ≤ c) (hC : 4 * c ≤ C) (F : Type)
    [Field F] [NumberField F] : 2 * Real.log (n + 1) + 2 * auxDef_26 c F ≤ auxDef_26 C F := by
  obtain ⟨aux_sym_6294, hmono, hmul⟩ := le_of_number_field_lem_44 hS F
  have aux_sym_5417 : Real.log (n + 1) ≤ n + 1 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h1 : ((n : ℝ) + 1) ≤ c := by exact_mod_cast hc
  have h2 := aux_sym_6294 c
  have h3 := hmul c
  have h4 := hmono _ _ hC
  linarith

theorem log_le_of_number_field_lem_3 (hS : numberFieldDef_42) {g n : ℕ} (hn : n ≤ g) (F : Type) [Field F]
    [NumberField F] :
    2 * Real.log (n + 1) + 2 * auxDef_26 (aux_sym_8097 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) F ≤
      auxDef_26 (aux_sym_8097 3 (10 ^ 26 * (g + 1) ^ 30)) F :=
  log_le_of_number_field_lem_18 hS (Nat.add_le_add_right (hn.trans ((aux_le_lem_9065 g).trans (aux_le_lem_8039 3 _))) 1)
    (aux_le_lem_2679 g) F

end aux_sym_5167.AuxNs395.AuxNs3655
