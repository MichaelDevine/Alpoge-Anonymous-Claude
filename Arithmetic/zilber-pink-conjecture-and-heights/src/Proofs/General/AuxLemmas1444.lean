module
public import Proofs.Measure.MeasurableLe

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs5789

namespace AuxNs438

def auxDef_1602 (e : ℝ) (B : ℕ) (i : ℕ) : ℝ := 2 * e * (max ((B : ℝ) - 1 - i) 0) ^ 2

theorem aux_le_lem_103 (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : 0 ≤ aux_sym_153 γ e om i := by
  have h₁ := le_max_right ((aux_sym_8356 γ om i + om i) / 2 - e) 0
  have h₂ := le_max_right ((om i + om (i + 1)) / 2 - e) 0
  simp only [aux_sym_153, auxDef_4841, auxDef_2225]
  linarith

theorem aux_le_lem_109 {γ γ' e : ℝ} (hγ : max γ 0 ≤ max γ' 0) {om aux_sym_5885 : ℕ → ℝ} (h : ∀ j, om j ≤ aux_sym_5885 j) (i : ℕ) :
    aux_sym_153 γ e om i ≤ aux_sym_153 γ' e aux_sym_5885 i := by
  have hp : aux_sym_8356 γ om i ≤ aux_sym_8356 γ' aux_sym_5885 i := by
    unfold aux_sym_8356
    split_ifs
    · linarith [h 0]
    · exact h _
  have hx : auxDef_4841 γ e om i ≤ auxDef_4841 γ' e aux_sym_5885 i := by
    unfold auxDef_4841
    exact max_le_max (by linarith [h i]) le_rfl
  have hy : auxDef_2225 e om i ≤ auxDef_2225 e aux_sym_5885 i := by
    unfold auxDef_2225
    exact max_le_max (by linarith [h i, h (i + 1)]) le_rfl
  simp only [aux_sym_153]
  linarith

theorem aux_eq_lem_1631 {e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (i : ℕ) :
    aux_sym_8356 (2 * e * (2 * B - 1)) (auxDef_1602 e B) i = 2 * e * (max ((B : ℝ) - i) 0) ^ 2 := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [aux_sym_8356, ↓reduceIte, auxDef_1602, Nat.cast_zero, sub_zero]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1), max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ)),
      max_eq_left (by nlinarith : (0 : ℝ) ≤ 2 * e * (2 * B - 1))]
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [aux_sym_8356, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, auxDef_1602, Nat.cast_add, Nat.cast_one]
    rw [show (B : ℝ) - ((j : ℝ) + 1) = (B : ℝ) - 1 - j by ring]

theorem aux_eq_lem_13026 {e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (i : ℕ) :
    aux_sym_153 (2 * e * (2 * B - 1)) e (auxDef_1602 e B) i = auxDef_1602 e B i := by
  have hp := aux_eq_lem_1631 he hB i
  simp only [aux_sym_153, auxDef_4841, auxDef_2225]
  rw [hp]
  simp only [auxDef_1602, Nat.cast_add, Nat.cast_one]
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rcases le_or_gt ((i : ℝ) + 2) B with h | h
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - i), max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1 - i),
      max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1 - (i + 1))]
    have hm : (1 : ℝ) ≤ (B : ℝ) - 1 - i := by linarith
    have hX : (2 * e * ((B : ℝ) - i) ^ 2 + 2 * e * ((B : ℝ) - 1 - i) ^ 2) / 2 - e =
        2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - i) := by ring
    have hY : (2 * e * ((B : ℝ) - 1 - i) ^ 2 + 2 * e * ((B : ℝ) - 1 - (i + 1)) ^ 2) / 2 - e =
        2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - 1 - i - 1) := by ring
    have h_step_54353 : 0 ≤ 2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - i) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two he) (by linarith)) (by linarith)
    have h_step_33655 : 0 ≤ 2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - 1 - i - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two he) (by linarith)) (by linarith)
    rw [hX, hY, max_eq_left h_step_54353, max_eq_left h_step_33655]
    ring
  · have hn : B < i + 2 := by exact_mod_cast h
    have hn' : (B : ℝ) ≤ i + 1 := by exact_mod_cast (show B ≤ i + 1 by omega)
    rw [max_eq_right (by linarith : (B : ℝ) - 1 - i ≤ 0), max_eq_right (by linarith : (B : ℝ) - 1 - (i + 1) ≤ 0)]
    have ha : max ((B : ℝ) - i) 0 ≤ 1 := max_le (by linarith) zero_le_one
    have ha0 : 0 ≤ max ((B : ℝ) - i) 0 := le_max_right _ _
    have hsq : max ((B : ℝ) - i) 0 ^ 2 ≤ 1 := by nlinarith
    have hX : (2 * e * max ((B : ℝ) - i) 0 ^ 2 + 2 * e * (0 : ℝ) ^ 2) / 2 - e ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hsq he]
    have hY : (2 * e * (0 : ℝ) ^ 2 + 2 * e * (0 : ℝ) ^ 2) / 2 - e ≤ 0 := by nlinarith
    rw [max_eq_right hX, max_eq_right hY]
    ring

theorem aux_sym_7509 {e : ℝ} (he : 0 ≤ e) (B i : ℕ) : 0 ≤ auxDef_1602 e B i := by
  unfold auxDef_1602
  positivity

theorem aux_le_lem_3669 {γ e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (hγ : max γ 0 ≤ max (2 * e * (2 * B - 1)) 0)
    (N : ℕ) : ∀ i, 0 ≤ aux_sym_338 γ e N i ∧ aux_sym_338 γ e N i ≤ auxDef_1602 e B i := by
  induction N with
  | zero => intro i; simp only [aux_sym_338, Function.iterate_zero, id, Pi.zero_apply]; exact ⟨le_rfl, aux_sym_7509 he B i⟩
  | succ N ih =>
    intro i
    have h_step_51110 : aux_sym_338 γ e (N + 1) = aux_sym_153 γ e (aux_sym_338 γ e N) := by
      simp only [aux_sym_338]
      exact Function.iterate_succ_apply' _ _ _
    rw [h_step_51110]
    refine ⟨aux_le_lem_103 _ _ _ _, ?_⟩
    calc aux_sym_153 γ e (aux_sym_338 γ e N) i ≤ aux_sym_153 (2 * e * (2 * B - 1)) e (auxDef_1602 e B) i :=
          aux_le_lem_109 hγ (fun j => (ih j).2) i
      _ = auxDef_1602 e B i := aux_eq_lem_13026 he hB i

end AuxNs438

theorem aux_eq_zero_lem_238 {γ : ℝ} (hγ : γ ≤ 1) {B : ℕ} (hB : 1 ≤ B) (N : ℕ) {i : ℕ} (hi : B ≤ i) :
    aux_sym_338 γ (1 / (2 * B)) N i = 0 := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have he : (0 : ℝ) ≤ 1 / (2 * B) := by positivity
  have hg : 2 * (1 / (2 * (B : ℝ))) * (2 * B - 1) = 2 - 1 / B := by
    field_simp
  have hγ' : max γ 0 ≤ max (2 * (1 / (2 * (B : ℝ))) * (2 * B - 1)) 0 := by
    rw [hg]
    have : (1 : ℝ) / B ≤ 1 := by rw [div_le_one (by linarith)]; exact hB'
    exact max_le_max (by linarith) le_rfl
  obtain ⟨h0, h1⟩ := AuxNs438.aux_le_lem_3669 he hB hγ' N i
  have hz : AuxNs438.auxDef_1602 (1 / (2 * B)) B i = 0 := by
    have hi' : (B : ℝ) ≤ i := by exact_mod_cast hi
    simp only [AuxNs438.auxDef_1602]
    rw [max_eq_right (by linarith : (B : ℝ) - 1 - i ≤ 0)]
    ring
  linarith

end aux_sym_9833.AuxNs5789
