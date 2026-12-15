module
public import Proofs.ConvexMeasure.CoreArithmeticNs3406ConvexMeasureLe

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs3406

namespace CoreArithmeticNs224

def IsCoreArithmeticLePred44 (e : ℝ) (B : ℕ) (i : ℕ) : ℝ := 2 * e * (max ((B : ℝ) - 1 - i) 0) ^ 2

theorem polynomial_rings_le_lem_10 (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : 0 ≤ matrixLinearDef_20 γ e om i := by
  have h₁ := le_max_right ((IsCoreArithmeticIffPred82 γ om i + om i) / 2 - e) 0
  have h₂ := le_max_right ((om i + om (i + 1)) / 2 - e) 0
  simp only [matrixLinearDef_20, convexMeasureDef_308, convexMeasureDef_146]
  linarith

theorem core_arithmetic_le_lem_100 {γ γ' e : ℝ} (hγ : max γ 0 ≤ max γ' 0) {om matrix_linear_mem_lem_1432 : ℕ → ℝ} (h : ∀ j, om j ≤ matrix_linear_mem_lem_1432 j) (i : ℕ) :
    matrixLinearDef_20 γ e om i ≤ matrixLinearDef_20 γ' e matrix_linear_mem_lem_1432 i := by
  have hp : IsCoreArithmeticIffPred82 γ om i ≤ IsCoreArithmeticIffPred82 γ' matrix_linear_mem_lem_1432 i := by
    unfold IsCoreArithmeticIffPred82
    split_ifs
    · linarith [h 0]
    · exact h _
  have hx : convexMeasureDef_308 γ e om i ≤ convexMeasureDef_308 γ' e matrix_linear_mem_lem_1432 i := by
    unfold convexMeasureDef_308
    exact max_le_max (by linarith [h i]) le_rfl
  have hy : convexMeasureDef_146 e om i ≤ convexMeasureDef_146 e matrix_linear_mem_lem_1432 i := by
    unfold convexMeasureDef_146
    exact max_le_max (by linarith [h i, h (i + 1)]) le_rfl
  simp only [matrixLinearDef_20]
  linarith

theorem core_arithmetic_eq_lem_2344 {e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (i : ℕ) :
    IsCoreArithmeticIffPred82 (2 * e * (2 * B - 1)) (IsCoreArithmeticLePred44 e B) i = 2 * e * (max ((B : ℝ) - i) 0) ^ 2 := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [IsCoreArithmeticIffPred82, ↓reduceIte, IsCoreArithmeticLePred44, Nat.cast_zero, sub_zero]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1), max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ)),
      max_eq_left (by nlinarith : (0 : ℝ) ≤ 2 * e * (2 * B - 1))]
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [IsCoreArithmeticIffPred82, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, IsCoreArithmeticLePred44, Nat.cast_add, Nat.cast_one]
    rw [show (B : ℝ) - ((j : ℝ) + 1) = (B : ℝ) - 1 - j by ring]

theorem core_arithmetic_eq_lem_20212 {e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (i : ℕ) :
    matrixLinearDef_20 (2 * e * (2 * B - 1)) e (IsCoreArithmeticLePred44 e B) i = IsCoreArithmeticLePred44 e B i := by
  have hp := core_arithmetic_eq_lem_2344 he hB i
  simp only [matrixLinearDef_20, convexMeasureDef_308, convexMeasureDef_146]
  rw [hp]
  simp only [IsCoreArithmeticLePred44, Nat.cast_add, Nat.cast_one]
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rcases le_or_gt ((i : ℝ) + 2) B with h | h
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - i), max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1 - i),
      max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1 - (i + 1))]
    have hm : (1 : ℝ) ≤ (B : ℝ) - 1 - i := by linarith
    have hX : (2 * e * ((B : ℝ) - i) ^ 2 + 2 * e * ((B : ℝ) - 1 - i) ^ 2) / 2 - e =
        2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - i) := by ring
    have hY : (2 * e * ((B : ℝ) - 1 - i) ^ 2 + 2 * e * ((B : ℝ) - 1 - (i + 1)) ^ 2) / 2 - e =
        2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - 1 - i - 1) := by ring
    have h_step_hyp_61424 : 0 ≤ 2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - i) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two he) (by linarith)) (by linarith)
    have h_mem_hyp_2608 : 0 ≤ 2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - 1 - i - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two he) (by linarith)) (by linarith)
    rw [hX, hY, max_eq_left h_step_hyp_61424, max_eq_left h_mem_hyp_2608]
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

theorem core_arithmetic_le_lem_4644 {e : ℝ} (he : 0 ≤ e) (B i : ℕ) : 0 ≤ IsCoreArithmeticLePred44 e B i := by
  unfold IsCoreArithmeticLePred44
  positivity

theorem core_arithmetic_le_lem_2420 {γ e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (hγ : max γ 0 ≤ max (2 * e * (2 * B - 1)) 0)
    (N : ℕ) : ∀ i, 0 ≤ card_exists_lem_2 γ e N i ∧ card_exists_lem_2 γ e N i ≤ IsCoreArithmeticLePred44 e B i := by
  induction N with
  | zero => intro i; simp only [card_exists_lem_2, Function.iterate_zero, id, Pi.zero_apply]; exact ⟨le_rfl, core_arithmetic_le_lem_4644 he B i⟩
  | succ N ih =>
    intro i
    have h_step_hyp_57742 : card_exists_lem_2 γ e (N + 1) = matrixLinearDef_20 γ e (card_exists_lem_2 γ e N) := by
      simp only [card_exists_lem_2]
      exact Function.iterate_succ_apply' _ _ _
    rw [h_step_hyp_57742]
    refine ⟨polynomial_rings_le_lem_10 _ _ _ _, ?_⟩
    calc matrixLinearDef_20 γ e (card_exists_lem_2 γ e N) i ≤ matrixLinearDef_20 (2 * e * (2 * B - 1)) e (IsCoreArithmeticLePred44 e B) i :=
          core_arithmetic_le_lem_100 hγ (fun j => (ih j).2) i
      _ = IsCoreArithmeticLePred44 e B i := core_arithmetic_eq_lem_20212 he hB i

end CoreArithmeticNs224

theorem core_arithmetic_eq_zero_lem_116 {γ : ℝ} (hγ : γ ≤ 1) {B : ℕ} (hB : 1 ≤ B) (N : ℕ) {i : ℕ} (hi : B ≤ i) :
    card_exists_lem_2 γ (1 / (2 * B)) N i = 0 := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have he : (0 : ℝ) ≤ 1 / (2 * B) := by positivity
  have hg : 2 * (1 / (2 * (B : ℝ))) * (2 * B - 1) = 2 - 1 / B := by
    field_simp
  have hγ' : max γ 0 ≤ max (2 * (1 / (2 * (B : ℝ))) * (2 * B - 1)) 0 := by
    rw [hg]
    have : (1 : ℝ) / B ≤ 1 := by rw [div_le_one (by linarith)]; exact hB'
    exact max_le_max (by linarith) le_rfl
  obtain ⟨h0, h1⟩ := CoreArithmeticNs224.core_arithmetic_le_lem_2420 he hB hγ' N i
  have hz : CoreArithmeticNs224.IsCoreArithmeticLePred44 (1 / (2 * B)) B i = 0 := by
    have hi' : (B : ℝ) ≤ i := by exact_mod_cast hi
    simp only [CoreArithmeticNs224.IsCoreArithmeticLePred44]
    rw [max_eq_right (by linarith : (B : ℝ) - 1 - i ≤ 0)]
    ring
  linarith

end AnalyticZeroFree.CoreArithmeticNs3406
