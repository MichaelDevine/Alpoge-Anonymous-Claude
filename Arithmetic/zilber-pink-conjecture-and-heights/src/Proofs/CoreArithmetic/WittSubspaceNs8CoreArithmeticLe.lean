module
public import Proofs.CoreArithmetic.CoreArithmeticNs3406CoreArithmeticIff
public import Mathlib

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.WittSubspaceNs8

open AnalyticZeroFree.CoreArithmeticNs3406

theorem core_arithmetic_le_lem_100 {γ γ' e : ℝ} {om matrix_linear_mem_lem_1432 : ℕ → ℝ} (hγ : γ ≤ γ') (hom : om ≤ matrix_linear_mem_lem_1432) :
    matrixLinearDef_20 γ e om ≤ matrixLinearDef_20 γ' e matrix_linear_mem_lem_1432 := by
  intro i
  have hp : IsCoreArithmeticIffPred82 γ om i ≤ IsCoreArithmeticIffPred82 γ' matrix_linear_mem_lem_1432 i := by
    unfold IsCoreArithmeticIffPred82
    split_ifs
    · exact add_le_add (hom 0) (max_le_max hγ le_rfl)
    · exact hom _
  have hx : convexMeasureDef_308 γ e om i ≤ convexMeasureDef_308 γ' e matrix_linear_mem_lem_1432 i := by
    unfold convexMeasureDef_308
    exact max_le_max (by linarith [hom i]) le_rfl
  have hy : convexMeasureDef_146 e om i ≤ convexMeasureDef_146 e matrix_linear_mem_lem_1432 i := by
    unfold convexMeasureDef_146
    exact max_le_max (by linarith [hom i, hom (i + 1)]) le_rfl
  show (convexMeasureDef_308 γ e om i + convexMeasureDef_146 e om i) / 2 ≤ (convexMeasureDef_308 γ' e matrix_linear_mem_lem_1432 i + convexMeasureDef_146 e matrix_linear_mem_lem_1432 i) / 2
  linarith

theorem polynomial_rings_le_lem_10 (γ e : ℝ) (om : ℕ → ℝ) : 0 ≤ matrixLinearDef_20 γ e om := by
  intro i
  have h1 : 0 ≤ convexMeasureDef_308 γ e om i := by unfold convexMeasureDef_308; exact le_max_right _ _
  have h2 : 0 ≤ convexMeasureDef_146 e om i := by unfold convexMeasureDef_146; exact le_max_right _ _
  show 0 ≤ (convexMeasureDef_308 γ e om i + convexMeasureDef_146 e om i) / 2
  linarith

theorem core_arithmetic_eq_lem_25066 (γ e : ℝ) (om : ℕ → ℝ) : matrixLinearDef_20 (max γ 0) e om = matrixLinearDef_20 γ e om := by
  have h : ∀ i, IsCoreArithmeticIffPred82 (max γ 0) om i = IsCoreArithmeticIffPred82 γ om i := by
    intro i
    unfold IsCoreArithmeticIffPred82
    rw [max_eq_left (le_max_right γ 0)]
  funext i
  simp only [matrixLinearDef_20, convexMeasureDef_308, h]

theorem core_arithmetic_eq_lem_10344 {τ : ℝ} (hτ : 0 < τ) (γ e : ℝ) (om : ℕ → ℝ) :
    matrixLinearDef_20 (τ * γ) (τ * e) (τ • om) = τ • matrixLinearDef_20 γ e om := by
  funext i
  have hm : ∀ x : ℝ, max (τ * x) 0 = τ * max x 0 := fun x => by
    rw [mul_max_of_nonneg _ _ hτ.le, mul_zero]
  have hp : IsCoreArithmeticIffPred82 (τ * γ) (τ • om) i = τ * IsCoreArithmeticIffPred82 γ om i := by
    unfold IsCoreArithmeticIffPred82
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, hm, mul_add]
    · simp only [Pi.smul_apply, smul_eq_mul]
  have hx : convexMeasureDef_308 (τ * γ) (τ * e) (τ • om) i = τ * convexMeasureDef_308 γ e om i := by
    unfold convexMeasureDef_308
    rw [hp, ← hm]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hy : convexMeasureDef_146 (τ * e) (τ • om) i = τ * convexMeasureDef_146 e om i := by
    unfold convexMeasureDef_146
    rw [← hm]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [matrixLinearDef_20, Pi.smul_apply, smul_eq_mul, hx, hy]
  ring

theorem core_arithmetic_le_lem_4422 {γ e : ℝ} {om : ℕ → ℝ} (h : ∀ i, 0 ≤ om i - om (i + 1) ∧ om i - om (i + 1) ≤ max γ 0)
    (i : ℕ) : 0 ≤ matrixLinearDef_20 γ e om i - matrixLinearDef_20 γ e om (i + 1) ∧
      matrixLinearDef_20 γ e om i - matrixLinearDef_20 γ e om (i + 1) ≤ max γ 0 := by
  have key : ∀ x y : ℝ, x ≤ y →
      0 ≤ max (y - e) 0 - max (x - e) 0 ∧ max (y - e) 0 - max (x - e) 0 ≤ y - x := by
    intro x y hxy
    constructor
    · have : max (x - e) 0 ≤ max (y - e) 0 := max_le_max (by linarith) le_rfl
      linarith
    · have h3 : max (y - e) 0 ≤ max (x - e) 0 + (y - x) := by
        apply max_le
        · have := le_max_left (x - e) 0
          linarith
        · have := le_max_right (x - e) 0
          linarith
      linarith
  have h_le_hyp_6356 : ∀ j, IsCoreArithmeticIffPred82 γ om (j + 1) = om j := by
    intro j
    simp [IsCoreArithmeticIffPred82]
  have hY : ∀ j, convexMeasureDef_146 e om j = convexMeasureDef_308 γ e om (j + 1) := by
    intro j
    simp only [convexMeasureDef_146, convexMeasureDef_308, h_le_hyp_6356]
  have h_step_hyp_7972 : ∀ j, matrixLinearDef_20 γ e om j = (convexMeasureDef_308 γ e om j + convexMeasureDef_308 γ e om (j + 1)) / 2 := by
    intro j
    simp only [matrixLinearDef_20, hY]
  have hs : 0 ≤ (IsCoreArithmeticIffPred82 γ om i + om i) - (IsCoreArithmeticIffPred82 γ om (i + 2) + om (i + 2)) ∧
      (IsCoreArithmeticIffPred82 γ om i + om i) - (IsCoreArithmeticIffPred82 γ om (i + 2) + om (i + 2)) ≤ 4 * max γ 0 := by
    have p2 : IsCoreArithmeticIffPred82 γ om (i + 2) = om (i + 1) := h_le_hyp_6356 (i + 1)
    have a : 0 ≤ om i - om (i + 1) ∧ om i - om (i + 1) ≤ max γ 0 := h i
    have b : 0 ≤ om (i + 1) - om (i + 2) ∧ om (i + 1) - om (i + 2) ≤ max γ 0 := h (i + 1)
    rw [p2]
    cases i with
    | zero =>
      have p0 : IsCoreArithmeticIffPred82 γ om 0 = om 0 + max γ 0 := by simp [IsCoreArithmeticIffPred82]
      rw [p0]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    | succ k =>
      have p1 : IsCoreArithmeticIffPred82 γ om (k + 1) = om k := h_le_hyp_6356 k
      have c : 0 ≤ om k - om (k + 1) ∧ om k - om (k + 1) ≤ max γ 0 := h k
      rw [p1]
      constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  obtain ⟨hs1, det_eq_lem_132⟩ := hs
  have IsCoreArithmeticLePred110 : 0 ≤ convexMeasureDef_308 γ e om i - convexMeasureDef_308 γ e om (i + 2) ∧
      convexMeasureDef_308 γ e om i - convexMeasureDef_308 γ e om (i + 2) ≤
        ((IsCoreArithmeticIffPred82 γ om i + om i) - (IsCoreArithmeticIffPred82 γ om (i + 2) + om (i + 2))) / 2 := by
    have := key ((IsCoreArithmeticIffPred82 γ om (i + 2) + om (i + 2)) / 2) ((IsCoreArithmeticIffPred82 γ om i + om i) / 2) (by linarith)
    simp only [convexMeasureDef_308]
    constructor <;> linarith [this.1, this.2]
  have t1 := h_step_hyp_7972 i
  have t2 : matrixLinearDef_20 γ e om (i + 1) = (convexMeasureDef_308 γ e om (i + 1) + convexMeasureDef_308 γ e om (i + 2)) / 2 := h_step_hyp_7972 (i + 1)
  rw [t1, t2]
  constructor <;> linarith [IsCoreArithmeticLePred110.1, IsCoreArithmeticLePred110.2]

end AnalyticZeroFree.WittSubspaceNs8
