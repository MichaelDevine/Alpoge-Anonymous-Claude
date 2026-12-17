module
public import Proofs.General.AuxLemmas1433
public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs38

open aux_sym_9833.AuxNs5789

theorem aux_le_lem_109 {γ γ' e : ℝ} {om aux_sym_5885 : ℕ → ℝ} (hγ : γ ≤ γ') (hom : om ≤ aux_sym_5885) :
    aux_sym_153 γ e om ≤ aux_sym_153 γ' e aux_sym_5885 := by
  intro i
  have hp : aux_sym_8356 γ om i ≤ aux_sym_8356 γ' aux_sym_5885 i := by
    unfold aux_sym_8356
    split_ifs
    · exact add_le_add (hom 0) (max_le_max hγ le_rfl)
    · exact hom _
  have hx : auxDef_4841 γ e om i ≤ auxDef_4841 γ' e aux_sym_5885 i := by
    unfold auxDef_4841
    exact max_le_max (by linarith [hom i]) le_rfl
  have hy : auxDef_2225 e om i ≤ auxDef_2225 e aux_sym_5885 i := by
    unfold auxDef_2225
    exact max_le_max (by linarith [hom i, hom (i + 1)]) le_rfl
  show (auxDef_4841 γ e om i + auxDef_2225 e om i) / 2 ≤ (auxDef_4841 γ' e aux_sym_5885 i + auxDef_2225 e aux_sym_5885 i) / 2
  linarith

theorem aux_le_lem_103 (γ e : ℝ) (om : ℕ → ℝ) : 0 ≤ aux_sym_153 γ e om := by
  intro i
  have h1 : 0 ≤ auxDef_4841 γ e om i := by unfold auxDef_4841; exact le_max_right _ _
  have h2 : 0 ≤ auxDef_2225 e om i := by unfold auxDef_2225; exact le_max_right _ _
  show 0 ≤ (auxDef_4841 γ e om i + auxDef_2225 e om i) / 2
  linarith

theorem aux_eq_lem_16163 (γ e : ℝ) (om : ℕ → ℝ) : aux_sym_153 (max γ 0) e om = aux_sym_153 γ e om := by
  have h : ∀ i, aux_sym_8356 (max γ 0) om i = aux_sym_8356 γ om i := by
    intro i
    unfold aux_sym_8356
    rw [max_eq_left (le_max_right γ 0)]
  funext i
  simp only [aux_sym_153, auxDef_4841, h]

theorem aux_eq_lem_6660 {τ : ℝ} (hτ : 0 < τ) (γ e : ℝ) (om : ℕ → ℝ) :
    aux_sym_153 (τ * γ) (τ * e) (τ • om) = τ • aux_sym_153 γ e om := by
  funext i
  have hm : ∀ x : ℝ, max (τ * x) 0 = τ * max x 0 := fun x => by
    rw [mul_max_of_nonneg _ _ hτ.le, mul_zero]
  have hp : aux_sym_8356 (τ * γ) (τ • om) i = τ * aux_sym_8356 γ om i := by
    unfold aux_sym_8356
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, hm, mul_add]
    · simp only [Pi.smul_apply, smul_eq_mul]
  have hx : auxDef_4841 (τ * γ) (τ * e) (τ • om) i = τ * auxDef_4841 γ e om i := by
    unfold auxDef_4841
    rw [hp, ← hm]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hy : auxDef_2225 (τ * e) (τ • om) i = τ * auxDef_2225 e om i := by
    unfold auxDef_2225
    rw [← hm]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [aux_sym_153, Pi.smul_apply, smul_eq_mul, hx, hy]
  ring

theorem aux_le_lem_6820 {γ e : ℝ} {om : ℕ → ℝ} (h : ∀ i, 0 ≤ om i - om (i + 1) ∧ om i - om (i + 1) ≤ max γ 0)
    (i : ℕ) : 0 ≤ aux_sym_153 γ e om i - aux_sym_153 γ e om (i + 1) ∧
      aux_sym_153 γ e om i - aux_sym_153 γ e om (i + 1) ≤ max γ 0 := by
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
  have h_step_22851 : ∀ j, aux_sym_8356 γ om (j + 1) = om j := by
    intro j
    simp [aux_sym_8356]
  have hY : ∀ j, auxDef_2225 e om j = auxDef_4841 γ e om (j + 1) := by
    intro j
    simp only [auxDef_2225, auxDef_4841, h_step_22851]
  have h_step_7003 : ∀ j, aux_sym_153 γ e om j = (auxDef_4841 γ e om j + auxDef_4841 γ e om (j + 1)) / 2 := by
    intro j
    simp only [aux_sym_153, hY]
  have hs : 0 ≤ (aux_sym_8356 γ om i + om i) - (aux_sym_8356 γ om (i + 2) + om (i + 2)) ∧
      (aux_sym_8356 γ om i + om i) - (aux_sym_8356 γ om (i + 2) + om (i + 2)) ≤ 4 * max γ 0 := by
    have p2 : aux_sym_8356 γ om (i + 2) = om (i + 1) := h_step_22851 (i + 1)
    have a : 0 ≤ om i - om (i + 1) ∧ om i - om (i + 1) ≤ max γ 0 := h i
    have b : 0 ≤ om (i + 1) - om (i + 2) ∧ om (i + 1) - om (i + 2) ≤ max γ 0 := h (i + 1)
    rw [p2]
    cases i with
    | zero =>
      have p0 : aux_sym_8356 γ om 0 = om 0 + max γ 0 := by simp [aux_sym_8356]
      rw [p0]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    | succ k =>
      have p1 : aux_sym_8356 γ om (k + 1) = om k := h_step_22851 k
      have c : 0 ≤ om k - om (k + 1) ∧ om k - om (k + 1) ≤ max γ 0 := h k
      rw [p1]
      constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  obtain ⟨hs1, aux_sym_4074⟩ := hs
  have aux_sym_2730 : 0 ≤ auxDef_4841 γ e om i - auxDef_4841 γ e om (i + 2) ∧
      auxDef_4841 γ e om i - auxDef_4841 γ e om (i + 2) ≤
        ((aux_sym_8356 γ om i + om i) - (aux_sym_8356 γ om (i + 2) + om (i + 2))) / 2 := by
    have := key ((aux_sym_8356 γ om (i + 2) + om (i + 2)) / 2) ((aux_sym_8356 γ om i + om i) / 2) (by linarith)
    simp only [auxDef_4841]
    constructor <;> linarith [this.1, this.2]
  have t1 := h_step_7003 i
  have t2 : aux_sym_153 γ e om (i + 1) = (auxDef_4841 γ e om (i + 1) + auxDef_4841 γ e om (i + 2)) / 2 := h_step_7003 (i + 1)
  rw [t1, t2]
  constructor <;> linarith [aux_sym_2730.1, aux_sym_2730.2]

end aux_sym_9833.AuxNs38
