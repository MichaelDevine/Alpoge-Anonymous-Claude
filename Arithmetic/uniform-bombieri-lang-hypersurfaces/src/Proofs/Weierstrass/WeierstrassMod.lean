import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.C.AuxNs3161

open WeierstrassCurve.Affine

variable {F K : Type*} [Field F] [Field K]
  {aux_sym_4170 : WeierstrassCurve.Affine F} {aux_sym_10278 : WeierstrassCurve.Affine K}

def auxDef_14061 (X : F → K) (Y : F → F → K)
    (aux_sym_1793 : ∀ x y, aux_sym_4170.Nonsingular x y → aux_sym_10278.Nonsingular (X x) (Y x y)) : aux_sym_4170.Point → aux_sym_10278.Point
  | .zero => 0
  | .some x y h => .some (X x) (Y x y) (aux_sym_1793 x y h)

theorem aux_eq_zero_lem_64 (X : F → K) (Y : F → F → K)
    (aux_sym_1793 : ∀ x y, aux_sym_4170.Nonsingular x y → aux_sym_10278.Nonsingular (X x) (Y x y)) :
    auxDef_14061 X Y aux_sym_1793 0 = 0 := rfl

theorem aux_eq_lem_2022 (X : F → K) (Y : F → F → K)
    (aux_sym_1793 : ∀ x y, aux_sym_4170.Nonsingular x y → aux_sym_10278.Nonsingular (X x) (Y x y)) (x y : F)
    (h : aux_sym_4170.Nonsingular x y) : auxDef_14061 X Y aux_sym_1793 (.some x y h) = .some (X x) (Y x y) (aux_sym_1793 x y h) := rfl

theorem aux_eq_lem_6024 [DecidableEq F] [DecidableEq K] (X : F → K) (Y : F → F → K) (L : F → K)
    (aux_sym_1793 : ∀ x y, aux_sym_4170.Nonsingular x y → aux_sym_10278.Nonsingular (X x) (Y x y))
    (hneg : ∀ x y, Y x (aux_sym_4170.negY x y) = aux_sym_10278.negY (X x) (Y x y))
    (h_step_51229 : Function.Injective X) (h_step_23966 : ∀ x, Function.Injective (Y x))
    (h_step_44231 : ∀ x1 aux_sym_9368 aux_sym_2778 y2, aux_sym_4170.Equation x1 aux_sym_2778 → aux_sym_4170.Equation aux_sym_9368 y2 →
      ¬(x1 = aux_sym_9368 ∧ aux_sym_2778 = aux_sym_4170.negY aux_sym_9368 y2) →
      aux_sym_10278.slope (X x1) (X aux_sym_9368) (Y x1 aux_sym_2778) (Y aux_sym_9368 y2) = L (aux_sym_4170.slope x1 aux_sym_9368 aux_sym_2778 y2))
    (h_step_32619 : ∀ x1 aux_sym_9368 l, X (aux_sym_4170.addX x1 aux_sym_9368 l) = aux_sym_10278.addX (X x1) (X aux_sym_9368) (L l))
    (h_step_48745 : ∀ x1 aux_sym_9368 aux_sym_2778 l,
      Y (aux_sym_4170.addX x1 aux_sym_9368 l) (aux_sym_4170.addY x1 aux_sym_9368 aux_sym_2778 l) = aux_sym_10278.addY (X x1) (X aux_sym_9368) (Y x1 aux_sym_2778) (L l))
    (P Q : aux_sym_4170.Point) : auxDef_14061 X Y aux_sym_1793 (P + Q) = auxDef_14061 X Y aux_sym_1793 P + auxDef_14061 X Y aux_sym_1793 Q := by
  rcases P with _ | ⟨x1, aux_sym_2778, h1⟩ <;> rcases Q with _ | ⟨aux_sym_9368, y2, h2⟩
  · rfl
  · rfl
  · rfl
  · by_cases hxy : x1 = aux_sym_9368 ∧ aux_sym_2778 = aux_sym_4170.negY aux_sym_9368 y2
    · rw [Point.add_of_Y_eq hxy.1 hxy.2, aux_eq_lem_2022, aux_eq_lem_2022,
        Point.add_of_Y_eq (congrArg X hxy.1) (by rw [hxy.2, hxy.1, hneg])]
      rfl
    · have hxy' : ¬(X x1 = X aux_sym_9368 ∧ Y x1 aux_sym_2778 = aux_sym_10278.negY (X aux_sym_9368) (Y aux_sym_9368 y2)) := by
        rintro ⟨hx, hy⟩
        have hx' := h_step_51229 hx
        subst hx'
        exact hxy ⟨rfl, h_step_23966 x1 (by rw [hy, hneg])⟩
      rw [Point.add_some hxy, aux_eq_lem_2022, aux_eq_lem_2022, aux_eq_lem_2022, Point.add_some hxy']
      simp only [Point.some.injEq]
      rw [h_step_44231 x1 aux_sym_9368 aux_sym_2778 y2 h1.1 h2.1 hxy, h_step_32619, h_step_48745]
      exact ⟨rfl, rfl⟩

theorem aux_injective_lem_53 (X : F → K) (Y : F → F → K)
    (aux_sym_1793 : ∀ x y, aux_sym_4170.Nonsingular x y → aux_sym_10278.Nonsingular (X x) (Y x y))
    (h_step_51229 : Function.Injective X) (h_step_23966 : ∀ x, Function.Injective (Y x)) :
    Function.Injective (auxDef_14061 X Y aux_sym_1793) := by
  rintro (_ | ⟨x1, aux_sym_2778, h1⟩) (_ | ⟨aux_sym_9368, y2, h2⟩) h
  · rfl
  · exact absurd h.symm (Point.some_ne_zero _)
  · exact absurd h (Point.some_ne_zero _)
  · simp only [aux_eq_lem_2022, Point.some.injEq] at h
    have hx := h_step_51229 h.1
    subst hx
    have hy := h_step_23966 x1 h.2
    subst hy
    rfl

end aux_sym_8266.C.AuxNs3161
