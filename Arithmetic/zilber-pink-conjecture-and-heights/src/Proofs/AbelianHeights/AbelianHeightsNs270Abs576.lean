import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.C.AbelianHeightsNs270

open WeierstrassCurve.Affine

variable {F K : Type*} [Field F] [Field K]
  {CoreArithmeticNs1616 : WeierstrassCurve.Affine F} {CoreArithmeticNs3740 : WeierstrassCurve.Affine K}

def absDef_576 (X : F → K) (Y : F → F → K)
    (deriv_norm_integral_le_lem : ∀ x y, CoreArithmeticNs1616.Nonsingular x y → CoreArithmeticNs3740.Nonsingular (X x) (Y x y)) : CoreArithmeticNs1616.Point → CoreArithmeticNs3740.Point
  | .zero => 0
  | .some x y h => .some (X x) (Y x y) (deriv_norm_integral_le_lem x y h)

theorem abelian_heights_eq_zero_lem_4 (X : F → K) (Y : F → F → K)
    (deriv_norm_integral_le_lem : ∀ x y, CoreArithmeticNs1616.Nonsingular x y → CoreArithmeticNs3740.Nonsingular (X x) (Y x y)) :
    absDef_576 X Y deriv_norm_integral_le_lem 0 = 0 := rfl

theorem abelian_heights_eq_lem_354 (X : F → K) (Y : F → F → K)
    (deriv_norm_integral_le_lem : ∀ x y, CoreArithmeticNs1616.Nonsingular x y → CoreArithmeticNs3740.Nonsingular (X x) (Y x y)) (x y : F)
    (h : CoreArithmeticNs1616.Nonsingular x y) : absDef_576 X Y deriv_norm_integral_le_lem (.some x y h) = .some (X x) (Y x y) (deriv_norm_integral_le_lem x y h) := rfl

theorem abelian_heights_prop_of_inj_lem_6 [DecidableEq F] [DecidableEq K] (X : F → K) (Y : F → F → K) (L : F → K)
    (deriv_norm_integral_le_lem : ∀ x y, CoreArithmeticNs1616.Nonsingular x y → CoreArithmeticNs3740.Nonsingular (X x) (Y x y))
    (hneg : ∀ x y, Y x (CoreArithmeticNs1616.negY x y) = CoreArithmeticNs3740.negY (X x) (Y x y))
    (h_inj_hyp_320 : Function.Injective X) (h_inj_hyp_142 : ∀ x, Function.Injective (Y x))
    (h_step_hyp_49996 : ∀ x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_1694 y2, CoreArithmeticNs1616.Equation x1 core_arithmetic_le_lem_1694 → CoreArithmeticNs1616.Equation core_arithmetic_le_lem_5742 y2 →
      ¬(x1 = core_arithmetic_le_lem_5742 ∧ core_arithmetic_le_lem_1694 = CoreArithmeticNs1616.negY core_arithmetic_le_lem_5742 y2) →
      CoreArithmeticNs3740.slope (X x1) (X core_arithmetic_le_lem_5742) (Y x1 core_arithmetic_le_lem_1694) (Y core_arithmetic_le_lem_5742 y2) = L (CoreArithmeticNs1616.slope x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_1694 y2))
    (h_step_hyp_36946 : ∀ x1 core_arithmetic_le_lem_5742 l, X (CoreArithmeticNs1616.addX x1 core_arithmetic_le_lem_5742 l) = CoreArithmeticNs3740.addX (X x1) (X core_arithmetic_le_lem_5742) (L l))
    (h_step_hyp_55062 : ∀ x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_1694 l,
      Y (CoreArithmeticNs1616.addX x1 core_arithmetic_le_lem_5742 l) (CoreArithmeticNs1616.addY x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_1694 l) = CoreArithmeticNs3740.addY (X x1) (X core_arithmetic_le_lem_5742) (Y x1 core_arithmetic_le_lem_1694) (L l))
    (P Q : CoreArithmeticNs1616.Point) : absDef_576 X Y deriv_norm_integral_le_lem (P + Q) = absDef_576 X Y deriv_norm_integral_le_lem P + absDef_576 X Y deriv_norm_integral_le_lem Q := by
  rcases P with _ | ⟨x1, core_arithmetic_le_lem_1694, h1⟩ <;> rcases Q with _ | ⟨core_arithmetic_le_lem_5742, y2, h2⟩
  · rfl
  · rfl
  · rfl
  · by_cases hxy : x1 = core_arithmetic_le_lem_5742 ∧ core_arithmetic_le_lem_1694 = CoreArithmeticNs1616.negY core_arithmetic_le_lem_5742 y2
    · rw [Point.add_of_Y_eq hxy.1 hxy.2, abelian_heights_eq_lem_354, abelian_heights_eq_lem_354,
        Point.add_of_Y_eq (congrArg X hxy.1) (by rw [hxy.2, hxy.1, hneg])]
      rfl
    · have hxy' : ¬(X x1 = X core_arithmetic_le_lem_5742 ∧ Y x1 core_arithmetic_le_lem_1694 = CoreArithmeticNs3740.negY (X core_arithmetic_le_lem_5742) (Y core_arithmetic_le_lem_5742 y2)) := by
        rintro ⟨hx, hy⟩
        have hx' := h_inj_hyp_320 hx
        subst hx'
        exact hxy ⟨rfl, h_inj_hyp_142 x1 (by rw [hy, hneg])⟩
      rw [Point.add_some hxy, abelian_heights_eq_lem_354, abelian_heights_eq_lem_354, abelian_heights_eq_lem_354, Point.add_some hxy']
      simp only [Point.some.injEq]
      rw [h_step_hyp_49996 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_1694 y2 h1.1 h2.1 hxy, h_step_hyp_36946, h_step_hyp_55062]
      exact ⟨rfl, rfl⟩

theorem inj_prop_lem_18 (X : F → K) (Y : F → F → K)
    (deriv_norm_integral_le_lem : ∀ x y, CoreArithmeticNs1616.Nonsingular x y → CoreArithmeticNs3740.Nonsingular (X x) (Y x y))
    (h_inj_hyp_320 : Function.Injective X) (h_inj_hyp_142 : ∀ x, Function.Injective (Y x)) :
    Function.Injective (absDef_576 X Y deriv_norm_integral_le_lem) := by
  rintro (_ | ⟨x1, core_arithmetic_le_lem_1694, h1⟩) (_ | ⟨core_arithmetic_le_lem_5742, y2, h2⟩) h
  · rfl
  · exact absurd h.symm (Point.some_ne_zero _)
  · exact absurd h (Point.some_ne_zero _)
  · simp only [abelian_heights_eq_lem_354, Point.some.injEq] at h
    have hx := h_inj_hyp_320 h.1
    subst hx
    have hy := h_inj_hyp_142 x1 h.2
    subst hy
    rfl

end AbelianHeightsNs446.C.AbelianHeightsNs270
