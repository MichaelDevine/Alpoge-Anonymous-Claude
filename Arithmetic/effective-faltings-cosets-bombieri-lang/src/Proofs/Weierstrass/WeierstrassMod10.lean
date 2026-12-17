module

public import Proofs.Weierstrass.WeierstrassFilterLog

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F)

private def auxDef_1997 (x : F) : F :=
  ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r)

private def auxDef_7176 (x y : F) : F :=
  ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y - C.s * (x - C.r) - C.t)

private lemma aux_lem_10492 (x y : F) :
    (C • W).toAffine.polynomial.evalEval (auxDef_1997 C x) (auxDef_7176 C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * W.toAffine.polynomial.evalEval x y := by
  rw [Affine.evalEval_polynomial, Affine.evalEval_polynomial]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, auxDef_1997, auxDef_7176]
  ring

private lemma aux_lem_7536 (x y : F) :
    (C • W).toAffine.polynomialX.evalEval (auxDef_1997 C x) (auxDef_7176 C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 4 * (W.toAffine.polynomialX.evalEval x y +
        C.s * W.toAffine.polynomialY.evalEval x y) := by
  rw [Affine.evalEval_polynomialX, Affine.evalEval_polynomialX, Affine.evalEval_polynomialY]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₄,
    auxDef_1997, auxDef_7176]
  ring

private lemma aux_lem_9162 (x y : F) :
    (C • W).toAffine.polynomialY.evalEval (auxDef_1997 C x) (auxDef_7176 C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 3 * W.toAffine.polynomialY.evalEval x y := by
  rw [Affine.evalEval_polynomialY, Affine.evalEval_polynomialY]
  simp only [variableChange_a₁, variableChange_a₃, auxDef_1997, auxDef_7176]
  ring

private lemma aux_iff_lem_1264 (x y : F) :
    (C • W).toAffine.Equation (auxDef_1997 C x) (auxDef_7176 C x y) ↔
      W.toAffine.Equation x y := by
  rw [Affine.Equation, Affine.Equation, aux_lem_10492, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (Units.ne_zero _))]

private lemma aux_iff_lem_668 (x y : F) :
    (C • W).toAffine.Nonsingular (auxDef_1997 C x) (auxDef_7176 C x y) ↔
      W.toAffine.Nonsingular x y := by
  have aux_sym_6589 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rw [Affine.Nonsingular, Affine.Nonsingular, aux_iff_lem_1264,
    aux_lem_7536, aux_lem_9162]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hc
    rcases h with h | h <;> apply h <;> simp [hc.1, hc.2]
  · by_cases hY : W.toAffine.polynomialY.evalEval x y = 0
    · left
      rw [hY, mul_zero, add_zero]
      exact mul_ne_zero (pow_ne_zero _ aux_sym_6589) (h.resolve_right (not_not.mpr hY))
    · exact Or.inr (mul_ne_zero (pow_ne_zero _ aux_sym_6589) hY)

private lemma aux_sym_6493 {x₁ x₂ : F}
    (h : auxDef_1997 C x₁ = auxDef_1997 C x₂) : x₁ = x₂ := by
  have := mul_left_cancel₀ (pow_ne_zero 2 (Units.ne_zero C.u⁻¹)) h
  linear_combination this

private lemma aux_sym_10628 {x y₁ y₂ : F}
    (h : auxDef_7176 C x y₁ = auxDef_7176 C x y₂) : y₁ = y₂ := by
  have := mul_left_cancel₀ (pow_ne_zero 3 (Units.ne_zero C.u⁻¹)) h
  linear_combination this

private lemma aux_lem_29644 (x y : F) :
    (C • W).toAffine.negY (auxDef_1997 C x) (auxDef_7176 C x y) =
      auxDef_7176 C x (W.toAffine.negY x y) := by
  simp only [Affine.negY, variableChange_a₁, variableChange_a₃, auxDef_1997, auxDef_7176]
  ring

private lemma aux_lem_16603 [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope (auxDef_1997 C x₁) (auxDef_1997 C x₂)
        (auxDef_7176 C x₁ y₁) (auxDef_7176 C x₂ y₂) =
      ((C.u⁻¹ : Fˣ) : F) * (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) := by
  have aux_sym_6589 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun hy ↦ hxy ⟨hx, hy⟩
    obtain rfl := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx
    have hy' : auxDef_7176 C x₁ y₁ ≠
        (C • W).toAffine.negY (auxDef_1997 C x₁) (auxDef_7176 C x₁ y₁) := by
      rw [aux_lem_29644]
      exact fun h ↦ hy (aux_sym_10628 C h)
    have hd : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy, aux_lem_29644]
    have hden : auxDef_7176 C x₁ y₁ - auxDef_7176 C x₁ (W.toAffine.negY x₁ y₁) =
        ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - W.toAffine.negY x₁ y₁) := by
      simp only [auxDef_7176]
      ring
    have hnum : 3 * auxDef_1997 C x₁ ^ 2 + 2 * (C • W).toAffine.a₂ * auxDef_1997 C x₁ +
        (C • W).toAffine.a₄ - (C • W).toAffine.a₁ * auxDef_7176 C x₁ y₁ =
        ((C.u⁻¹ : Fˣ) : F) ^ 4 * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ -
          C.s * (y₁ - W.toAffine.negY x₁ y₁)) := by
      simp only [Affine.negY, variableChange_a₁, variableChange_a₂, variableChange_a₄,
        auxDef_1997, auxDef_7176]
      ring
    rw [hden, hnum]
    field_simp
  · have hx' : auxDef_1997 C x₁ ≠ auxDef_1997 C x₂ :=
      fun h ↦ hx (aux_sym_6493 C h)
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hden : auxDef_1997 C x₁ - auxDef_1997 C x₂ =
        ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x₁ - x₂) := by
      simp only [auxDef_1997]
      ring
    have hnum : auxDef_7176 C x₁ y₁ - auxDef_7176 C x₂ y₂ =
        ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - y₂ - C.s * (x₁ - x₂)) := by
      simp only [auxDef_7176]
      ring
    rw [hden, hnum]
    field_simp

private lemma aux_lem_20945 (x₁ x₂ ℓ : F) :
    (C • W).toAffine.addX (auxDef_1997 C x₁) (auxDef_1997 C x₂)
        (((C.u⁻¹ : Fˣ) : F) * (ℓ - C.s)) =
      auxDef_1997 C (W.toAffine.addX x₁ x₂ ℓ) := by
  simp only [Affine.addX, variableChange_a₁, variableChange_a₂, auxDef_1997]
  ring

private lemma aux_lem_30416 (x₁ x₂ y₁ ℓ : F) :
    (C • W).toAffine.addY (auxDef_1997 C x₁) (auxDef_1997 C x₂)
        (auxDef_7176 C x₁ y₁) (((C.u⁻¹ : Fˣ) : F) * (ℓ - C.s)) =
      auxDef_7176 C (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, variableChange_a₁,
    variableChange_a₂, variableChange_a₃, auxDef_1997, auxDef_7176]
  ring

private def auxDef_1157 : W.toAffine.Point → (C • W).toAffine.Point
  | .zero => .zero
  | .some x y h => .some _ _ ((aux_iff_lem_668 W C x y).mpr h)

private lemma aux_eq_lem_13772 [DecidableEq F] (P Q : W.toAffine.Point) :
    auxDef_1157 W C (P + Q) = auxDef_1157 W C P + auxDef_1157 W C Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · show auxDef_1157 W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    refine (Affine.Point.add_of_Y_eq (congrArg (auxDef_1997 C) hxy.1) ?_).symm
    rw [aux_lem_29644, hxy.2, hxy.1]
  · have hxy' : ¬(auxDef_1997 C x₁ = auxDef_1997 C x₂ ∧ auxDef_7176 C x₁ y₁ =
        (C • W).toAffine.negY (auxDef_1997 C x₂) (auxDef_7176 C x₂ y₂)) := by
      rintro ⟨hx, hy⟩
      obtain rfl := aux_sym_6493 C hx
      rw [aux_lem_29644] at hy
      exact hxy ⟨rfl, aux_sym_10628 C hy⟩
    show auxDef_1157 W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
    show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq, aux_lem_16603 W C h₁.1 h₂.1 hxy, aux_lem_20945,
      aux_lem_30416]
    exact ⟨rfl, rfl⟩

private def auxDef_11002 [DecidableEq F] :
    W.toAffine.Point →+ (C • W).toAffine.Point where
  toFun := auxDef_1157 W C
  map_zero' := rfl
  map_add' := aux_eq_lem_13772 W C

private lemma aux_injective_lem_352 :
    Function.Injective (auxDef_1157 W C) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · exact absurd h.symm (Affine.Point.some_ne_zero _)
  · exact absurd h (Affine.Point.some_ne_zero _)
  · have h' : Affine.Point.some _ _ _ = Affine.Point.some _ _ _ := h
    rw [Affine.Point.some.injEq] at h'
    obtain rfl := aux_sym_6493 C h'.1
    obtain rfl := aux_sym_10628 C h'.2
    rfl

private lemma aux_surjective_lem_40 :
    Function.Surjective (auxDef_1157 W C) := by
  rintro (_ | ⟨x', y', h'⟩)
  · exact ⟨.zero, rfl⟩
  have hvu : ((C.u⁻¹ : Fˣ) : F) * C.u = 1 := Units.inv_mul C.u
  have hX : auxDef_1997 C ((C.u : F) ^ 2 * x' + C.r) = x' := by
    simp only [auxDef_1997]
    linear_combination (((C.u⁻¹ : Fˣ) : F) * C.u + 1) * x' * hvu
  have hY : auxDef_7176 C ((C.u : F) ^ 2 * x' + C.r)
      ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) = y' := by
    simp only [auxDef_7176]
    linear_combination (((C.u⁻¹ : Fˣ) : F) ^ 2 * (C.u : F) ^ 2 +
      ((C.u⁻¹ : Fˣ) : F) * C.u + 1) * y' * hvu
  refine ⟨.some _ _ ((aux_iff_lem_668 W C _ _).mp (by rw [hX, hY]; exact h')), ?_⟩
  show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  exact ⟨hX, hY⟩

theorem aux_lem_4849 : weierstrassDef_46 := by
  intro W C
  refine ⟨AddEquiv.ofBijective (auxDef_11002 W C)
    ⟨aux_injective_lem_352 W C, aux_surjective_lem_40 W C⟩,
    ((C.u⁻¹ : ℚˣ) : ℚ) ^ 2, -(((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * C.r),
    pow_ne_zero _ (Units.ne_zero _), fun x y h ↦ ?_⟩
  have hx : auxDef_1997 C x =
      ((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * x + -(((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * C.r) := by
    simp only [auxDef_1997]
    ring
  refine ⟨auxDef_7176 C x y, hx ▸ (aux_iff_lem_668 W C x y).mpr h, ?_⟩
  show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  exact ⟨hx, rfl⟩

end AuxNs3019
