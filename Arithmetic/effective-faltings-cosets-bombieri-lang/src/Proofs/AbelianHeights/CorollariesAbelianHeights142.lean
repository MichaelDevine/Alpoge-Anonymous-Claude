module

public import Proofs.AbelianHeights.CorollariesAbelianHeights656

@[expose] public section

namespace Corollaries

open WeierstrassCurve

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F)

private def abelianHeightsDef_142 (x : F) : F :=
  ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r)

private def abelianHeightsDef_454 (x y : F) : F :=
  ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y - C.s * (x - C.r) - C.t)

private lemma abelian_heights_eq_lem_1030 (x y : F) :
    (C • W).toAffine.polynomial.evalEval (abelianHeightsDef_142 C x) (abelianHeightsDef_454 C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * W.toAffine.polynomial.evalEval x y := by
  rw [Affine.evalEval_polynomial, Affine.evalEval_polynomial]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, abelianHeightsDef_142, abelianHeightsDef_454]
  ring

private lemma abelian_heights_eq_lem_738 (x y : F) :
    (C • W).toAffine.polynomialX.evalEval (abelianHeightsDef_142 C x) (abelianHeightsDef_454 C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 4 * (W.toAffine.polynomialX.evalEval x y +
        C.s * W.toAffine.polynomialY.evalEval x y) := by
  rw [Affine.evalEval_polynomialX, Affine.evalEval_polynomialX, Affine.evalEval_polynomialY]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₄,
    abelianHeightsDef_142, abelianHeightsDef_454]
  ring

private lemma abelian_heights_eq_lem_910 (x y : F) :
    (C • W).toAffine.polynomialY.evalEval (abelianHeightsDef_142 C x) (abelianHeightsDef_454 C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 3 * W.toAffine.polynomialY.evalEval x y := by
  rw [Affine.evalEval_polynomialY, Affine.evalEval_polynomialY]
  simp only [variableChange_a₁, variableChange_a₃, abelianHeightsDef_142, abelianHeightsDef_454]
  ring

private lemma abelian_heights_iff_lem_104 (x y : F) :
    (C • W).toAffine.Equation (abelianHeightsDef_142 C x) (abelianHeightsDef_454 C x y) ↔
      W.toAffine.Equation x y := by
  rw [Affine.Equation, Affine.Equation, abelian_heights_eq_lem_1030, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (Units.ne_zero _))]

private lemma abelian_heights_iff_lem_54 (x y : F) :
    (C • W).toAffine.Nonsingular (abelianHeightsDef_142 C x) (abelianHeightsDef_454 C x y) ↔
      W.toAffine.Nonsingular x y := by
  have core_arithmetic_eq_lem_15176 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rw [Affine.Nonsingular, Affine.Nonsingular, abelian_heights_iff_lem_104,
    abelian_heights_eq_lem_738, abelian_heights_eq_lem_910]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hc
    rcases h with h | h <;> apply h <;> simp [hc.1, hc.2]
  · by_cases hY : W.toAffine.polynomialY.evalEval x y = 0
    · left
      rw [hY, mul_zero, add_zero]
      exact mul_ne_zero (pow_ne_zero _ core_arithmetic_eq_lem_15176) (h.resolve_right (not_not.mpr hY))
    · exact Or.inr (mul_ne_zero (pow_ne_zero _ core_arithmetic_eq_lem_15176) hY)

private lemma abelian_heights_eq_lem_1890 {x₁ x₂ : F}
    (h : abelianHeightsDef_142 C x₁ = abelianHeightsDef_142 C x₂) : x₁ = x₂ := by
  have := mul_left_cancel₀ (pow_ne_zero 2 (Units.ne_zero C.u⁻¹)) h
  linear_combination this

private lemma abelian_heights_eq_lem_3130 {x y₁ y₂ : F}
    (h : abelianHeightsDef_454 C x y₁ = abelianHeightsDef_454 C x y₂) : y₁ = y₂ := by
  have := mul_left_cancel₀ (pow_ne_zero 3 (Units.ne_zero C.u⁻¹)) h
  linear_combination this

private lemma abelian_heights_eq_lem_2876 (x y : F) :
    (C • W).toAffine.negY (abelianHeightsDef_142 C x) (abelianHeightsDef_454 C x y) =
      abelianHeightsDef_454 C x (W.toAffine.negY x y) := by
  simp only [Affine.negY, variableChange_a₁, variableChange_a₃, abelianHeightsDef_142, abelianHeightsDef_454]
  ring

private lemma abelian_heights_eq_lem_1622 [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope (abelianHeightsDef_142 C x₁) (abelianHeightsDef_142 C x₂)
        (abelianHeightsDef_454 C x₁ y₁) (abelianHeightsDef_454 C x₂ y₂) =
      ((C.u⁻¹ : Fˣ) : F) * (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) := by
  have core_arithmetic_eq_lem_15176 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun hy ↦ hxy ⟨hx, hy⟩
    obtain rfl := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx
    have hy' : abelianHeightsDef_454 C x₁ y₁ ≠
        (C • W).toAffine.negY (abelianHeightsDef_142 C x₁) (abelianHeightsDef_454 C x₁ y₁) := by
      rw [abelian_heights_eq_lem_2876]
      exact fun h ↦ hy (abelian_heights_eq_lem_3130 C h)
    have hd : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy, abelian_heights_eq_lem_2876]
    have hden : abelianHeightsDef_454 C x₁ y₁ - abelianHeightsDef_454 C x₁ (W.toAffine.negY x₁ y₁) =
        ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - W.toAffine.negY x₁ y₁) := by
      simp only [abelianHeightsDef_454]
      ring
    have hnum : 3 * abelianHeightsDef_142 C x₁ ^ 2 + 2 * (C • W).toAffine.a₂ * abelianHeightsDef_142 C x₁ +
        (C • W).toAffine.a₄ - (C • W).toAffine.a₁ * abelianHeightsDef_454 C x₁ y₁ =
        ((C.u⁻¹ : Fˣ) : F) ^ 4 * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ -
          C.s * (y₁ - W.toAffine.negY x₁ y₁)) := by
      simp only [Affine.negY, variableChange_a₁, variableChange_a₂, variableChange_a₄,
        abelianHeightsDef_142, abelianHeightsDef_454]
      ring
    rw [hden, hnum]
    field_simp
  · have hx' : abelianHeightsDef_142 C x₁ ≠ abelianHeightsDef_142 C x₂ :=
      fun h ↦ hx (abelian_heights_eq_lem_1890 C h)
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hden : abelianHeightsDef_142 C x₁ - abelianHeightsDef_142 C x₂ =
        ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x₁ - x₂) := by
      simp only [abelianHeightsDef_142]
      ring
    have hnum : abelianHeightsDef_454 C x₁ y₁ - abelianHeightsDef_454 C x₂ y₂ =
        ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - y₂ - C.s * (x₁ - x₂)) := by
      simp only [abelianHeightsDef_454]
      ring
    rw [hden, hnum]
    field_simp

private lemma abelian_heights_eq_lem_2036 (x₁ x₂ ℓ : F) :
    (C • W).toAffine.addX (abelianHeightsDef_142 C x₁) (abelianHeightsDef_142 C x₂)
        (((C.u⁻¹ : Fˣ) : F) * (ℓ - C.s)) =
      abelianHeightsDef_142 C (W.toAffine.addX x₁ x₂ ℓ) := by
  simp only [Affine.addX, variableChange_a₁, variableChange_a₂, abelianHeightsDef_142]
  ring

private lemma abelian_heights_eq_lem_2964 (x₁ x₂ y₁ ℓ : F) :
    (C • W).toAffine.addY (abelianHeightsDef_142 C x₁) (abelianHeightsDef_142 C x₂)
        (abelianHeightsDef_454 C x₁ y₁) (((C.u⁻¹ : Fˣ) : F) * (ℓ - C.s)) =
      abelianHeightsDef_454 C (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, variableChange_a₁,
    variableChange_a₂, variableChange_a₃, abelianHeightsDef_142, abelianHeightsDef_454]
  ring

private def absDef_66 : W.toAffine.Point → (C • W).toAffine.Point
  | .zero => .zero
  | .some x y h => .some _ _ ((abelian_heights_iff_lem_54 W C x y).mpr h)

private lemma abelian_heights_eq_lem_2656 [DecidableEq F] (P Q : W.toAffine.Point) :
    absDef_66 W C (P + Q) = absDef_66 W C P + absDef_66 W C Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · show absDef_66 W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    refine (Affine.Point.add_of_Y_eq (congrArg (abelianHeightsDef_142 C) hxy.1) ?_).symm
    rw [abelian_heights_eq_lem_2876, hxy.2, hxy.1]
  · have hxy' : ¬(abelianHeightsDef_142 C x₁ = abelianHeightsDef_142 C x₂ ∧ abelianHeightsDef_454 C x₁ y₁ =
        (C • W).toAffine.negY (abelianHeightsDef_142 C x₂) (abelianHeightsDef_454 C x₂ y₂)) := by
      rintro ⟨hx, hy⟩
      obtain rfl := abelian_heights_eq_lem_1890 C hx
      rw [abelian_heights_eq_lem_2876] at hy
      exact hxy ⟨rfl, abelian_heights_eq_lem_3130 C hy⟩
    show absDef_66 W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
    show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq, abelian_heights_eq_lem_1622 W C h₁.1 h₂.1 hxy, abelian_heights_eq_lem_2036,
      abelian_heights_eq_lem_2964]
    exact ⟨rfl, rfl⟩

private def abelianHeightsDef_664 [DecidableEq F] :
    W.toAffine.Point →+ (C • W).toAffine.Point where
  toFun := absDef_66 W C
  map_zero' := rfl
  map_add' := abelian_heights_eq_lem_2656 W C

private lemma inj_prop_lem_224 :
    Function.Injective (absDef_66 W C) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · exact absurd h.symm (Affine.Point.some_ne_zero _)
  · exact absurd h (Affine.Point.some_ne_zero _)
  · have h' : Affine.Point.some _ _ _ = Affine.Point.some _ _ _ := h
    rw [Affine.Point.some.injEq] at h'
    obtain rfl := abelian_heights_eq_lem_1890 C h'.1
    obtain rfl := abelian_heights_eq_lem_3130 C h'.2
    rfl

private lemma surj_prop_lem_48 :
    Function.Surjective (absDef_66 W C) := by
  rintro (_ | ⟨x', y', h'⟩)
  · exact ⟨.zero, rfl⟩
  have hvu : ((C.u⁻¹ : Fˣ) : F) * C.u = 1 := Units.inv_mul C.u
  have hX : abelianHeightsDef_142 C ((C.u : F) ^ 2 * x' + C.r) = x' := by
    simp only [abelianHeightsDef_142]
    linear_combination (((C.u⁻¹ : Fˣ) : F) * C.u + 1) * x' * hvu
  have hY : abelianHeightsDef_454 C ((C.u : F) ^ 2 * x' + C.r)
      ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) = y' := by
    simp only [abelianHeightsDef_454]
    linear_combination (((C.u⁻¹ : Fˣ) : F) ^ 2 * (C.u : F) ^ 2 +
      ((C.u⁻¹ : Fˣ) : F) * C.u + 1) * y' * hvu
  refine ⟨.some _ _ ((abelian_heights_iff_lem_54 W C _ _).mp (by rw [hX, hY]; exact h')), ?_⟩
  show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  exact ⟨hX, hY⟩

theorem bij_eq_lem_12 : IsAbelianHeightsExistsPred178 := by
  intro W C
  refine ⟨AddEquiv.ofBijective (abelianHeightsDef_664 W C)
    ⟨inj_prop_lem_224 W C, surj_prop_lem_48 W C⟩,
    ((C.u⁻¹ : ℚˣ) : ℚ) ^ 2, -(((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * C.r),
    pow_ne_zero _ (Units.ne_zero _), fun x y h ↦ ?_⟩
  have hx : abelianHeightsDef_142 C x =
      ((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * x + -(((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * C.r) := by
    simp only [abelianHeightsDef_142]
    ring
  refine ⟨abelianHeightsDef_454 C x y, hx ▸ (abelian_heights_iff_lem_54 W C x y).mpr h, ?_⟩
  show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  exact ⟨hx, rfl⟩

end Corollaries
