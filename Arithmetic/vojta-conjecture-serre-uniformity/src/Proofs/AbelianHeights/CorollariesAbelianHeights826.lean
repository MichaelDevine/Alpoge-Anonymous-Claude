module
public import Proofs.AbelianHeights.CorollariesNumberFieldSchemesCurvesStruct92

public section

namespace Corollaries

open WeierstrassCurve Affine

variable {K : Type*} [Field K] (W : WeierstrassCurve K) (C : VariableChange K)

private def abelianHeightsDef_826 (x : K) : K :=
  (C.u : K) ^ 2 * x + C.r

private def IsAbelianHeightsIffPred4 (x y : K) : K :=
  (C.u : K) ^ 3 * y + (C.u : K) ^ 2 * C.s * x + C.t

private lemma abelian_heights_iff_lem_98 {x₁ x₂ : K} : abelianHeightsDef_826 C x₁ = abelianHeightsDef_826 C x₂ ↔ x₁ = x₂ := by
  simp [abelianHeightsDef_826]

private lemma abelian_heights_iff_lem_168 {x y₁ y₂ : K} : IsAbelianHeightsIffPred4 C x y₁ = IsAbelianHeightsIffPred4 C x y₂ ↔ y₁ = y₂ := by
  simp [IsAbelianHeightsIffPred4]

private lemma abelian_heights_iff_lem_100 (x y : K) :
    W.toAffine.Equation (abelianHeightsDef_826 C x) (IsAbelianHeightsIffPred4 C x y) ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  rw [equation_iff', equation_iff']
  convert (mul_eq_zero_iff_left (pow_ne_zero 6 hu)) using 2
  simp only [abelianHeightsDef_826, IsAbelianHeightsIffPred4, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma abelian_heights_iff_lem_166 (x y : K) :
    W.toAffine.Nonsingular (abelianHeightsDef_826 C x) (IsAbelianHeightsIffPred4 C x y) ↔ (C • W).toAffine.Nonsingular x y := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  have hY : 2 * IsAbelianHeightsIffPred4 C x y + W.a₁ * abelianHeightsDef_826 C x + W.a₃ =
      (C.u : K) ^ 3 * (2 * y + (C • W).toAffine.a₁ * x + (C • W).toAffine.a₃) := by
    simp only [abelianHeightsDef_826, IsAbelianHeightsIffPred4, variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
    field_simp
    ring
  have hX : W.a₁ * IsAbelianHeightsIffPred4 C x y - (3 * abelianHeightsDef_826 C x ^ 2 + 2 * W.a₂ * abelianHeightsDef_826 C x + W.a₄) =
      (C.u : K) ^ 4 * ((C • W).toAffine.a₁ * y -
        (3 * x ^ 2 + 2 * (C • W).toAffine.a₂ * x + (C • W).toAffine.a₄)) -
        C.s * (C.u : K) ^ 3 * (2 * y + (C • W).toAffine.a₁ * x + (C • W).toAffine.a₃) := by
    simp only [abelianHeightsDef_826, IsAbelianHeightsIffPred4, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, Units.val_inv_eq_inv_val]
    field_simp
    ring
  rw [nonsingular_iff', nonsingular_iff', abelian_heights_iff_lem_100, hX, hY]
  refine and_congr_right' ?_
  simp only [ne_eq, ← not_and_or, not_iff_not]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hB := (mul_eq_zero.1 h₂).resolve_left (pow_ne_zero 3 hu)
    rw [hB, mul_zero, sub_zero] at h₁
    exact ⟨(mul_eq_zero.1 h₁).resolve_left (pow_ne_zero 4 hu), hB⟩
  · rintro ⟨h₁, h₂⟩
    simp [h₁, h₂]

private lemma abelian_heights_eq_lem_1320 (x y : K) :
    W.toAffine.negY (abelianHeightsDef_826 C x) (IsAbelianHeightsIffPred4 C x y) = IsAbelianHeightsIffPred4 C x ((C • W).toAffine.negY x y) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [negY, abelianHeightsDef_826, IsAbelianHeightsIffPred4, variableChange_a₁, variableChange_a₃,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma abelian_heights_eq_lem_392 [DecidableEq K] {x₁ x₂ y₁ y₂ : K} (h₁ : (C • W).toAffine.Equation x₁ y₁)
    (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope (abelianHeightsDef_826 C x₁) (abelianHeightsDef_826 C x₂) (IsAbelianHeightsIffPred4 C x₁ y₁) (IsAbelianHeightsIffPred4 C x₂ y₂) =
      C.u * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ (C • W).toAffine.negY x₂ y₂ := fun hy ↦ hxy ⟨hx, hy⟩
    obtain rfl := hx
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hd : y₁ - (C • W).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.2 hy
    have hD : IsAbelianHeightsIffPred4 C x₁ y₁ - IsAbelianHeightsIffPred4 C x₁ ((C • W).toAffine.negY x₁ y₁) =
        (C.u : K) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) := by
      simp only [IsAbelianHeightsIffPred4]
      ring
    rw [slope_of_Y_ne rfl (by rwa [abelian_heights_eq_lem_1320, Ne, abelian_heights_iff_lem_168]), slope_of_Y_ne rfl hy,
      abelian_heights_eq_lem_1320, hD, mul_div_assoc', div_add' _ _ _ hd,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 hu) hd) hd]
    simp only [negY, abelianHeightsDef_826, IsAbelianHeightsIffPred4, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, Units.val_inv_eq_inv_val]
    field_simp
    ring
  · have hX : abelianHeightsDef_826 C x₁ ≠ abelianHeightsDef_826 C x₂ := by rwa [Ne, abelian_heights_iff_lem_98]
    have hsub : abelianHeightsDef_826 C x₁ - abelianHeightsDef_826 C x₂ = (C.u : K) ^ 2 * (x₁ - x₂) := by
      simp only [abelianHeightsDef_826]
      ring
    have := sub_ne_zero.2 hx
    rw [slope_of_X_ne hX, slope_of_X_ne hx, hsub]
    simp only [IsAbelianHeightsIffPred4]
    field_simp
    ring

private lemma abelian_heights_eq_lem_972 (x₁ x₂ ℓ : K) :
    W.toAffine.addX (abelianHeightsDef_826 C x₁) (abelianHeightsDef_826 C x₂) (C.u * ℓ + C.s) =
      abelianHeightsDef_826 C ((C • W).toAffine.addX x₁ x₂ ℓ) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [addX, abelianHeightsDef_826, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma abelian_heights_eq_lem_2814 (x₁ x₂ y₁ ℓ : K) :
    W.toAffine.addY (abelianHeightsDef_826 C x₁) (abelianHeightsDef_826 C x₂) (IsAbelianHeightsIffPred4 C x₁ y₁) (C.u * ℓ + C.s) =
      IsAbelianHeightsIffPred4 C ((C • W).toAffine.addX x₁ x₂ ℓ) ((C • W).toAffine.addY x₁ x₂ y₁ ℓ) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [addY, negAddY, negY, addX, abelianHeightsDef_826, IsAbelianHeightsIffPred4, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, Units.val_inv_eq_inv_val]
  field_simp
  ring

private def schemesCurvesDef_512 : (C • W).toAffine.Point → W.toAffine.Point
  | 0 => 0
  | .some x y h => .some (abelianHeightsDef_826 C x) (IsAbelianHeightsIffPred4 C x y) ((abelian_heights_iff_lem_166 W C x y).2 h)

private def mvpolyPolyDef_1128 [DecidableEq K] : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := schemesCurvesDef_512 W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · obtain ⟨rfl, rfl⟩ := hxy
      rw [Point.add_of_Y_eq rfl rfl]
      exact (Point.add_of_Y_eq rfl (abelian_heights_eq_lem_1320 W C x₁ y₂).symm).symm
    · have hxy' : ¬(abelianHeightsDef_826 C x₁ = abelianHeightsDef_826 C x₂ ∧
          IsAbelianHeightsIffPred4 C x₁ y₁ = W.toAffine.negY (abelianHeightsDef_826 C x₂) (IsAbelianHeightsIffPred4 C x₂ y₂)) := by
        rintro ⟨hX, hY⟩
        rw [abelian_heights_iff_lem_98] at hX
        subst hX
        rw [abelian_heights_eq_lem_1320, abelian_heights_iff_lem_168] at hY
        exact hxy ⟨rfl, hY⟩
      rw [Point.add_some hxy]
      simp only [schemesCurvesDef_512]
      rw [Point.add_some hxy']
      simp only [abelian_heights_eq_lem_392 W C h₁.1 h₂.1 hxy, abelian_heights_eq_lem_972, abelian_heights_eq_lem_2814]

private lemma inj_abs_eq_lem_24 : Function.Injective (schemesCurvesDef_512 W C) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  any_goals contradiction
  · rfl
  · simp only [schemesCurvesDef_512, Point.some.injEq, abelian_heights_iff_lem_98] at h
    obtain ⟨rfl, h⟩ := h
    rw [abelian_heights_iff_lem_168] at h
    subst h
    rfl

private lemma surj_ne_zero_lem_2 : Function.Surjective (schemesCurvesDef_512 W C) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, rfl⟩
  set x' := (x - C.r) / (C.u : K) ^ 2
  set y' := (y - C.s * (x - C.r) - C.t) / (C.u : K) ^ 3
  have hX : abelianHeightsDef_826 C x' = x := by
    simp only [abelianHeightsDef_826, x']
    field_simp
    ring
  have hY : IsAbelianHeightsIffPred4 C x' y' = y := by
    simp only [IsAbelianHeightsIffPred4, x', y']
    field_simp
    ring
  refine ⟨.some x' y' ((abelian_heights_iff_lem_166 W C x' y').1 (by rwa [hX, hY])), ?_⟩
  simp only [schemesCurvesDef_512, Point.some.injEq]
  exact ⟨hX, hY⟩

theorem bij_abs_eq_lem_2 : AbelianHeightsStruct228 := by
  intro K _ W C
  classical
  refine ⟨AddEquiv.ofBijective (mvpolyPolyDef_1128 W C) ⟨inj_abs_eq_lem_24 W C, surj_ne_zero_lem_2 W C⟩, ?_⟩
  rintro (_ | ⟨x, y, h⟩) hP
  · exact absurd rfl hP
  · rfl

end Corollaries
