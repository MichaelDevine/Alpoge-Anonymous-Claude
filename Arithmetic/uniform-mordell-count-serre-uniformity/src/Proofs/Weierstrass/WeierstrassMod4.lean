module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField16

public section

namespace AuxNs3019

open WeierstrassCurve Affine

variable {K : Type*} [Field K] (W : WeierstrassCurve K) (C : VariableChange K)

private def auxDef_13619 (x : K) : K :=
  (C.u : K) ^ 2 * x + C.r

private def auxDef_8990 (x y : K) : K :=
  (C.u : K) ^ 3 * y + (C.u : K) ^ 2 * C.s * x + C.t

private lemma aux_iff_lem_1174 {x₁ x₂ : K} : auxDef_13619 C x₁ = auxDef_13619 C x₂ ↔ x₁ = x₂ := by
  simp [auxDef_13619]

private lemma aux_iff_lem_1800 {x y₁ y₂ : K} : auxDef_8990 C x y₁ = auxDef_8990 C x y₂ ↔ y₁ = y₂ := by
  simp [auxDef_8990]

private lemma aux_iff_lem_1222 (x y : K) :
    W.toAffine.Equation (auxDef_13619 C x) (auxDef_8990 C x y) ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  rw [equation_iff', equation_iff']
  convert (mul_eq_zero_iff_left (pow_ne_zero 6 hu)) using 2
  simp only [auxDef_13619, auxDef_8990, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma aux_iff_lem_1764 (x y : K) :
    W.toAffine.Nonsingular (auxDef_13619 C x) (auxDef_8990 C x y) ↔ (C • W).toAffine.Nonsingular x y := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  have hY : 2 * auxDef_8990 C x y + W.a₁ * auxDef_13619 C x + W.a₃ =
      (C.u : K) ^ 3 * (2 * y + (C • W).toAffine.a₁ * x + (C • W).toAffine.a₃) := by
    simp only [auxDef_13619, auxDef_8990, variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
    field_simp
    ring
  have hX : W.a₁ * auxDef_8990 C x y - (3 * auxDef_13619 C x ^ 2 + 2 * W.a₂ * auxDef_13619 C x + W.a₄) =
      (C.u : K) ^ 4 * ((C • W).toAffine.a₁ * y -
        (3 * x ^ 2 + 2 * (C • W).toAffine.a₂ * x + (C • W).toAffine.a₄)) -
        C.s * (C.u : K) ^ 3 * (2 * y + (C • W).toAffine.a₁ * x + (C • W).toAffine.a₃) := by
    simp only [auxDef_13619, auxDef_8990, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, Units.val_inv_eq_inv_val]
    field_simp
    ring
  rw [nonsingular_iff', nonsingular_iff', aux_iff_lem_1222, hX, hY]
  refine and_congr_right' ?_
  simp only [ne_eq, ← not_and_or, not_iff_not]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hB := (mul_eq_zero.1 h₂).resolve_left (pow_ne_zero 3 hu)
    rw [hB, mul_zero, sub_zero] at h₁
    exact ⟨(mul_eq_zero.1 h₁).resolve_left (pow_ne_zero 4 hu), hB⟩
  · rintro ⟨h₁, h₂⟩
    simp [h₁, h₂]

private lemma aux_eq_lem_6681 (x y : K) :
    W.toAffine.negY (auxDef_13619 C x) (auxDef_8990 C x y) = auxDef_8990 C x ((C • W).toAffine.negY x y) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [negY, auxDef_13619, auxDef_8990, variableChange_a₁, variableChange_a₃,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma aux_lem_4218 [DecidableEq K] {x₁ x₂ y₁ y₂ : K} (h₁ : (C • W).toAffine.Equation x₁ y₁)
    (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope (auxDef_13619 C x₁) (auxDef_13619 C x₂) (auxDef_8990 C x₁ y₁) (auxDef_8990 C x₂ y₂) =
      C.u * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ (C • W).toAffine.negY x₂ y₂ := fun hy ↦ hxy ⟨hx, hy⟩
    obtain rfl := hx
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hd : y₁ - (C • W).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.2 hy
    have hD : auxDef_8990 C x₁ y₁ - auxDef_8990 C x₁ ((C • W).toAffine.negY x₁ y₁) =
        (C.u : K) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) := by
      simp only [auxDef_8990]
      ring
    rw [slope_of_Y_ne rfl (by rwa [aux_eq_lem_6681, Ne, aux_iff_lem_1800]), slope_of_Y_ne rfl hy,
      aux_eq_lem_6681, hD, mul_div_assoc', div_add' _ _ _ hd,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 hu) hd) hd]
    simp only [negY, auxDef_13619, auxDef_8990, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, Units.val_inv_eq_inv_val]
    field_simp
    ring
  · have hX : auxDef_13619 C x₁ ≠ auxDef_13619 C x₂ := by rwa [Ne, aux_iff_lem_1174]
    have hsub : auxDef_13619 C x₁ - auxDef_13619 C x₂ = (C.u : K) ^ 2 * (x₁ - x₂) := by
      simp only [auxDef_13619]
      ring
    have := sub_ne_zero.2 hx
    rw [slope_of_X_ne hX, slope_of_X_ne hx, hsub]
    simp only [auxDef_8990]
    field_simp
    ring

private lemma aux_lem_9688 (x₁ x₂ ℓ : K) :
    W.toAffine.addX (auxDef_13619 C x₁) (auxDef_13619 C x₂) (C.u * ℓ + C.s) =
      auxDef_13619 C ((C • W).toAffine.addX x₁ x₂ ℓ) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [addX, auxDef_13619, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma aux_lem_29063 (x₁ x₂ y₁ ℓ : K) :
    W.toAffine.addY (auxDef_13619 C x₁) (auxDef_13619 C x₂) (auxDef_8990 C x₁ y₁) (C.u * ℓ + C.s) =
      auxDef_8990 C ((C • W).toAffine.addX x₁ x₂ ℓ) ((C • W).toAffine.addY x₁ x₂ y₁ ℓ) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [addY, negAddY, negY, addX, auxDef_13619, auxDef_8990, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, Units.val_inv_eq_inv_val]
  field_simp
  ring

private def auxDef_7842 : (C • W).toAffine.Point → W.toAffine.Point
  | 0 => 0
  | .some x y h => .some (auxDef_13619 C x) (auxDef_8990 C x y) ((aux_iff_lem_1764 W C x y).2 h)

private def auxDef_11006 [DecidableEq K] : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := auxDef_7842 W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · obtain ⟨rfl, rfl⟩ := hxy
      rw [Point.add_of_Y_eq rfl rfl]
      exact (Point.add_of_Y_eq rfl (aux_eq_lem_6681 W C x₁ y₂).symm).symm
    · have hxy' : ¬(auxDef_13619 C x₁ = auxDef_13619 C x₂ ∧
          auxDef_8990 C x₁ y₁ = W.toAffine.negY (auxDef_13619 C x₂) (auxDef_8990 C x₂ y₂)) := by
        rintro ⟨hX, hY⟩
        rw [aux_iff_lem_1174] at hX
        subst hX
        rw [aux_eq_lem_6681, aux_iff_lem_1800] at hY
        exact hxy ⟨rfl, hY⟩
      rw [Point.add_some hxy]
      simp only [auxDef_7842]
      rw [Point.add_some hxy']
      simp only [aux_lem_4218 W C h₁.1 h₂.1 hxy, aux_lem_9688, aux_lem_29063]

private lemma aux_injective_lem_267 : Function.Injective (auxDef_7842 W C) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  any_goals contradiction
  · rfl
  · simp only [auxDef_7842, Point.some.injEq, aux_iff_lem_1174] at h
    obtain ⟨rfl, h⟩ := h
    rw [aux_iff_lem_1800] at h
    subst h
    rfl

private lemma aux_surjective_lem_54 : Function.Surjective (auxDef_7842 W C) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, rfl⟩
  set x' := (x - C.r) / (C.u : K) ^ 2
  set y' := (y - C.s * (x - C.r) - C.t) / (C.u : K) ^ 3
  have hX : auxDef_13619 C x' = x := by
    simp only [auxDef_13619, x']
    field_simp
    ring
  have hY : auxDef_8990 C x' y' = y := by
    simp only [auxDef_8990, x', y']
    field_simp
    ring
  refine ⟨.some x' y' ((aux_iff_lem_1764 W C x' y').1 (by rwa [hX, hY])), ?_⟩
  simp only [auxDef_7842, Point.some.injEq]
  exact ⟨hX, hY⟩

theorem aux_lem_9590 : weierstrassDef_73 := by
  intro K _ W C
  classical
  refine ⟨AddEquiv.ofBijective (auxDef_11006 W C) ⟨aux_injective_lem_267 W C, aux_surjective_lem_54 W C⟩, ?_⟩
  rintro (_ | ⟨x, y, h⟩) hP
  · exact absurd rfl hP
  · rfl

end AuxNs3019
