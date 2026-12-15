module

public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart81

@[expose] public section

namespace Corollaries.AbelianHeightsNs110

open WeierstrassCurve Polynomial

open scoped Classical

section IsLogNormExistsPred4

variable {L : Type*} [Field L]

structure AbelianHeightsStruct74 (E : WeierstrassCurve L) (x₀ y₀ : L) : Prop where
  eqn : y₀ ^ 2 + E.a₁ * x₀ * y₀ + E.a₃ * y₀ = x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆
  dX : E.a₁ * y₀ = 3 * x₀ ^ 2 + 2 * E.a₂ * x₀ + E.a₄
  detDef_12 : 2 * y₀ + E.a₁ * x₀ + E.a₃ = 0

variable {E : WeierstrassCurve L} {x₀ y₀ : L}

lemma abelian_heights_iff_lem_58 (h : AbelianHeightsStruct74 E x₀ y₀) (x y : L) :
    E.toAffine.Equation x y ↔ (y - y₀) ^ 2 + E.a₁ * (x - x₀) * (y - y₀) -
      (E.a₂ + 3 * x₀) * (x - x₀) ^ 2 = (x - x₀) ^ 3 := by
  rw [Affine.equation_iff]
  constructor <;> intro hxy
  · linear_combination hxy - h.eqn - (x - x₀) * h.dX - (y - y₀) * h.detDef_12
  · linear_combination hxy + h.eqn + (x - x₀) * h.dX + (y - y₀) * h.detDef_12

lemma abelian_heights_eq_lem_1728 (h : AbelianHeightsStruct74 E x₀ y₀) {x y : L}
    (hn : E.toAffine.Nonsingular x y) : ¬(x = x₀ ∧ y = y₀) := by
  rintro ⟨rfl, rfl⟩
  rcases ((Affine.nonsingular_iff' _ _).1 hn).2 with h1 | h1
  · exact h1 (by linear_combination h.dX)
  · exact h1 h.detDef_12

lemma abelian_heights_ne_zero_lem_340 (h : AbelianHeightsStruct74 E x₀ y₀) {x y : L}
    (hn : E.toAffine.Nonsingular x y) : x - x₀ ≠ 0 := by
  intro hu
  have hs := (abelian_heights_iff_lem_58 h x y).1 hn.1
  have core_arithmetic_eq_lem_15176 : (y - y₀) ^ 2 = 0 := by rw [hu] at hs; linear_combination hs
  exact abelian_heights_eq_lem_1728 h hn
    ⟨sub_eq_zero.1 hu, sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 core_arithmetic_eq_lem_15176)⟩

def matrix_linear_eq_lem_936 (x₀ y₀ γ x y : L) : L := (y - y₀) - γ * (x - x₀)

lemma abelian_heights_eq_lem_2300 (h : AbelianHeightsStruct74 E x₀ y₀) {α β : L} (hsum : α + β = -E.a₁)
    (x y : L) : matrix_linear_eq_lem_936 x₀ y₀ α x (E.toAffine.negY x y) = -matrix_linear_eq_lem_936 x₀ y₀ β x y := by
  simp only [matrix_linear_eq_lem_936, Affine.negY]
  linear_combination -h.detDef_12 - (x - x₀) * hsum

lemma abelian_heights_eq_lem_830 (h : AbelianHeightsStruct74 E x₀ y₀) {α β : L} (hsum : α + β = -E.a₁)
    (mvpoly_poly_tot_deg_le_lem_206 : α * β = -(E.a₂ + 3 * x₀)) {x y : L} (hxy : E.toAffine.Equation x y) :
    matrix_linear_eq_lem_936 x₀ y₀ α x y * matrix_linear_eq_lem_936 x₀ y₀ β x y = (x - x₀) ^ 3 := by
  have hs := (abelian_heights_iff_lem_58 h x y).1 hxy
  simp only [matrix_linear_eq_lem_936]
  linear_combination hs - (x - x₀) * (y - y₀) * hsum + (x - x₀) ^ 2 * mvpoly_poly_tot_deg_le_lem_206

lemma abelian_heights_ne_zero_lem_210 (h : AbelianHeightsStruct74 E x₀ y₀) {α β : L} (hsum : α + β = -E.a₁)
    (mvpoly_poly_tot_deg_le_lem_206 : α * β = -(E.a₂ + 3 * x₀)) {x y : L} (hn : E.toAffine.Nonsingular x y) :
    matrix_linear_eq_lem_936 x₀ y₀ α x y ≠ 0 ∧ matrix_linear_eq_lem_936 x₀ y₀ β x y ≠ 0 := by
  have hm := abelian_heights_eq_lem_830 h hsum mvpoly_poly_tot_deg_le_lem_206 hn.1
  have hu := abelian_heights_ne_zero_lem_340 h hn
  have h3 : (x - x₀) ^ 3 ≠ 0 := pow_ne_zero 3 hu
  rw [← hm] at h3
  exact ⟨left_ne_zero_of_mul h3, right_ne_zero_of_mul h3⟩

lemma abelian_heights_eq_lem_1776 (h : AbelianHeightsStruct74 E x₀ y₀) {x₁ y₁ x₂ y₂ ℓ : L}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) (hℓ : ℓ = E.toAffine.slope x₁ x₂ y₁ y₂) :
    y₂ - y₀ = ℓ * (x₂ - x₀) + (y₁ - y₀ - ℓ * (x₁ - x₀)) ∧
    (x₁ - x₀) * (x₂ - x₀) + (x₁ - x₀) * (E.toAffine.addX x₁ x₂ ℓ - x₀) +
        (x₂ - x₀) * (E.toAffine.addX x₁ x₂ ℓ - x₀) =
      -(y₁ - y₀ - ℓ * (x₁ - x₀)) * (2 * ℓ + E.a₁) ∧
    (x₁ - x₀) * (x₂ - x₀) * (E.toAffine.addX x₁ x₂ ℓ - x₀) = (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 2 := by
  have H := Affine.addPolynomial_slope h₁ h₂ hxy
  rw [← hℓ] at H
  have H0 := congrArg (Polynomial.eval x₀) H
  have H1 := congrArg (Polynomial.eval (x₀ + 1)) H
  simp only [Affine.addPolynomial, Affine.linePolynomial, Affine.polynomial, eval_neg, eval_mul,
    eval_sub, eval_add, eval_pow, eval_C, eval_X, Affine.addX] at H0 H1
  simp only [Affine.addX]
  refine ⟨?_, ?_, ?_⟩
  · by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ E.toAffine.negY x₂ y₂ := fun hy => hxy ⟨hx, hy⟩
      have := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
      subst hx this
      ring
    · rw [hℓ, Affine.slope_of_X_ne hx]
      have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
      field_simp
      ring
  · linear_combination H1 - H0 - h.dX - ℓ * h.detDef_12
  · linear_combination -H0 + h.eqn + (y₁ - y₀ - ℓ * (x₁ - x₀)) * h.detDef_12

lemma abelian_heights_eq_lem_1768 (h : AbelianHeightsStruct74 E x₀ y₀) {x₁ y₁ x₂ y₂ ℓ γ : L}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) (hℓ : ℓ = E.toAffine.slope x₁ x₂ y₁ y₂)
    (hγ : γ ^ 2 + E.a₁ * γ - (E.a₂ + 3 * x₀) = 0) :
    matrix_linear_eq_lem_936 x₀ y₀ γ x₁ y₁ * matrix_linear_eq_lem_936 x₀ y₀ γ x₂ y₂ *
        matrix_linear_eq_lem_936 x₀ y₀ γ (E.toAffine.addX x₁ x₂ ℓ) (E.toAffine.negAddY x₁ x₂ y₁ ℓ) =
      (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 3 := by
  obtain ⟨polynomial_rings_mem_of_mvpoly_poly_lem_170, matrix_linear_eq_lem_6442, h_eq_hyp_1590⟩ := abelian_heights_eq_lem_1776 h h₁ h₂ hxy hℓ
  simp only [matrix_linear_eq_lem_936, Affine.negAddY, Affine.addX] at *
  linear_combination
    ((y₁ - y₀ - γ * (x₁ - x₀)) * (ℓ * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₁) + y₁ - y₀ -
      γ * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₀))) * polynomial_rings_mem_of_mvpoly_poly_lem_170 +
    (ℓ - γ) ^ 3 * h_eq_hyp_1590 + (ℓ - γ) ^ 2 * (y₁ - y₀ - ℓ * (x₁ - x₀)) * matrix_linear_eq_lem_6442 +
    (ℓ - γ) * (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 2 * hγ

lemma abelian_heights_prop_lem_152 (h : AbelianHeightsStruct74 E x₀ y₀) {x₁ y₁ x₂ y₂ ℓ α : L}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) (hℓ : ℓ = E.toAffine.slope x₁ x₂ y₁ y₂)
    (hsum : α + α = -E.a₁) (mvpoly_poly_tot_deg_le_lem_206 : α * α = -(E.a₂ + 3 * x₀)) :
    (x₁ - x₀) * matrix_linear_eq_lem_936 x₀ y₀ α x₂ y₂ *
        matrix_linear_eq_lem_936 x₀ y₀ α (E.toAffine.addX x₁ x₂ ℓ) (E.toAffine.negAddY x₁ x₂ y₁ ℓ) +
      (x₂ - x₀) * matrix_linear_eq_lem_936 x₀ y₀ α x₁ y₁ *
        matrix_linear_eq_lem_936 x₀ y₀ α (E.toAffine.addX x₁ x₂ ℓ) (E.toAffine.negAddY x₁ x₂ y₁ ℓ) +
      (E.toAffine.addX x₁ x₂ ℓ - x₀) * matrix_linear_eq_lem_936 x₀ y₀ α x₁ y₁ * matrix_linear_eq_lem_936 x₀ y₀ α x₂ y₂ =
    0 := by
  obtain ⟨polynomial_rings_mem_of_mvpoly_poly_lem_170, matrix_linear_eq_lem_6442, h_eq_hyp_1590⟩ := abelian_heights_eq_lem_1776 h h₁ h₂ hxy hℓ
  simp only [matrix_linear_eq_lem_936, Affine.negAddY, Affine.addX] at *
  linear_combination
    ((x₁ - x₀) * (ℓ * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₁) + y₁ - y₀ -
      α * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₀)) +
      (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₀) * (y₁ - y₀ - α * (x₁ - x₀))) * polynomial_rings_mem_of_mvpoly_poly_lem_170 +
    3 * (ℓ - α) ^ 2 * h_eq_hyp_1590 + 2 * (ℓ - α) * (y₁ - y₀ - ℓ * (x₁ - x₀)) * matrix_linear_eq_lem_6442 +
    (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 2 * ((2 * α - ℓ) * hsum - mvpoly_poly_tot_deg_le_lem_206)

end IsLogNormExistsPred4

section h_step_hyp_59396

variable {L : Type*} [Field L] {E : WeierstrassCurve L} {x₀ y₀ α β : L}

noncomputable def matrixDef_622 (x₀ y₀ α β : L) : E.toAffine.Point → L
  | .zero => 1
  | .some x y _ => matrix_linear_eq_lem_936 x₀ y₀ α x y / matrix_linear_eq_lem_936 x₀ y₀ β x y

noncomputable def matrixDef_180 (x₀ y₀ α : L) : E.toAffine.Point → L
  | .zero => 0
  | .some x y _ => (x - x₀) / matrix_linear_eq_lem_936 x₀ y₀ α x y

lemma witt_subspace_ne_zero_lem_216 (h : AbelianHeightsStruct74 E x₀ y₀) (hsum : α + β = -E.a₁)
    (mvpoly_poly_tot_deg_le_lem_206 : α * β = -(E.a₂ + 3 * x₀)) (P : E.toAffine.Point) : matrixDef_622 x₀ y₀ α β P ≠ 0 := by
  rcases P with _ | ⟨x, y, hn⟩
  · exact one_ne_zero
  · exact div_ne_zero (abelian_heights_ne_zero_lem_210 h hsum mvpoly_poly_tot_deg_le_lem_206 hn).1
      (abelian_heights_ne_zero_lem_210 h hsum mvpoly_poly_tot_deg_le_lem_206 hn).2

lemma abelian_heights_eq_lem_2228 (h : AbelianHeightsStruct74 E x₀ y₀) (hsum : α + β = -E.a₁)
    (mvpoly_poly_tot_deg_le_lem_206 : α * β = -(E.a₂ + 3 * x₀)) (P Q : E.toAffine.Point) :
    matrixDef_622 x₀ y₀ α β (P + Q) = matrixDef_622 x₀ y₀ α β P * matrixDef_622 x₀ y₀ α β Q := by
  have hα : α ^ 2 + E.a₁ * α - (E.a₂ + 3 * x₀) = 0 := by linear_combination α * hsum - mvpoly_poly_tot_deg_le_lem_206
  have hβ : β ^ 2 + E.a₁ * β - (E.a₂ + 3 * x₀) = 0 := by linear_combination β * hsum - mvpoly_poly_tot_deg_le_lem_206
  have hsum' : β + α = -E.a₁ := by linear_combination hsum
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (mul_one _).symm
  · obtain ⟨hα₂, h_step_hyp_50378⟩ := abelian_heights_ne_zero_lem_210 h hsum mvpoly_poly_tot_deg_le_lem_206 h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      obtain ⟨rfl, rfl⟩ := hxy
      show (1 : L) = _
      simp only [matrixDef_622]
      rw [abelian_heights_eq_lem_2300 h hsum, abelian_heights_eq_lem_2300 h hsum']
      field_simp
    · rw [Affine.Point.add_some hxy]
      simp only [matrixDef_622]
      obtain ⟨hα₁, hβ₁⟩ := abelian_heights_ne_zero_lem_210 h hsum mvpoly_poly_tot_deg_le_lem_206 h₁
      obtain ⟨hα₃, h_step_hyp_230⟩ := abelian_heights_ne_zero_lem_210 h hsum mvpoly_poly_tot_deg_le_lem_206 (Affine.nonsingular_add h₁ h₂ hxy)
      have hA := abelian_heights_eq_lem_1768 h h₁.1 h₂.1 hxy rfl hα
      have hB := abelian_heights_eq_lem_1768 h h₁.1 h₂.1 hxy rfl hβ
      simp only [Affine.addY] at hα₃ h_step_hyp_230 ⊢
      rw [abelian_heights_eq_lem_2300 h hsum] at hα₃ ⊢
      rw [abelian_heights_eq_lem_2300 h hsum'] at h_step_hyp_230 ⊢
      rw [div_mul_div_comm, div_eq_div_iff h_step_hyp_230 (mul_ne_zero hβ₁ h_step_hyp_50378)]
      linear_combination hA - hB

lemma abelian_heights_eq_lem_2840 (h : AbelianHeightsStruct74 E x₀ y₀) (hsum : α + α = -E.a₁)
    (mvpoly_poly_tot_deg_le_lem_206 : α * α = -(E.a₂ + 3 * x₀)) (P Q : E.toAffine.Point) :
    matrixDef_180 x₀ y₀ α (P + Q) = matrixDef_180 x₀ y₀ α P + matrixDef_180 x₀ y₀ α Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact (zero_add _).symm
  · exact (zero_add _).symm
  · exact (add_zero _).symm
  · obtain ⟨hα₂, -⟩ := abelian_heights_ne_zero_lem_210 h hsum mvpoly_poly_tot_deg_le_lem_206 h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      obtain ⟨rfl, rfl⟩ := hxy
      show (0 : L) = _
      simp only [matrixDef_180]
      rw [abelian_heights_eq_lem_2300 h hsum, div_neg, neg_add_cancel]
    · rw [Affine.Point.add_some hxy]
      simp only [matrixDef_180]
      obtain ⟨hα₁, -⟩ := abelian_heights_ne_zero_lem_210 h hsum mvpoly_poly_tot_deg_le_lem_206 h₁
      obtain ⟨hα₃, -⟩ := abelian_heights_ne_zero_lem_210 h hsum mvpoly_poly_tot_deg_le_lem_206 (Affine.nonsingular_add h₁ h₂ hxy)
      have hS := abelian_heights_prop_lem_152 h h₁.1 h₂.1 hxy rfl hsum mvpoly_poly_tot_deg_le_lem_206
      simp only [Affine.addY] at hα₃ ⊢
      rw [abelian_heights_eq_lem_2300 h hsum] at hα₃ ⊢
      rw [div_add_div _ _ hα₁ hα₂, div_eq_div_iff hα₃ (mul_ne_zero hα₁ hα₂)]
      linear_combination hS

noncomputable def abelianHeightsDef_94 (h : AbelianHeightsStruct74 E x₀ y₀) (hsum : α + β = -E.a₁)
    (mvpoly_poly_tot_deg_le_lem_206 : α * β = -(E.a₂ + 3 * x₀)) : E.toAffine.Point →+ Additive Lˣ where
  toFun P := Additive.ofMul (Units.mk0 (matrixDef_622 x₀ y₀ α β P) (witt_subspace_ne_zero_lem_216 h hsum mvpoly_poly_tot_deg_le_lem_206 P))
  map_zero' := by
    show Additive.ofMul _ = Additive.ofMul 1
    congr 1
    ext
    rfl
  map_add' P Q := by
    show Additive.ofMul _ = Additive.ofMul (_ * _)
    congr 1
    ext
    exact abelian_heights_eq_lem_2228 h hsum mvpoly_poly_tot_deg_le_lem_206 P Q

noncomputable def abelianHeightsDef_58 (h : AbelianHeightsStruct74 E x₀ y₀) (hsum : α + α = -E.a₁)
    (mvpoly_poly_tot_deg_le_lem_206 : α * α = -(E.a₂ + 3 * x₀)) : E.toAffine.Point →+ L where
  toFun := matrixDef_180 x₀ y₀ α
  map_zero' := rfl
  map_add' := abelian_heights_eq_lem_2840 h hsum mvpoly_poly_tot_deg_le_lem_206

lemma abelian_heights_eq_lem_1206 (h : AbelianHeightsStruct74 E x₀ y₀) (hsum : α + β = -E.a₁)
    (mvpoly_poly_tot_deg_le_lem_206 : α * β = -(E.a₂ + 3 * x₀)) (z : ℤ) (P : E.toAffine.Point) :
    matrixDef_622 x₀ y₀ α β (z • P) = matrixDef_622 x₀ y₀ α β P ^ z := by
  show ((Additive.toMul (abelianHeightsDef_94 h hsum mvpoly_poly_tot_deg_le_lem_206 (z • P)) : Lˣ) : L) =
    ((Additive.toMul (abelianHeightsDef_94 h hsum mvpoly_poly_tot_deg_le_lem_206 P) : Lˣ) : L) ^ z
  rw [map_zsmul, toMul_zsmul, Units.val_zpow_eq_zpow_val]

lemma abelian_heights_eq_lem_3128 (h : AbelianHeightsStruct74 E x₀ y₀) (hsum : α + α = -E.a₁)
    (mvpoly_poly_tot_deg_le_lem_206 : α * α = -(E.a₂ + 3 * x₀)) (z : ℤ) (P : E.toAffine.Point) :
    matrixDef_180 x₀ y₀ α (z • P) = z * matrixDef_180 x₀ y₀ α P := by
  show abelianHeightsDef_58 h hsum mvpoly_poly_tot_deg_le_lem_206 (z • P) = z * abelianHeightsDef_58 h hsum mvpoly_poly_tot_deg_le_lem_206 P
  rw [map_zsmul, zsmul_eq_mul]

lemma abelian_heights_eq_zero_lem_18 (h : AbelianHeightsStruct74 E x₀ y₀) (coeff_ne_zero_of_val_lem : α ≠ β)
    (P : E.toAffine.Point) (hP : matrixDef_622 x₀ y₀ α β P = 1) : P = 0 := by
  rcases P with _ | ⟨x, y, hn⟩
  · rfl
  · exfalso
    simp only [matrixDef_622] at hP
    have hβ : matrix_linear_eq_lem_936 x₀ y₀ β x y ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hP
      exact zero_ne_one hP
    have he := (div_eq_one_iff_eq hβ).1 hP
    simp only [matrix_linear_eq_lem_936] at he
    have hm : (β - α) * (x - x₀) = 0 := by linear_combination he
    rcases mul_eq_zero.1 hm with h1 | h1
    · exact coeff_ne_zero_of_val_lem (sub_eq_zero.1 h1).symm
    · exact abelian_heights_ne_zero_lem_340 h hn h1

lemma abelian_heights_eq_zero_lem_64 (h : AbelianHeightsStruct74 E x₀ y₀) (hsum : α + α = -E.a₁)
    (mvpoly_poly_tot_deg_le_lem_206 : α * α = -(E.a₂ + 3 * x₀)) (P : E.toAffine.Point) (hP : matrixDef_180 x₀ y₀ α P = 0) :
    P = 0 := by
  rcases P with _ | ⟨x, y, hn⟩
  · rfl
  · exfalso
    simp only [matrixDef_180] at hP
    rcases div_eq_zero_iff.1 hP with h1 | h1
    · exact abelian_heights_ne_zero_lem_340 h hn h1
    · exact (abelian_heights_ne_zero_lem_210 h hsum mvpoly_poly_tot_deg_le_lem_206 hn).1 h1

lemma abelian_heights_eq_lem_284 (P : E.toAffine.Point) :
    matrixDef_622 x₀ y₀ β α P = (matrixDef_622 x₀ y₀ α β P)⁻¹ := by
  rcases P with _ | ⟨x, y, hn⟩
  · exact inv_one.symm
  · exact (inv_div _ _).symm

end h_step_hyp_59396

end Corollaries.AbelianHeightsNs110
