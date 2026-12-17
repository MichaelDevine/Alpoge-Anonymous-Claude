module

public import Proofs.Weierstrass.WeierstrassPolyPowerSeries6

@[expose] public section

namespace AuxNs3019.WeierstrassPolyNs2

open WeierstrassCurve Polynomial

open scoped Classical

section complexNormLogDef_6

variable {L : Type*} [Field L]

structure weierstrass_aux (E : WeierstrassCurve L) (x₀ y₀ : L) : Prop where
  eqn : y₀ ^ 2 + E.a₁ * x₀ * y₀ + E.a₃ * y₀ = x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆
  dX : E.a₁ * y₀ = 3 * x₀ ^ 2 + 2 * E.a₂ * x₀ + E.a₄
  aux_sym_5730 : 2 * y₀ + E.a₁ * x₀ + E.a₃ = 0

variable {E : WeierstrassCurve L} {x₀ y₀ : L}

lemma aux_iff_lem_729 (h : weierstrass_aux E x₀ y₀) (x y : L) :
    E.toAffine.Equation x y ↔ (y - y₀) ^ 2 + E.a₁ * (x - x₀) * (y - y₀) -
      (E.a₂ + 3 * x₀) * (x - x₀) ^ 2 = (x - x₀) ^ 3 := by
  rw [Affine.equation_iff]
  constructor <;> intro hxy
  · linear_combination hxy - h.eqn - (x - x₀) * h.dX - (y - y₀) * h.aux_sym_5730
  · linear_combination hxy + h.eqn + (x - x₀) * h.dX + (y - y₀) * h.aux_sym_5730

lemma aux_eq_lem_8865 (h : weierstrass_aux E x₀ y₀) {x y : L}
    (hn : E.toAffine.Nonsingular x y) : ¬(x = x₀ ∧ y = y₀) := by
  rintro ⟨rfl, rfl⟩
  rcases ((Affine.nonsingular_iff' _ _).1 hn).2 with h1 | h1
  · exact h1 (by linear_combination h.dX)
  · exact h1 h.aux_sym_5730

lemma aux_ne_zero_lem_1075 (h : weierstrass_aux E x₀ y₀) {x y : L}
    (hn : E.toAffine.Nonsingular x y) : x - x₀ ≠ 0 := by
  intro hu
  have hs := (aux_iff_lem_729 h x y).1 hn.1
  have aux_sym_6589 : (y - y₀) ^ 2 = 0 := by rw [hu] at hs; linear_combination hs
  exact aux_eq_lem_8865 h hn
    ⟨sub_eq_zero.1 hu, sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 aux_sym_6589)⟩

def aux_decl_484 (x₀ y₀ γ x y : L) : L := (y - y₀) - γ * (x - x₀)

lemma aux_eq_lem_11861 (h : weierstrass_aux E x₀ y₀) {α β : L} (hsum : α + β = -E.a₁)
    (x y : L) : aux_decl_484 x₀ y₀ α x (E.toAffine.negY x y) = -aux_decl_484 x₀ y₀ β x y := by
  simp only [aux_decl_484, Affine.negY]
  linear_combination -h.aux_sym_5730 - (x - x₀) * hsum

lemma aux_eq_lem_4351 (h : weierstrass_aux E x₀ y₀) {α β : L} (hsum : α + β = -E.a₁)
    (aux_sym_8200 : α * β = -(E.a₂ + 3 * x₀)) {x y : L} (hxy : E.toAffine.Equation x y) :
    aux_decl_484 x₀ y₀ α x y * aux_decl_484 x₀ y₀ β x y = (x - x₀) ^ 3 := by
  have hs := (aux_iff_lem_729 h x y).1 hxy
  simp only [aux_decl_484]
  linear_combination hs - (x - x₀) * (y - y₀) * hsum + (x - x₀) ^ 2 * aux_sym_8200

lemma aux_ne_zero_lem_639 (h : weierstrass_aux E x₀ y₀) {α β : L} (hsum : α + β = -E.a₁)
    (aux_sym_8200 : α * β = -(E.a₂ + 3 * x₀)) {x y : L} (hn : E.toAffine.Nonsingular x y) :
    aux_decl_484 x₀ y₀ α x y ≠ 0 ∧ aux_decl_484 x₀ y₀ β x y ≠ 0 := by
  have hm := aux_eq_lem_4351 h hsum aux_sym_8200 hn.1
  have hu := aux_ne_zero_lem_1075 h hn
  have h3 : (x - x₀) ^ 3 ≠ 0 := pow_ne_zero 3 hu
  rw [← hm] at h3
  exact ⟨left_ne_zero_of_mul h3, right_ne_zero_of_mul h3⟩

lemma aux_eq_lem_9158 (h : weierstrass_aux E x₀ y₀) {x₁ y₁ x₂ y₂ ℓ : L}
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
  · linear_combination H1 - H0 - h.dX - ℓ * h.aux_sym_5730
  · linear_combination -H0 + h.eqn + (y₁ - y₀ - ℓ * (x₁ - x₀)) * h.aux_sym_5730

lemma aux_lem_18367 (h : weierstrass_aux E x₀ y₀) {x₁ y₁ x₂ y₂ ℓ γ : L}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) (hℓ : ℓ = E.toAffine.slope x₁ x₂ y₁ y₂)
    (hγ : γ ^ 2 + E.a₁ * γ - (E.a₂ + 3 * x₀) = 0) :
    aux_decl_484 x₀ y₀ γ x₁ y₁ * aux_decl_484 x₀ y₀ γ x₂ y₂ *
        aux_decl_484 x₀ y₀ γ (E.toAffine.addX x₁ x₂ ℓ) (E.toAffine.negAddY x₁ x₂ y₁ ℓ) =
      (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 3 := by
  obtain ⟨aux_sym_7560, aux_sym_5187, h_step_9279⟩ := aux_eq_lem_9158 h h₁ h₂ hxy hℓ
  simp only [aux_decl_484, Affine.negAddY, Affine.addX] at *
  linear_combination
    ((y₁ - y₀ - γ * (x₁ - x₀)) * (ℓ * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₁) + y₁ - y₀ -
      γ * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₀))) * aux_sym_7560 +
    (ℓ - γ) ^ 3 * h_step_9279 + (ℓ - γ) ^ 2 * (y₁ - y₀ - ℓ * (x₁ - x₀)) * aux_sym_5187 +
    (ℓ - γ) * (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 2 * hγ

lemma aux_lem_6254 (h : weierstrass_aux E x₀ y₀) {x₁ y₁ x₂ y₂ ℓ α : L}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) (hℓ : ℓ = E.toAffine.slope x₁ x₂ y₁ y₂)
    (hsum : α + α = -E.a₁) (aux_sym_8200 : α * α = -(E.a₂ + 3 * x₀)) :
    (x₁ - x₀) * aux_decl_484 x₀ y₀ α x₂ y₂ *
        aux_decl_484 x₀ y₀ α (E.toAffine.addX x₁ x₂ ℓ) (E.toAffine.negAddY x₁ x₂ y₁ ℓ) +
      (x₂ - x₀) * aux_decl_484 x₀ y₀ α x₁ y₁ *
        aux_decl_484 x₀ y₀ α (E.toAffine.addX x₁ x₂ ℓ) (E.toAffine.negAddY x₁ x₂ y₁ ℓ) +
      (E.toAffine.addX x₁ x₂ ℓ - x₀) * aux_decl_484 x₀ y₀ α x₁ y₁ * aux_decl_484 x₀ y₀ α x₂ y₂ =
    0 := by
  obtain ⟨aux_sym_7560, aux_sym_5187, h_step_9279⟩ := aux_eq_lem_9158 h h₁ h₂ hxy hℓ
  simp only [aux_decl_484, Affine.negAddY, Affine.addX] at *
  linear_combination
    ((x₁ - x₀) * (ℓ * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₁) + y₁ - y₀ -
      α * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₀)) +
      (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₀) * (y₁ - y₀ - α * (x₁ - x₀))) * aux_sym_7560 +
    3 * (ℓ - α) ^ 2 * h_step_9279 + 2 * (ℓ - α) * (y₁ - y₀ - ℓ * (x₁ - x₀)) * aux_sym_5187 +
    (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 2 * ((2 * α - ℓ) * hsum - aux_sym_8200)

end complexNormLogDef_6

section h_step_52552

variable {L : Type*} [Field L] {E : WeierstrassCurve L} {x₀ y₀ α β : L}

noncomputable def auxDef_8944 (x₀ y₀ α β : L) : E.toAffine.Point → L
  | .zero => 1
  | .some x y _ => aux_decl_484 x₀ y₀ α x y / aux_decl_484 x₀ y₀ β x y

noncomputable def auxDef_2328 (x₀ y₀ α : L) : E.toAffine.Point → L
  | .zero => 0
  | .some x y _ => (x - x₀) / aux_decl_484 x₀ y₀ α x y

lemma aux_ne_zero_lem_869 (h : weierstrass_aux E x₀ y₀) (hsum : α + β = -E.a₁)
    (aux_sym_8200 : α * β = -(E.a₂ + 3 * x₀)) (P : E.toAffine.Point) : auxDef_8944 x₀ y₀ α β P ≠ 0 := by
  rcases P with _ | ⟨x, y, hn⟩
  · exact one_ne_zero
  · exact div_ne_zero (aux_ne_zero_lem_639 h hsum aux_sym_8200 hn).1
      (aux_ne_zero_lem_639 h hsum aux_sym_8200 hn).2

lemma aux_eq_lem_11488 (h : weierstrass_aux E x₀ y₀) (hsum : α + β = -E.a₁)
    (aux_sym_8200 : α * β = -(E.a₂ + 3 * x₀)) (P Q : E.toAffine.Point) :
    auxDef_8944 x₀ y₀ α β (P + Q) = auxDef_8944 x₀ y₀ α β P * auxDef_8944 x₀ y₀ α β Q := by
  have hα : α ^ 2 + E.a₁ * α - (E.a₂ + 3 * x₀) = 0 := by linear_combination α * hsum - aux_sym_8200
  have hβ : β ^ 2 + E.a₁ * β - (E.a₂ + 3 * x₀) = 0 := by linear_combination β * hsum - aux_sym_8200
  have hsum' : β + α = -E.a₁ := by linear_combination hsum
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (mul_one _).symm
  · obtain ⟨hα₂, h_step_44594⟩ := aux_ne_zero_lem_639 h hsum aux_sym_8200 h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      obtain ⟨rfl, rfl⟩ := hxy
      show (1 : L) = _
      simp only [auxDef_8944]
      rw [aux_eq_lem_11861 h hsum, aux_eq_lem_11861 h hsum']
      field_simp
    · rw [Affine.Point.add_some hxy]
      simp only [auxDef_8944]
      obtain ⟨hα₁, hβ₁⟩ := aux_ne_zero_lem_639 h hsum aux_sym_8200 h₁
      obtain ⟨hα₃, h_step_180⟩ := aux_ne_zero_lem_639 h hsum aux_sym_8200 (Affine.nonsingular_add h₁ h₂ hxy)
      have hA := aux_lem_18367 h h₁.1 h₂.1 hxy rfl hα
      have hB := aux_lem_18367 h h₁.1 h₂.1 hxy rfl hβ
      simp only [Affine.addY] at hα₃ h_step_180 ⊢
      rw [aux_eq_lem_11861 h hsum] at hα₃ ⊢
      rw [aux_eq_lem_11861 h hsum'] at h_step_180 ⊢
      rw [div_mul_div_comm, div_eq_div_iff h_step_180 (mul_ne_zero hβ₁ h_step_44594)]
      linear_combination hA - hB

lemma aux_eq_lem_14631 (h : weierstrass_aux E x₀ y₀) (hsum : α + α = -E.a₁)
    (aux_sym_8200 : α * α = -(E.a₂ + 3 * x₀)) (P Q : E.toAffine.Point) :
    auxDef_2328 x₀ y₀ α (P + Q) = auxDef_2328 x₀ y₀ α P + auxDef_2328 x₀ y₀ α Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact (zero_add _).symm
  · exact (zero_add _).symm
  · exact (add_zero _).symm
  · obtain ⟨hα₂, -⟩ := aux_ne_zero_lem_639 h hsum aux_sym_8200 h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      obtain ⟨rfl, rfl⟩ := hxy
      show (0 : L) = _
      simp only [auxDef_2328]
      rw [aux_eq_lem_11861 h hsum, div_neg, neg_add_cancel]
    · rw [Affine.Point.add_some hxy]
      simp only [auxDef_2328]
      obtain ⟨hα₁, -⟩ := aux_ne_zero_lem_639 h hsum aux_sym_8200 h₁
      obtain ⟨hα₃, -⟩ := aux_ne_zero_lem_639 h hsum aux_sym_8200 (Affine.nonsingular_add h₁ h₂ hxy)
      have hS := aux_lem_6254 h h₁.1 h₂.1 hxy rfl hsum aux_sym_8200
      simp only [Affine.addY] at hα₃ ⊢
      rw [aux_eq_lem_11861 h hsum] at hα₃ ⊢
      rw [div_add_div _ _ hα₁ hα₂, div_eq_div_iff hα₃ (mul_ne_zero hα₁ hα₂)]
      linear_combination hS

noncomputable def auxDef_1436 (h : weierstrass_aux E x₀ y₀) (hsum : α + β = -E.a₁)
    (aux_sym_8200 : α * β = -(E.a₂ + 3 * x₀)) : E.toAffine.Point →+ Additive Lˣ where
  toFun P := Additive.ofMul (Units.mk0 (auxDef_8944 x₀ y₀ α β P) (aux_ne_zero_lem_869 h hsum aux_sym_8200 P))
  map_zero' := by
    show Additive.ofMul _ = Additive.ofMul 1
    congr 1
    ext
    rfl
  map_add' P Q := by
    show Additive.ofMul _ = Additive.ofMul (_ * _)
    congr 1
    ext
    exact aux_eq_lem_11488 h hsum aux_sym_8200 P Q

noncomputable def auxDef_910 (h : weierstrass_aux E x₀ y₀) (hsum : α + α = -E.a₁)
    (aux_sym_8200 : α * α = -(E.a₂ + 3 * x₀)) : E.toAffine.Point →+ L where
  toFun := auxDef_2328 x₀ y₀ α
  map_zero' := rfl
  map_add' := aux_eq_lem_14631 h hsum aux_sym_8200

lemma aux_eq_lem_6044 (h : weierstrass_aux E x₀ y₀) (hsum : α + β = -E.a₁)
    (aux_sym_8200 : α * β = -(E.a₂ + 3 * x₀)) (z : ℤ) (P : E.toAffine.Point) :
    auxDef_8944 x₀ y₀ α β (z • P) = auxDef_8944 x₀ y₀ α β P ^ z := by
  show ((Additive.toMul (auxDef_1436 h hsum aux_sym_8200 (z • P)) : Lˣ) : L) =
    ((Additive.toMul (auxDef_1436 h hsum aux_sym_8200 P) : Lˣ) : L) ^ z
  rw [map_zsmul, toMul_zsmul, Units.val_zpow_eq_zpow_val]

lemma aux_eq_lem_16027 (h : weierstrass_aux E x₀ y₀) (hsum : α + α = -E.a₁)
    (aux_sym_8200 : α * α = -(E.a₂ + 3 * x₀)) (z : ℤ) (P : E.toAffine.Point) :
    auxDef_2328 x₀ y₀ α (z • P) = z * auxDef_2328 x₀ y₀ α P := by
  show auxDef_910 h hsum aux_sym_8200 (z • P) = z * auxDef_910 h hsum aux_sym_8200 P
  rw [map_zsmul, zsmul_eq_mul]

lemma aux_eq_zero_lem_187 (h : weierstrass_aux E x₀ y₀) (aux_sym_8036 : α ≠ β)
    (P : E.toAffine.Point) (hP : auxDef_8944 x₀ y₀ α β P = 1) : P = 0 := by
  rcases P with _ | ⟨x, y, hn⟩
  · rfl
  · exfalso
    simp only [auxDef_8944] at hP
    have hβ : aux_decl_484 x₀ y₀ β x y ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hP
      exact zero_ne_one hP
    have he := (div_eq_one_iff_eq hβ).1 hP
    simp only [aux_decl_484] at he
    have hm : (β - α) * (x - x₀) = 0 := by linear_combination he
    rcases mul_eq_zero.1 hm with h1 | h1
    · exact aux_sym_8036 (sub_eq_zero.1 h1).symm
    · exact aux_ne_zero_lem_1075 h hn h1

lemma aux_eq_zero_lem_510 (h : weierstrass_aux E x₀ y₀) (hsum : α + α = -E.a₁)
    (aux_sym_8200 : α * α = -(E.a₂ + 3 * x₀)) (P : E.toAffine.Point) (hP : auxDef_2328 x₀ y₀ α P = 0) :
    P = 0 := by
  rcases P with _ | ⟨x, y, hn⟩
  · rfl
  · exfalso
    simp only [auxDef_2328] at hP
    rcases div_eq_zero_iff.1 hP with h1 | h1
    · exact aux_ne_zero_lem_1075 h hn h1
    · exact (aux_ne_zero_lem_639 h hsum aux_sym_8200 hn).1 h1

lemma aux_eq_lem_1717 (P : E.toAffine.Point) :
    auxDef_8944 x₀ y₀ β α P = (auxDef_8944 x₀ y₀ α β P)⁻¹ := by
  rcases P with _ | ⟨x, y, hn⟩
  · exact inv_one.symm
  · exact (inv_div _ _).symm

end h_step_52552

end AuxNs3019.WeierstrassPolyNs2
