module

public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank15

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

section Change

variable {F : Type} [Field F] (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F)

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

open Classical in
private lemma aux_eq_lem_13772 [DecidableEq F] (P Q : W.toAffine.Point) :
    auxDef_1157 W C (P + Q) = auxDef_1157 W C P + auxDef_1157 W C Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · change auxDef_1157 W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    refine (Affine.Point.add_of_Y_eq (congrArg (auxDef_1997 C) hxy.1) ?_).symm
    rw [aux_lem_29644, hxy.2, hxy.1]
  · have hxy' : ¬(auxDef_1997 C x₁ = auxDef_1997 C x₂ ∧ auxDef_7176 C x₁ y₁ =
        (C • W).toAffine.negY (auxDef_1997 C x₂) (auxDef_7176 C x₂ y₂)) := by
      rintro ⟨hx, hy⟩
      obtain rfl := aux_sym_6493 C hx
      rw [aux_lem_29644] at hy
      exact hxy ⟨rfl, aux_sym_10628 C hy⟩
    change auxDef_1157 W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq, aux_lem_16603 W C h₁.1 h₂.1 hxy, aux_lem_20945,
      aux_lem_30416]
    exact ⟨rfl, rfl⟩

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
  change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  exact ⟨hX, hY⟩


variable {W C}

private def auxDef_7842 {E : WeierstrassCurve F} (h : C • W = E) :
    W.toAffine.Point → E.toAffine.Point
  | .zero => .zero
  | .some x y hn => .some (auxDef_1997 C x) (auxDef_7176 C x y)
      (h ▸ (aux_iff_lem_668 W C x y).mpr hn)

private lemma aux_eq_lem_1534 (P : W.toAffine.Point) :
    auxDef_7842 (rfl : C • W = C • W) P = auxDef_1157 W C P := by
  cases P <;> rfl

open Classical in
private lemma aux_eq_lem_8347 {E : WeierstrassCurve F} (h : C • W = E)
    (P Q : W.toAffine.Point) : auxDef_7842 h (P + Q) = auxDef_7842 h P + auxDef_7842 h Q := by
  subst h
  simp only [aux_eq_lem_1534]
  exact aux_eq_lem_13772 W C P Q

private lemma bijective_of_weierstrass_lem {E : WeierstrassCurve F} (h : C • W = E) :
    Function.Bijective (auxDef_7842 h) := by
  subst h
  have he : auxDef_7842 (rfl : C • W = C • W) = auxDef_1157 W C := funext aux_eq_lem_1534
  rw [he]
  exact ⟨aux_injective_lem_352 W C, aux_surjective_lem_40 W C⟩

open Classical in
private noncomputable def auxDef_8654 {E : WeierstrassCurve F} (h : C • W = E) :
    W.toAffine.Point ≃+ E.toAffine.Point :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (auxDef_7842 h) (aux_eq_lem_8347 h)) (bijective_of_weierstrass_lem h)

private lemma eq_of_weierstrass_lem_88 {E : WeierstrassCurve F} (h : C • W = E) (P : W.toAffine.Point)
    (hP : P ≠ 0) : (auxDef_7842 h P).xRep 0 = auxDef_1997 C (P.xRep 0) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y hn => rfl

private lemma eq_of_weierstrass_lem_37 {E : WeierstrassCurve F} (h : C • W = E) (x : F) :
    aux_sym_6085 E (auxDef_1997 C x) = ((C.u⁻¹ : Fˣ) : F) ^ 6 * aux_sym_6085 W x := by
  subst h
  simp only [aux_sym_6085, variableChange_b₂, variableChange_b₄, variableChange_b₆, auxDef_1997]
  ring

private lemma eq_of_weierstrass_lem_2 {E : WeierstrassCurve F} (h : C • W = E) :
    E.Δ = ((C.u⁻¹ : Fˣ) : F) ^ 12 * W.Δ := by
  subst h
  exact variableChange_Δ W C

open Classical in
private lemma aux_sym_7082 {E : WeierstrassCurve F} (h : C • W = E)
    (p : ℕ) (T : W.toAffine.Point) (hT : addOrderOf T = p) :
    weierstrassFinsetProdDef E p (auxDef_7842 h T) = weierstrassFinsetProdDef W p T := by
  have aux_sym_6589 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have hk : ∀ k ∈ Finset.Ico 1 p, aux_sym_6085 E ((k • auxDef_7842 h T).xRep 0) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * aux_sym_6085 W ((k • T).xRep 0) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have aux_sym_8036 : k • T ≠ 0 := fun h0 ↦ by
      have := addOrderOf_le_of_nsmul_eq_zero (by omega) h0
      omega
    have hmul : k • auxDef_7842 h T = auxDef_7842 h (k • T) :=
      (map_nsmul (auxDef_8654 h) k T).symm
    rw [hmul, eq_of_weierstrass_lem_88 h _ aux_sym_8036, eq_of_weierstrass_lem_37 h]
  unfold weierstrassFinsetProdDef
  rw [Finset.prod_congr rfl hk, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
    eq_of_weierstrass_lem_2 h, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  have h12 : ((C.u⁻¹ : Fˣ) : F) ^ (6 * ((p - 1) * 2)) = ((C.u⁻¹ : Fˣ) : F) ^ (12 * (p - 1)) := by
    ring_nf
  rw [h12, mul_div_mul_left _ _ (pow_ne_zero _ aux_sym_6589)]


private lemma aux_sym_4119 {E : WeierstrassCurve F} {C' : VariableChange F}
    (h : C • W = E) (h' : C' • W = E) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hc₄ : W.c₄ ≠ 0) (h_step_48336 : W.c₆ ≠ 0) :
    (∀ P, auxDef_7842 h' P = auxDef_7842 h P) ∨ ∀ P, auxDef_7842 h' P = -auxDef_7842 h P := by
  subst h
  have aux_sym_6589 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have aux_sym_755 := congrArg WeierstrassCurve.c₄ h'
  have aux_sym_8197 := congrArg WeierstrassCurve.c₆ h'
  have e1 := congrArg WeierstrassCurve.a₁ h'
  have e2 := congrArg WeierstrassCurve.a₂ h'
  have aux_sym_7858 := congrArg WeierstrassCurve.a₃ h'
  rw [variableChange_c₄, variableChange_c₄] at aux_sym_755
  rw [variableChange_c₆, variableChange_c₆] at aux_sym_8197
  rw [variableChange_a₁, variableChange_a₁] at e1
  rw [variableChange_a₂, variableChange_a₂] at e2
  rw [variableChange_a₃, variableChange_a₃] at aux_sym_7858
  have aux_sym_9157 := mul_right_cancel₀ hc₄ aux_sym_755
  have aux_sym_2362 := mul_right_cancel₀ h_step_48336 aux_sym_8197
  have f2 : ((C.u⁻¹ : Fˣ) : F) ^ 4 *
      (((C'.u⁻¹ : Fˣ) : F) ^ 2 - ((C.u⁻¹ : Fˣ) : F) ^ 2) = 0 := by
    linear_combination aux_sym_2362 - ((C'.u⁻¹ : Fˣ) : F) ^ 2 * aux_sym_9157
  have hsq : (((C'.u⁻¹ : Fˣ) : F) - ((C.u⁻¹ : Fˣ) : F)) *
      (((C'.u⁻¹ : Fˣ) : F) + ((C.u⁻¹ : Fˣ) : F)) = 0 := by
    linear_combination (mul_eq_zero.mp f2).resolve_left (pow_ne_zero 4 aux_sym_6589)
  rcases mul_eq_zero.mp hsq with hm | hp
  · left
    have h_step_51869 : ((C'.u⁻¹ : Fˣ) : F) = ((C.u⁻¹ : Fˣ) : F) := sub_eq_zero.mp hm
    rw [h_step_51869] at e1 e2 aux_sym_7858
    have hs : C'.s = C.s := by
      have : ((C.u⁻¹ : Fˣ) : F) * (2 * (C'.s - C.s)) = 0 := by linear_combination e1
      simpa [aux_sym_6589, h2, sub_eq_zero] using this
    rw [hs] at e2
    have hr : C'.r = C.r := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 2 * (3 * (C'.r - C.r)) = 0 := by linear_combination e2
      simpa [aux_sym_6589, h3, sub_eq_zero] using this
    rw [hr] at aux_sym_7858
    have ht : C'.t = C.t := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 3 * (2 * (C'.t - C.t)) = 0 := by linear_combination aux_sym_7858
      simpa [aux_sym_6589, h2, sub_eq_zero] using this
    intro P
    cases P with
    | zero => rfl
    | some x y hn =>
      change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
      rw [Affine.Point.some.injEq]
      simp only [auxDef_1997, auxDef_7176]
      rw [h_step_51869, hs, hr, ht]
      exact ⟨rfl, rfl⟩
  · right
    have h_step_48820 : ((C'.u⁻¹ : Fˣ) : F) = -((C.u⁻¹ : Fˣ) : F) := eq_neg_of_add_eq_zero_left hp
    rw [h_step_48820] at e1 e2 aux_sym_7858
    have hs : C'.s + C.s + W.a₁ = 0 := by
      have : ((C.u⁻¹ : Fˣ) : F) * (2 * (C'.s + C.s + W.a₁)) = 0 := by linear_combination -e1
      simpa [aux_sym_6589, h2] using this
    have hr : C'.r = C.r := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 2 * (3 * (C'.r - C.r)) = 0 := by
        linear_combination e2 + ((C.u⁻¹ : Fˣ) : F) ^ 2 * (C'.s - C.s) * hs
      simpa [aux_sym_6589, h3, sub_eq_zero] using this
    rw [hr] at aux_sym_7858
    have ht : C'.t + C.t + W.a₃ + C.r * W.a₁ = 0 := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 3 * (2 * (C'.t + C.t + W.a₃ + C.r * W.a₁)) = 0 := by
        linear_combination -aux_sym_7858
      simpa [aux_sym_6589, h2] using this
    intro P
    cases P with
    | zero => rfl
    | some x y hn =>
      change Affine.Point.some _ _ _ = -Affine.Point.some _ _ _
      rw [Affine.Point.neg_some, Affine.Point.some.injEq, aux_lem_29644]
      simp only [auxDef_1997, auxDef_7176, Affine.negY]
      rw [h_step_48820, hr]
      constructor
      · ring
      · linear_combination ((C.u⁻¹ : Fˣ) : F) ^ 3 * (x - C.r) * hs +
          ((C.u⁻¹ : Fˣ) : F) ^ 3 * ht

end Change

private lemma aux_eq_lem_7931 {K : Type} [Field K] (j : K) (h : j - 1728 ≠ 0) :
    (aux_sym_10399 j).Δ = j ^ 2 / (j - 1728) ^ 3 := by
  simp only [aux_sym_10399, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  field_simp
  ring

private lemma aux_eq_lem_4870 {K : Type} [Field K] (j : K) (h : j - 1728 ≠ 0) :
    (aux_sym_10399 j).c₄ = j / (j - 1728) := by
  simp only [aux_sym_10399, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  field_simp
  ring

section Galois

variable {F : Type} [Field F]

private lemma alg_hom_eq_of_weierstrass_lem_7 (V : WeierstrassCurve F) :
    V.baseChange (AlgebraicClosure F) = V.map (algebraMap F (AlgebraicClosure F)) := rfl

private lemma aux_sym_2553 {W N : WeierstrassCurve F} {C : VariableChange (AlgebraicClosure F)}
    (h : C • W.baseChange (AlgebraicClosure F) = N.baseChange (AlgebraicClosure F))
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    C.map ((σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) :
      AlgebraicClosure F →+* AlgebraicClosure F) • W.baseChange (AlgebraicClosure F) =
        N.baseChange (AlgebraicClosure F) := by
  rw [← map_baseChange W (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F), map_variableChange,
    h, map_baseChange]

private lemma eq_of_weierstrass_alg_hom_lem_9 {W N : WeierstrassCurve F}
    {C : VariableChange (AlgebraicClosure F)}
    (h : C • W.baseChange (AlgebraicClosure F) = N.baseChange (AlgebraicClosure F))
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : auxDef_4766 W) :
    aux_sym_5431 N σ (auxDef_7842 h P) = auxDef_7842 (aux_sym_2553 h σ) (aux_sym_5431 W σ P) := by
  cases P with
  | zero => rfl
  | some x y hn =>
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    simp [auxDef_1997, auxDef_7176, VariableChange.map]

end Galois

theorem aux_lem_7851 : weierstrassNumberFieldDef_3 := by
  classical
  intro F _ _ W hΔ hj0 hj1
  have hd : aux_sym_4971 W - 1728 ≠ 0 := sub_ne_zero.mpr hj1
  have h_step_14679 : (aux_sym_10399 (aux_sym_4971 W)).Δ ≠ 0 := by
    rw [aux_eq_lem_7931 _ hd]
    exact div_ne_zero (pow_ne_zero 2 hj0) (pow_ne_zero 3 hd)
  have h_step_19525 : aux_sym_4971 (aux_sym_10399 (aux_sym_4971 W)) = aux_sym_4971 W := by
    change (aux_sym_10399 (aux_sym_4971 W)).c₄ ^ 3 / (aux_sym_10399 (aux_sym_4971 W)).Δ = aux_sym_4971 W
    rw [aux_eq_lem_4870 _ hd, aux_eq_lem_7931 _ hd]
    field_simp
  refine ⟨h_step_14679, h_step_19525, ?_⟩
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have h_step_8279 : W.c₄ ≠ 0 := fun h ↦ hj0 (by simp [aux_sym_4971, h])
  have h_step_46974 : W.c₆ ≠ 0 := fun h ↦ hj1 (by
    have hr := W.c_relation
    rw [h] at hr
    unfold aux_sym_4971
    field_simp
    linear_combination -hr)
  have : (W.baseChange (AlgebraicClosure F)).IsElliptic :=
    ⟨by rw [alg_hom_eq_of_weierstrass_lem_7, map_Δ]; exact ((map_ne_zero _).mpr hΔ).isUnit⟩
  have : ((aux_sym_10399 (aux_sym_4971 W)).baseChange (AlgebraicClosure F)).IsElliptic :=
    ⟨by rw [alg_hom_eq_of_weierstrass_lem_7, map_Δ]; exact ((map_ne_zero _).mpr h_step_14679).isUnit⟩
  have h_step_39851 : (W.baseChange (AlgebraicClosure F)).j =
      ((aux_sym_10399 (aux_sym_4971 W)).baseChange (AlgebraicClosure F)).j := by
    have key : ∀ V : WeierstrassCurve F, ∀ _ : (V.baseChange (AlgebraicClosure F)).IsElliptic,
        (V.baseChange (AlgebraicClosure F)).j = algebraMap F (AlgebraicClosure F) (aux_sym_4971 V) := by
      intro V _
      simp only [WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ']
      rw [alg_hom_eq_of_weierstrass_lem_7, map_Δ, map_c₄, aux_sym_4971, div_eq_inv_mul, map_mul, map_inv₀, map_pow]
    rw [key W inferInstance, key _ inferInstance, h_step_19525]
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq _ _ h_step_39851
  have h_step_6075 : (W.baseChange (AlgebraicClosure F)).c₄ ≠ 0 := by
    rw [alg_hom_eq_of_weierstrass_lem_7, map_c₄]; exact (map_ne_zero _).mpr h_step_8279
  have h_step_35710 : (W.baseChange (AlgebraicClosure F)).c₆ ≠ 0 := by
    rw [alg_hom_eq_of_weierstrass_lem_7, map_c₆]; exact (map_ne_zero _).mpr h_step_46974
  refine ⟨auxDef_8654 hC, fun σ ↦ ?_, fun p T hT ↦ (aux_sym_7082 hC p T hT).symm⟩
  rcases aux_sym_4119 hC (aux_sym_2553 hC σ) two_ne_zero three_ne_zero h_step_6075 h_step_35710
    with hs | hs
  · refine ⟨1, Or.inl rfl, fun P ↦ ?_⟩
    rw [one_smul]
    change auxDef_7842 hC (aux_sym_5431 W σ P) = aux_sym_5431 _ σ (auxDef_7842 hC P)
    rw [eq_of_weierstrass_alg_hom_lem_9 hC σ, hs]
  · refine ⟨-1, Or.inr rfl, fun P ↦ ?_⟩
    rw [neg_one_zsmul]
    change auxDef_7842 hC (aux_sym_5431 W σ P) = -aux_sym_5431 _ σ (auxDef_7842 hC P)
    rw [eq_of_weierstrass_alg_hom_lem_9 hC σ, hs, neg_neg]

end AuxNs3019
