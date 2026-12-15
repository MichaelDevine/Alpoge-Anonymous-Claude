module

public import Proofs.AbelianHeights.CorollariesPrimeSpectrum64

@[expose] public section

namespace Corollaries

open WeierstrassCurve

section Change

variable {F : Type} [Field F] (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F)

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

open Classical in
private lemma abelian_heights_eq_lem_2656 [DecidableEq F] (P Q : W.toAffine.Point) :
    absDef_66 W C (P + Q) = absDef_66 W C P + absDef_66 W C Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · change absDef_66 W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    refine (Affine.Point.add_of_Y_eq (congrArg (abelianHeightsDef_142 C) hxy.1) ?_).symm
    rw [abelian_heights_eq_lem_2876, hxy.2, hxy.1]
  · have hxy' : ¬(abelianHeightsDef_142 C x₁ = abelianHeightsDef_142 C x₂ ∧ abelianHeightsDef_454 C x₁ y₁ =
        (C • W).toAffine.negY (abelianHeightsDef_142 C x₂) (abelianHeightsDef_454 C x₂ y₂)) := by
      rintro ⟨hx, hy⟩
      obtain rfl := abelian_heights_eq_lem_1890 C hx
      rw [abelian_heights_eq_lem_2876] at hy
      exact hxy ⟨rfl, abelian_heights_eq_lem_3130 C hy⟩
    change absDef_66 W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq, abelian_heights_eq_lem_1622 W C h₁.1 h₂.1 hxy, abelian_heights_eq_lem_2036,
      abelian_heights_eq_lem_2964]
    exact ⟨rfl, rfl⟩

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
  change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  exact ⟨hX, hY⟩


variable {W C}

private def schemesCurvesDef_512 {E : WeierstrassCurve F} (h : C • W = E) :
    W.toAffine.Point → E.toAffine.Point
  | .zero => .zero
  | .some x y hn => .some (abelianHeightsDef_142 C x) (abelianHeightsDef_454 C x y)
      (h ▸ (abelian_heights_iff_lem_54 W C x y).mpr hn)

private lemma abelian_heights_eq_lem_256 (P : W.toAffine.Point) :
    schemesCurvesDef_512 (rfl : C • W = C • W) P = absDef_66 W C P := by
  cases P <;> rfl

open Classical in
private lemma abelian_heights_eq_lem_1642 {E : WeierstrassCurve F} (h : C • W = E)
    (P Q : W.toAffine.Point) : schemesCurvesDef_512 h (P + Q) = schemesCurvesDef_512 h P + schemesCurvesDef_512 h Q := by
  subst h
  simp only [abelian_heights_eq_lem_256]
  exact abelian_heights_eq_lem_2656 W C P Q

private lemma bij_prop_lem_46 {E : WeierstrassCurve F} (h : C • W = E) :
    Function.Bijective (schemesCurvesDef_512 h) := by
  subst h
  have he : schemesCurvesDef_512 (rfl : C • W = C • W) = absDef_66 W C := funext abelian_heights_eq_lem_256
  rw [he]
  exact ⟨inj_prop_lem_224 W C, surj_prop_lem_48 W C⟩

open Classical in
private noncomputable def polynomialRingsDef_796 {E : WeierstrassCurve F} (h : C • W = E) :
    W.toAffine.Point ≃+ E.toAffine.Point :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (schemesCurvesDef_512 h) (abelian_heights_eq_lem_1642 h)) (bij_prop_lem_46 h)

private lemma abelian_heights_eq_lem_2988 {E : WeierstrassCurve F} (h : C • W = E) (P : W.toAffine.Point)
    (hP : P ≠ 0) : (schemesCurvesDef_512 h P).xRep 0 = abelianHeightsDef_142 C (P.xRep 0) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y hn => rfl

private lemma abelian_heights_eq_lem_1190 {E : WeierstrassCurve F} (h : C • W = E) (x : F) :
    twoCubic E (abelianHeightsDef_142 C x) = ((C.u⁻¹ : Fˣ) : F) ^ 6 * twoCubic W x := by
  subst h
  simp only [twoCubic, variableChange_b₂, variableChange_b₄, variableChange_b₆, abelianHeightsDef_142]
  ring

private lemma abelian_heights_eq_lem_86 {E : WeierstrassCurve F} (h : C • W = E) :
    E.Δ = ((C.u⁻¹ : Fˣ) : F) ^ 12 * W.Δ := by
  subst h
  exact variableChange_Δ W C

open Classical in
private lemma abelian_heights_eq_lem_2064 {E : WeierstrassCurve F} (h : C • W = E)
    (p : ℕ) (T : W.toAffine.Point) (hT : addOrderOf T = p) :
    abelianHeightsDef_502 E p (schemesCurvesDef_512 h T) = abelianHeightsDef_502 W p T := by
  have core_arithmetic_eq_lem_15176 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have hk : ∀ k ∈ Finset.Ico 1 p, twoCubic E ((k • schemesCurvesDef_512 h T).xRep 0) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * twoCubic W ((k • T).xRep 0) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have coeff_ne_zero_of_val_lem : k • T ≠ 0 := fun h0 ↦ by
      have := addOrderOf_le_of_nsmul_eq_zero (by omega) h0
      omega
    have hmul : k • schemesCurvesDef_512 h T = schemesCurvesDef_512 h (k • T) :=
      (map_nsmul (polynomialRingsDef_796 h) k T).symm
    rw [hmul, abelian_heights_eq_lem_2988 h _ coeff_ne_zero_of_val_lem, abelian_heights_eq_lem_1190 h]
  unfold abelianHeightsDef_502
  rw [Finset.prod_congr rfl hk, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
    abelian_heights_eq_lem_86 h, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  have h12 : ((C.u⁻¹ : Fˣ) : F) ^ (6 * ((p - 1) * 2)) = ((C.u⁻¹ : Fˣ) : F) ^ (12 * (p - 1)) := by
    ring_nf
  rw [h12, mul_div_mul_left _ _ (pow_ne_zero _ core_arithmetic_eq_lem_15176)]


private lemma abelian_heights_eq_lem_1198 {E : WeierstrassCurve F} {C' : VariableChange F}
    (h : C • W = E) (h' : C' • W = E) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hc₄ : W.c₄ ≠ 0) (h_ne_zero_hyp_1800 : W.c₆ ≠ 0) :
    (∀ P, schemesCurvesDef_512 h' P = schemesCurvesDef_512 h P) ∨ ∀ P, schemesCurvesDef_512 h' P = -schemesCurvesDef_512 h P := by
  subst h
  have core_arithmetic_eq_lem_15176 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have matrix_linear_eq_lem_662 := congrArg WeierstrassCurve.c₄ h'
  have core_arithmetic_eq_lem_18972 := congrArg WeierstrassCurve.c₆ h'
  have e1 := congrArg WeierstrassCurve.a₁ h'
  have e2 := congrArg WeierstrassCurve.a₂ h'
  have matrix_linear_eq_lem_9940 := congrArg WeierstrassCurve.a₃ h'
  rw [variableChange_c₄, variableChange_c₄] at matrix_linear_eq_lem_662
  rw [variableChange_c₆, variableChange_c₆] at core_arithmetic_eq_lem_18972
  rw [variableChange_a₁, variableChange_a₁] at e1
  rw [variableChange_a₂, variableChange_a₂] at e2
  rw [variableChange_a₃, variableChange_a₃] at matrix_linear_eq_lem_9940
  have linear_recurrence_eq_lem_836 := mul_right_cancel₀ hc₄ matrix_linear_eq_lem_662
  have linear_recurrence_iff_lem_14 := mul_right_cancel₀ h_ne_zero_hyp_1800 core_arithmetic_eq_lem_18972
  have f2 : ((C.u⁻¹ : Fˣ) : F) ^ 4 *
      (((C'.u⁻¹ : Fˣ) : F) ^ 2 - ((C.u⁻¹ : Fˣ) : F) ^ 2) = 0 := by
    linear_combination linear_recurrence_iff_lem_14 - ((C'.u⁻¹ : Fˣ) : F) ^ 2 * linear_recurrence_eq_lem_836
  have hsq : (((C'.u⁻¹ : Fˣ) : F) - ((C.u⁻¹ : Fˣ) : F)) *
      (((C'.u⁻¹ : Fˣ) : F) + ((C.u⁻¹ : Fˣ) : F)) = 0 := by
    linear_combination (mul_eq_zero.mp f2).resolve_left (pow_ne_zero 4 core_arithmetic_eq_lem_15176)
  rcases mul_eq_zero.mp hsq with hm | hp
  · left
    have h_eq_hyp_9068 : ((C'.u⁻¹ : Fˣ) : F) = ((C.u⁻¹ : Fˣ) : F) := sub_eq_zero.mp hm
    rw [h_eq_hyp_9068] at e1 e2 matrix_linear_eq_lem_9940
    have hs : C'.s = C.s := by
      have : ((C.u⁻¹ : Fˣ) : F) * (2 * (C'.s - C.s)) = 0 := by linear_combination e1
      simpa [core_arithmetic_eq_lem_15176, h2, sub_eq_zero] using this
    rw [hs] at e2
    have hr : C'.r = C.r := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 2 * (3 * (C'.r - C.r)) = 0 := by linear_combination e2
      simpa [core_arithmetic_eq_lem_15176, h3, sub_eq_zero] using this
    rw [hr] at matrix_linear_eq_lem_9940
    have ht : C'.t = C.t := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 3 * (2 * (C'.t - C.t)) = 0 := by linear_combination matrix_linear_eq_lem_9940
      simpa [core_arithmetic_eq_lem_15176, h2, sub_eq_zero] using this
    intro P
    cases P with
    | zero => rfl
    | some x y hn =>
      change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
      rw [Affine.Point.some.injEq]
      simp only [abelianHeightsDef_142, abelianHeightsDef_454]
      rw [h_eq_hyp_9068, hs, hr, ht]
      exact ⟨rfl, rfl⟩
  · right
    have h_eq_hyp_8526 : ((C'.u⁻¹ : Fˣ) : F) = -((C.u⁻¹ : Fˣ) : F) := eq_neg_of_add_eq_zero_left hp
    rw [h_eq_hyp_8526] at e1 e2 matrix_linear_eq_lem_9940
    have hs : C'.s + C.s + W.a₁ = 0 := by
      have : ((C.u⁻¹ : Fˣ) : F) * (2 * (C'.s + C.s + W.a₁)) = 0 := by linear_combination -e1
      simpa [core_arithmetic_eq_lem_15176, h2] using this
    have hr : C'.r = C.r := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 2 * (3 * (C'.r - C.r)) = 0 := by
        linear_combination e2 + ((C.u⁻¹ : Fˣ) : F) ^ 2 * (C'.s - C.s) * hs
      simpa [core_arithmetic_eq_lem_15176, h3, sub_eq_zero] using this
    rw [hr] at matrix_linear_eq_lem_9940
    have ht : C'.t + C.t + W.a₃ + C.r * W.a₁ = 0 := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 3 * (2 * (C'.t + C.t + W.a₃ + C.r * W.a₁)) = 0 := by
        linear_combination -matrix_linear_eq_lem_9940
      simpa [core_arithmetic_eq_lem_15176, h2] using this
    intro P
    cases P with
    | zero => rfl
    | some x y hn =>
      change Affine.Point.some _ _ _ = -Affine.Point.some _ _ _
      rw [Affine.Point.neg_some, Affine.Point.some.injEq, abelian_heights_eq_lem_2876]
      simp only [abelianHeightsDef_142, abelianHeightsDef_454, Affine.negY]
      rw [h_eq_hyp_8526, hr]
      constructor
      · ring
      · linear_combination ((C.u⁻¹ : Fˣ) : F) ^ 3 * (x - C.r) * hs +
          ((C.u⁻¹ : Fˣ) : F) ^ 3 * ht

end Change

private lemma abelian_heights_eq_lem_1562 {K : Type} [Field K] (j : K) (h : j - 1728 ≠ 0) :
    (primeSpectrumDef_64 j).Δ = j ^ 2 / (j - 1728) ^ 3 := by
  simp only [primeSpectrumDef_64, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  field_simp
  ring

private lemma abelian_heights_eq_lem_964 {K : Type} [Field K] (j : K) (h : j - 1728 ≠ 0) :
    (primeSpectrumDef_64 j).c₄ = j / (j - 1728) := by
  simp only [primeSpectrumDef_64, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  field_simp
  ring

section Galois

variable {F : Type} [Field F]

private lemma abelian_heights_eq_lem_3152 (V : WeierstrassCurve F) :
    V.baseChange (AlgebraicClosure F) = V.map (algebraMap F (AlgebraicClosure F)) := rfl

private lemma abelian_heights_eq_lem_700 {W N : WeierstrassCurve F} {C : VariableChange (AlgebraicClosure F)}
    (h : C • W.baseChange (AlgebraicClosure F) = N.baseChange (AlgebraicClosure F))
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    C.map ((σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) :
      AlgebraicClosure F →+* AlgebraicClosure F) • W.baseChange (AlgebraicClosure F) =
        N.baseChange (AlgebraicClosure F) := by
  rw [← map_baseChange W (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F), map_variableChange,
    h, map_baseChange]

private lemma abelian_heights_eq_lem_1282 {W N : WeierstrassCurve F}
    {C : VariableChange (AlgebraicClosure F)}
    (h : C • W.baseChange (AlgebraicClosure F) = N.baseChange (AlgebraicClosure F))
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : SchemesCurvesStruct92 W) :
    schemesCurvesDef_452 N σ (schemesCurvesDef_512 h P) = schemesCurvesDef_512 (abelian_heights_eq_lem_700 h σ) (schemesCurvesDef_452 W σ P) := by
  cases P with
  | zero => rfl
  | some x y hn =>
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    simp [abelianHeightsDef_142, abelianHeightsDef_454, VariableChange.map]

end Galois

theorem abelian_heights_ne_zero_lem_66 : AbelianHeightsStruct32 := by
  classical
  intro F _ _ W hΔ hj0 hj1
  have hd : jInv W - 1728 ≠ 0 := sub_ne_zero.mpr hj1
  have h_eq_hyp_2552 : (primeSpectrumDef_64 (jInv W)).Δ ≠ 0 := by
    rw [abelian_heights_eq_lem_1562 _ hd]
    exact div_ne_zero (pow_ne_zero 2 hj0) (pow_ne_zero 3 hd)
  have h_eq_hyp_3440 : jInv (primeSpectrumDef_64 (jInv W)) = jInv W := by
    change (primeSpectrumDef_64 (jInv W)).c₄ ^ 3 / (primeSpectrumDef_64 (jInv W)).Δ = jInv W
    rw [abelian_heights_eq_lem_964 _ hd, abelian_heights_eq_lem_1562 _ hd]
    field_simp
  refine ⟨h_eq_hyp_2552, h_eq_hyp_3440, ?_⟩
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have h_eq_hyp_1426 : W.c₄ ≠ 0 := fun h ↦ hj0 (by simp [jInv, h])
  have h_step_hyp_53056 : W.c₆ ≠ 0 := fun h ↦ hj1 (by
    have hr := W.c_relation
    rw [h] at hr
    unfold jInv
    field_simp
    linear_combination -hr)
  have : (W.baseChange (AlgebraicClosure F)).IsElliptic :=
    ⟨by rw [abelian_heights_eq_lem_3152, map_Δ]; exact ((map_ne_zero _).mpr hΔ).isUnit⟩
  have : ((primeSpectrumDef_64 (jInv W)).baseChange (AlgebraicClosure F)).IsElliptic :=
    ⟨by rw [abelian_heights_eq_lem_3152, map_Δ]; exact ((map_ne_zero _).mpr h_eq_hyp_2552).isUnit⟩
  have h_step_hyp_45132 : (W.baseChange (AlgebraicClosure F)).j =
      ((primeSpectrumDef_64 (jInv W)).baseChange (AlgebraicClosure F)).j := by
    have key : ∀ V : WeierstrassCurve F, ∀ _ : (V.baseChange (AlgebraicClosure F)).IsElliptic,
        (V.baseChange (AlgebraicClosure F)).j = algebraMap F (AlgebraicClosure F) (jInv V) := by
      intro V _
      simp only [WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ']
      rw [abelian_heights_eq_lem_3152, map_Δ, map_c₄, jInv, div_eq_inv_mul, map_mul, map_inv₀, map_pow]
    rw [key W inferInstance, key _ inferInstance, h_eq_hyp_3440]
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq _ _ h_step_hyp_45132
  have h_ne_zero_hyp_206 : (W.baseChange (AlgebraicClosure F)).c₄ ≠ 0 := by
    rw [abelian_heights_eq_lem_3152, map_c₄]; exact (map_ne_zero _).mpr h_eq_hyp_1426
  have h_ne_zero_hyp_1284 : (W.baseChange (AlgebraicClosure F)).c₆ ≠ 0 := by
    rw [abelian_heights_eq_lem_3152, map_c₆]; exact (map_ne_zero _).mpr h_step_hyp_53056
  refine ⟨polynomialRingsDef_796 hC, fun σ ↦ ?_, fun p T hT ↦ (abelian_heights_eq_lem_2064 hC p T hT).symm⟩
  rcases abelian_heights_eq_lem_1198 hC (abelian_heights_eq_lem_700 hC σ) two_ne_zero three_ne_zero h_ne_zero_hyp_206 h_ne_zero_hyp_1284
    with hs | hs
  · refine ⟨1, Or.inl rfl, fun P ↦ ?_⟩
    rw [one_smul]
    change schemesCurvesDef_512 hC (schemesCurvesDef_452 W σ P) = schemesCurvesDef_452 _ σ (schemesCurvesDef_512 hC P)
    rw [abelian_heights_eq_lem_1282 hC σ, hs]
  · refine ⟨-1, Or.inr rfl, fun P ↦ ?_⟩
    rw [neg_one_zsmul]
    change schemesCurvesDef_512 hC (schemesCurvesDef_452 W σ P) = -schemesCurvesDef_452 _ σ (schemesCurvesDef_512 hC P)
    rw [abelian_heights_eq_lem_1282 hC σ, hs, neg_neg]

end Corollaries
