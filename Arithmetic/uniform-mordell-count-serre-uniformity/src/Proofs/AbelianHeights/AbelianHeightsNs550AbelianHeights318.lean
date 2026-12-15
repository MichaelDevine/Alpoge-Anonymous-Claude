module

public import Proofs.AbelianHeights.AbelianHeightsNs550AbelianHeights798

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.AbelianHeightsNs550

open WeierstrassCurve
open scoped Classical

namespace AbelianHeightsNs188

variable {K : Type} [Field K]

lemma abelian_heights_prop_lem_318 {c₄ c₆ t x y : K} (ht : t ≠ 0)
    (h : (abelianHeightsDef_798 c₄ c₆).toAffine.Nonsingular x y) :
    (abelianHeightsDef_798 (c₄ * t ^ 4) (c₆ * t ^ 6)).toAffine.Nonsingular (t ^ 2 * x) (t ^ 3 * y) := by
  rw [Affine.nonsingular_iff] at h ⊢
  obtain ⟨he, hd⟩ := h
  rw [Affine.equation_iff] at he ⊢
  simp only [abelianHeightsDef_798] at he hd ⊢
  refine ⟨by linear_combination t ^ 6 * he, ?_⟩
  rcases hd with hd | hd
  · left
    intro h'
    apply hd
    apply mul_left_cancel₀ (pow_ne_zero 4 ht)
    linear_combination h'
  · right
    intro h'
    apply hd
    apply mul_left_cancel₀ (pow_ne_zero 3 ht)
    linear_combination h'

lemma abelian_heights_eq_lem_1698 {c₄ c₆ t x₁ x₂ y₁ y₂ : K} (ht : t ≠ 0) :
    (abelianHeightsDef_798 (c₄ * t ^ 4) (c₆ * t ^ 6)).toAffine.slope (t ^ 2 * x₁) (t ^ 2 * x₂) (t ^ 3 * y₁)
      (t ^ 3 * y₂) = t * (abelianHeightsDef_798 c₄ c₆).toAffine.slope x₁ x₂ y₁ y₂ := by
  have h2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have h3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht
  by_cases hx : x₁ = x₂
  · have hx' : t ^ 2 * x₁ = t ^ 2 * x₂ := by rw [hx]
    by_cases hy : y₁ = (abelianHeightsDef_798 c₄ c₆).toAffine.negY x₂ y₂
    · have hy' : t ^ 3 * y₁ =
          (abelianHeightsDef_798 (c₄ * t ^ 4) (c₆ * t ^ 6)).toAffine.negY (t ^ 2 * x₂) (t ^ 3 * y₂) := by
        rw [hy]; simp only [Affine.negY, abelianHeightsDef_798]; ring
      rw [Affine.slope_of_Y_eq hx' hy', Affine.slope_of_Y_eq hx hy, mul_zero]
    · have hy' : t ^ 3 * y₁ ≠
          (abelianHeightsDef_798 (c₄ * t ^ 4) (c₆ * t ^ 6)).toAffine.negY (t ^ 2 * x₂) (t ^ 3 * y₂) := by
        intro h
        refine hy (mul_left_cancel₀ h3 ?_)
        simp only [Affine.negY, abelianHeightsDef_798] at   h ⊢
        linear_combination h
      rw [Affine.slope_of_Y_ne hx' hy', Affine.slope_of_Y_ne hx hy]
      simp only [Affine.negY, abelianHeightsDef_798]
      rw [show 3 * (t ^ 2 * x₁) ^ 2 + 2 * 0 * (t ^ 2 * x₁) + -27 * (c₄ * t ^ 4) - 0 * (t ^ 3 * y₁) =
          t ^ 3 * (t * (3 * x₁ ^ 2 + 2 * 0 * x₁ + -27 * c₄ - 0 * y₁)) by ring,
        show t ^ 3 * y₁ - (-(t ^ 3 * y₁) - 0 * (t ^ 2 * x₁) - 0) =
          t ^ 3 * (y₁ - (-y₁ - 0 * x₁ - 0)) by ring, mul_div_mul_left _ _ h3, mul_div_assoc]
  · have hx' : t ^ 2 * x₁ ≠ t ^ 2 * x₂ := fun h => hx (mul_left_cancel₀ h2 h)
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx,
      show t ^ 3 * y₁ - t ^ 3 * y₂ = t ^ 2 * (t * (y₁ - y₂)) by ring,
      show t ^ 2 * x₁ - t ^ 2 * x₂ = t ^ 2 * (x₁ - x₂) by ring, mul_div_mul_left _ _ h2, mul_div_assoc]

noncomputable def absDef_512 (c₄ c₆ : K) {t : K} (ht : t ≠ 0) :
    (abelianHeightsDef_798 c₄ c₆).toAffine.Point → (abelianHeightsDef_798 (c₄ * t ^ 4) (c₆ * t ^ 6)).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (t ^ 2 * x) (t ^ 3 * y) (abelian_heights_prop_lem_318 ht h)

lemma abelian_heights_eq_lem_3016 (c₄ c₆ : K) {t : K} (ht : t ≠ 0) (P Q : (abelianHeightsDef_798 c₄ c₆).toAffine.Point) :
    absDef_512 c₄ c₆ ht (P + Q) = absDef_512 c₄ c₆ ht P + absDef_512 c₄ c₆ ht Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  · have h2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    have h3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht
    by_cases hxy : x₁ = x₂ ∧ y₁ = (abelianHeightsDef_798 c₄ c₆).toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      simp only [absDef_512]
      rw [Affine.Point.add_of_Y_eq (by rw [hxy.1]) (by
        rw [hxy.2]; simp only [Affine.negY, abelianHeightsDef_798]; ring)]
      rfl
    · rw [Affine.Point.add_some hxy]
      have hxy' : ¬(t ^ 2 * x₁ = t ^ 2 * x₂ ∧
          t ^ 3 * y₁ = (abelianHeightsDef_798 (c₄ * t ^ 4) (c₆ * t ^ 6)).toAffine.negY (t ^ 2 * x₂) (t ^ 3 * y₂)) := by
        rintro ⟨hx, hy⟩
        refine hxy ⟨mul_left_cancel₀ h2 hx, mul_left_cancel₀ h3 ?_⟩
        simp only [Affine.negY, abelianHeightsDef_798] at hy ⊢
        linear_combination hy
      simp only [absDef_512]
      rw [Affine.Point.add_some hxy', Affine.Point.some.injEq, abelian_heights_eq_lem_1698 ht]
      simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, abelianHeightsDef_798]
      constructor <;> ring

noncomputable def mvpolyPolyDef_1388 (c₄ c₆ : K) {t : K} (ht : t ≠ 0) :
    (abelianHeightsDef_798 c₄ c₆).toAffine.Point →+ (abelianHeightsDef_798 (c₄ * t ^ 4) (c₆ * t ^ 6)).toAffine.Point :=
  AddMonoidHom.mk' (absDef_512 c₄ c₆ ht) (abelian_heights_eq_lem_3016 c₄ c₆ ht)

lemma abs_le_lem_66 {v : AbsoluteValue K ℝ} (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (n : ℕ) :
    v (n : K) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) core_arithmetic_eq_lem_15176

lemma abelian_heights_le_lem_604 (hT : AbelianHeightsStruct8) {v : AbsoluteValue K ℝ}
    (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {a b x y : K} {m : ℕ} (h : (abelianHeightsDef_798 a b).toAffine.Nonsingular x y)
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hP : m • (.some x y h : (abelianHeightsDef_798 a b).toAffine.Point) = 0) :
    v ((m : K) ^ 2 * x) ≤ 1 := by
  have h_eq_hyp_3496 : v (27 : K) ≤ 1 := by exact_mod_cast abs_le_lem_66 core_arithmetic_eq_lem_15176 27
  have h_step_hyp_42530 : v (54 : K) ≤ 1 := by exact_mod_cast abs_le_lem_66 core_arithmetic_eq_lem_15176 54
  refine hT K v (abelianHeightsDef_798 a b) m x y h core_arithmetic_eq_lem_15176 ?_ ?_ ?_ ?_ ?_ hP <;>
    simp only [abelianHeightsDef_798, map_zero, zero_le_one, map_mul, AbsoluteValue.map_neg]
  · nlinarith [v.nonneg (27 : K), v.nonneg a]
  · nlinarith [v.nonneg (54 : K), v.nonneg b]

end AbelianHeightsNs188

open AbelianHeightsNs188 in
theorem abelian_heights_eq_lem_1372 : AbelianHeightsNs188 := by
  intro hT K _ v c₄ c₆ x y m h core_arithmetic_eq_lem_15176 hc _ hP
  have hsq : c₆ ^ 2 = c₄ ^ 3 + -1728 := by linear_combination -hc
  have h1728 : v (1728 : K) ≤ 1 := by exact_mod_cast abs_le_lem_66 core_arithmetic_eq_lem_15176 1728
  by_cases h_eq_hyp_1426 : v c₄ ≤ 1
  · have h_step_hyp_53056 : v c₆ ≤ 1 := by
      have core_arithmetic_eq_lem_23628 : v c₆ ^ 2 ≤ 1 := by
        rw [← map_pow, hsq]
        refine (core_arithmetic_eq_lem_15176 _ _).trans (max_le ?_ ?_)
        · rw [map_pow]; exact pow_le_one₀ (v.nonneg _) h_eq_hyp_1426
        · rwa [AbsoluteValue.map_neg]
      nlinarith [v.nonneg c₆]
    exact (abelian_heights_le_lem_604 hT core_arithmetic_eq_lem_15176 h h_eq_hyp_1426 h_step_hyp_53056 hP).trans (le_max_left _ _)
  · replace h_eq_hyp_1426 := lt_of_not_ge h_eq_hyp_1426
    set a := v c₄ with ha
    have h_le_hyp_9886 : v c₆ ^ 2 = a ^ 3 := by
      rw [← map_pow, hsq, ← map_pow]
      refine IsNonarchimedean.add_eq_left_of_lt (fun z => AbsoluteValue.map_neg v z) ?_ core_arithmetic_eq_lem_15176
      rw [AbsoluteValue.map_neg, map_pow]
      exact h1728.trans_lt (one_lt_pow₀ h_eq_hyp_1426 (by norm_num))
    set b := v c₆ with hb
    have ha0 : 0 < a := zero_lt_one.trans h_eq_hyp_1426
    have hb1 : 1 ≤ b := by nlinarith [v.nonneg c₆, one_lt_pow₀ h_eq_hyp_1426 (n := 3) (by norm_num)]
    have h_ne_zero_hyp_770 : c₄ ≠ 0 := fun h0 => by rw [h0, map_zero] at ha; linarith
    have h_ne_zero_hyp_1062 : c₆ ≠ 0 := fun h0 => by rw [h0, map_zero] at hb; linarith
    have ht : c₄ / c₆ ≠ 0 := div_ne_zero h_ne_zero_hyp_770 h_ne_zero_hyp_1062
    have hvt : v (c₄ / c₆) ^ 2 = a⁻¹ := by
      rw [map_div₀, div_pow, h_le_hyp_9886, ← ha]
      field_simp
    have hP' : m • (.some _ _ (abelian_heights_prop_lem_318 ht h) :
        (abelianHeightsDef_798 (c₄ * (c₄ / c₆) ^ 4) (c₆ * (c₄ / c₆) ^ 6)).toAffine.Point) = 0 := by
      have := map_nsmul (mvpolyPolyDef_1388 c₄ c₆ ht) m (.some x y h)
      rw [hP, map_zero] at this
      exact this.symm
    have hA : v (c₄ * (c₄ / c₆) ^ 4) ≤ 1 := by
      rw [map_mul, map_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hvt, ← ha]
      rw [show a * (a⁻¹) ^ 2 = a⁻¹ by field_simp]
      exact inv_le_one_of_one_le₀ h_eq_hyp_1426.le
    have hB : v (c₆ * (c₄ / c₆) ^ 6) ≤ 1 := by
      rw [map_mul, map_pow, show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hvt, ← hb]
      have : b * (a⁻¹) ^ 3 = b⁻¹ := by
        field_simp
        nlinarith [h_le_hyp_9886]
      rw [this]
      exact inv_le_one_of_one_le₀ hb1
    have key := abelian_heights_le_lem_604 hT core_arithmetic_eq_lem_15176 (abelian_heights_prop_lem_318 ht h) hA hB hP'
    rw [show ((m : K) ^ 2 * ((c₄ / c₆) ^ 2 * x)) = ((m : K) ^ 2 * x) * (c₄ / c₆) ^ 2 by ring,
      map_mul, map_pow, hvt] at key
    refine le_trans ?_ (le_max_right _ _)
    have := mul_le_mul_of_nonneg_right key ha0.le
    rwa [mul_assoc, inv_mul_cancel₀ ha0.ne', mul_one, one_mul] at this

end Corollaries.CoreArithmeticNs3564.AbelianHeightsNs550
