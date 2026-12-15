module
public import Proofs.AbelianHeights.CorollariesNormIff

@[expose] public section

namespace Corollaries

open WeierstrassCurve

private lemma norm_lt_lem_90 {K : Type*} [NormedField K] [IsUltrametricDist K]
    {X X₃ ℓ a b F A : K} (hX : 1 ≤ ‖X‖) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hF : ‖F‖ < 1)
    (hA : ‖A‖ < 1) (hsum : X + X₃ = ℓ ^ 2 + a * ℓ - b) (hmul : X * X₃ = -(F + A * ℓ)) :
    ‖X₃‖ < 1 := by
  by_contra! h₃
  have hsub (u v : K) : ‖u - v‖ ≤ max ‖u‖ ‖v‖ := by
    simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max u (-v)
  have mvpoly_poly_tot_deg_le_lem_206 : max ‖X‖ ‖X₃‖ ≤ ‖X * X₃‖ := by
    rw [norm_mul]
    exact max_le (le_mul_of_one_le_right (by positivity) h₃)
      (le_mul_of_one_le_left (by positivity) hX)
  have hmul' : ‖X * X₃‖ ≤ max ‖F‖ (‖A‖ * ‖ℓ‖) := by
    rw [hmul, norm_neg, ← norm_mul]
    exact IsUltrametricDist.norm_add_le_max _ _
  have hℓ : 1 < ‖ℓ‖ := by
    by_contra! hℓ
    have : ‖A‖ * ‖ℓ‖ < 1 := (mul_le_of_le_one_right (norm_nonneg _) hℓ).trans_lt hA
    linarith [le_max_left ‖X‖ ‖X₃‖, max_lt hF this]
  have hsq : ‖ℓ‖ ^ 2 ≤ ‖ℓ‖ := by
    have h_prod_mem_hyp_4 : ‖a * ℓ - b‖ ≤ ‖ℓ‖ := by
      refine (hsub _ _).trans (max_le ?_ (hb.trans hℓ.le))
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ha
    have hsum' : ‖X + X₃‖ ≤ ‖ℓ‖ := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (mvpoly_poly_tot_deg_le_lem_206.trans (hmul'.trans ?_))
      exact max_le (hF.le.trans hℓ.le) (mul_le_of_le_one_left (norm_nonneg _) hA.le)
    rw [← norm_pow, show ℓ ^ 2 = (X + X₃) - (a * ℓ - b) by rw [hsum]; ring]
    exact (hsub _ _).trans (max_le hsum' h_prod_mem_hyp_4)
  nlinarith

open Classical in
theorem abelian_heights_exists_lem_178 : IsAbelianHeightsEqPred782 := by
  intro h_step_hyp_47996 p _ W P Q hP hQ
  obtain ⟨x₀, y₀, h₀, rfl, hs₀⟩ : ∃ x₀ y₀ h₀, P = .some x₀ y₀ h₀ ∧ IsNormIffPred W x₀ y₀ := by
    simpa [nonsingularPoints, IsNormIffPred] using hP
  cases Q with
  | zero =>
    change _ + 0 ∉ _
    rwa [add_zero]
  | some x y h =>
    have hX : 1 ≤ ‖x - x₀‖ := not_lt.1 fun hlt =>
      (abelian_heights_iff_lem_34 W h).1 hQ (h_step_hyp_47996 p W x₀ y₀ x y h₀.1 h.1 hs₀ hlt)
    have coeff_ne_zero_of_val_lem : x₀ ≠ x := fun he => by norm_num [he] at hX
    rw [Affine.Point.add_of_X_ne coeff_ne_zero_of_val_lem, abelian_heights_iff_lem_34, not_not]
    refine h_step_hyp_47996 p W x₀ y₀ _ _ h₀.1 (Affine.nonsingular_add h₀ h fun h' => coeff_ne_zero_of_val_lem h'.1).1 hs₀ ?_
    obtain ⟨hx₀, hA, hF⟩ := hs₀
    have e₀ := h₀.1
    have e := h.1
    simp only [Affine.equation_iff, baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      PadicInt.algebraMap_apply] at e₀ e
    have h_mem_hyp_3608 : x - x₀ ≠ 0 := sub_ne_zero.2 coeff_ne_zero_of_val_lem.symm
    have hy : y = y₀ + (W.baseChange ℚ_[p]).toAffine.slope x₀ x y₀ y * (x - x₀) := by
      rw [Affine.slope_of_X_ne coeff_ne_zero_of_val_lem]
      field_simp
      ring
    generalize (W.baseChange ℚ_[p]).toAffine.slope x₀ x y₀ y = ℓ at hy ⊢
    subst hy
    simp only [Affine.addX, baseChange, map_a₁, map_a₂, PadicInt.algebraMap_apply]
    refine norm_lt_lem_90 (ℓ := ℓ) (b := (W.a₂ : ℚ_[p]) + 3 * x₀) hX
      (PadicInt.norm_le_one W.a₁)
      ?_ hF hA (by ring) (mul_left_cancel₀ h_mem_hyp_3608 ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (PadicInt.norm_le_one W.a₂) ?_)
      rw [norm_mul]
      have h₃ : ‖(3 : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) 3
      nlinarith [norm_nonneg x₀]
    · linear_combination e - e₀

end Corollaries
