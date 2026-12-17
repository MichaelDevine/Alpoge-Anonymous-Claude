module

public import Proofs.Weierstrass.WeierstrassPrimeNorm

@[expose] public section

namespace AuxNs3019

open AuxNs3019.AuxNs531 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem norm_lt_lem_4 {a : ℤ_[p]} (h : (p : ℤ_[p]) ^ 1 ∣ a) :
    ‖(a : ℚ_[p])‖ < 1 := by
  rw [PadicInt.padic_norm_e_of_padicInt, PadicInt.norm_lt_one_iff_dvd]
  simpa using h

private theorem norm_lt_lem_3 {a b : ℚ_[p]} {c : ℝ} (ha : ‖a‖ < c) (hb : ‖b‖ < c) :
    ‖a + b‖ < c :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

private theorem norm_le_of_weierstrass_lem {W : WeierstrassCurve ℤ_[p]}
    (hW : AuxNs631 W 1 1 1 1 1) {x₁ x₂ ℓ : ℚ_[p]} (hx₁ : ‖x₁‖ < 1) (hx₂ : ‖x₂‖ < 1)
    (hℓ : 1 ≤ ‖ℓ‖) : 1 ≤ ‖(W.baseChange ℚ_[p]).toAffine.addX x₁ x₂ ℓ‖ := by
  obtain ⟨h₁, h₂, -, -, -⟩ := hW
  have ha₁ := norm_lt_lem_4 h₁
  have ha₂ := norm_lt_lem_4 h₂
  have hsq : 1 ≤ ‖ℓ ^ 2‖ := by rw [norm_pow]; nlinarith
  have h_step_12352 : ‖(W.a₁ : ℚ_[p]) * ℓ + -(W.a₂ : ℚ_[p]) + -x₁ + -x₂‖ < ‖ℓ ^ 2‖ := by
    refine norm_lt_lem_3 (norm_lt_lem_3 (norm_lt_lem_3 ?_ ?_) ?_) ?_
    · rw [norm_mul, norm_pow]
      nlinarith [norm_nonneg (W.a₁ : ℚ_[p])]
    all_goals rw [norm_neg]; linarith
  have hx : (W.baseChange ℚ_[p]).toAffine.addX x₁ x₂ ℓ =
      ℓ ^ 2 + ((W.a₁ : ℚ_[p]) * ℓ + -(W.a₂ : ℚ_[p]) + -x₁ + -x₂) := by
    simp only [Affine.addX, baseChange, map_a₁, map_a₂, PadicInt.algebraMap_apply]
    ring
  rw [hx, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h_step_12352.ne']
  exact hsq.trans (le_max_left _ _)

private theorem norm_le_lem_222 {a b : ℚ_[p]} {r : ℝ} (hb : b ≠ 0) (h_step_42392 : ‖b‖ ≤ r)
    (hra : r ≤ ‖a‖) : 1 ≤ ‖a / b‖ := by
  rw [norm_div, one_le_div (norm_pos_iff.2 hb)]
  linarith

open scoped Classical in
private theorem norm_le_of_weierstrass_lem_3 {W : WeierstrassCurve ℤ_[p]} {x₁ y₁ x₂ y₂ : ℚ_[p]} {r : ℝ}
    (h₁ : (W.baseChange ℚ_[p]).toAffine.Equation x₁ y₁)
    (h₂ : (W.baseChange ℚ_[p]).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (W.baseChange ℚ_[p]).toAffine.negY x₂ y₂)) (hr : 0 < r)
    (h : ‖x₁ - x₂‖ ≤ r ∧ r ≤ ‖y₁ - y₂‖ ∨ ‖y₁ + y₂ + W.a₁ * x₁ + W.a₃‖ ≤ r ∧
      r ≤ ‖x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂‖) :
    1 ≤ ‖(W.baseChange ℚ_[p]).toAffine.slope x₁ x₂ y₁ y₂‖ := by
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (W.baseChange ℚ_[p]).toAffine.negY x₁ y₂ := fun hy => hxy ⟨rfl, hy⟩
    obtain rfl := Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    rw [Affine.slope_of_Y_ne rfl hy]
    rcases h with ⟨-, h⟩ | ⟨hD, hN⟩
    · simp only [sub_self, norm_zero] at h
      linarith
    refine norm_le_lem_222 (sub_ne_zero.2 hy) (le_of_eq_of_le ?_ hD) (hN.trans_eq ?_)
    all_goals
      simp only [Affine.negY, baseChange, map_a₁, map_a₂, map_a₃, map_a₄,
        PadicInt.algebraMap_apply]
      ring_nf
  rw [Affine.slope_of_X_ne hx]
  rcases h with ⟨hX, hY⟩ | ⟨hD, hN⟩
  · exact norm_le_lem_222 (sub_ne_zero.2 hx) hX hY
  have aux_sym_8526 : (y₁ - y₂) * (y₁ + y₂ + W.a₁ * x₁ + W.a₃) =
      (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂) := by
    rw [Affine.equation_iff] at h₁ h₂
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      PadicInt.algebraMap_apply] at h₁ h₂
    linear_combination h₁ - h₂
  have hD0 : y₁ + y₂ + W.a₁ * x₁ + W.a₃ ≠ 0 := by
    intro hD0
    rw [hD0, mul_zero, eq_comm, mul_eq_zero] at aux_sym_8526
    have aux_sym_6804 := aux_sym_8526.resolve_left (sub_ne_zero.2 hx)
    rw [aux_sym_6804, norm_zero] at hN
    linarith
  have h_step_44231 : (y₁ - y₂) / (x₁ - x₂) = (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ -
      W.a₁ * y₂) / (y₁ + y₂ + W.a₁ * x₁ + W.a₃) := by
    rw [div_eq_div_iff (sub_ne_zero.2 hx) hD0]
    linear_combination aux_sym_8526
  rw [h_step_44231]
  exact norm_le_lem_222 hD0 hD hN

open scoped Classical in
theorem aux_lem_16738 : auxDef_13212 := by
  intro hnorm p _ W x₁ y₁ x₂ y₂ h₁ h₂ r hW hx₁ hx₂ hr h
  by_cases hxy : x₁ = x₂ ∧ y₁ = (W.baseChange ℚ_[p]).toAffine.negY x₂ y₂
  · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    exact mem_of_weierstrass_lem_2 W
  rw [Affine.Point.add_some hxy, iff_of_weierstrass_lem_3]
  intro h_step_29503
  have hsum := (hnorm p W _ _ hW (Affine.nonsingular_add h₁ h₂ hxy).1 h_step_29503).1
  exact (norm_le_of_weierstrass_lem hW hx₁ hx₂ (norm_le_of_weierstrass_lem_3 h₁.1 h₂.1 hxy hr h)).not_gt hsum

end AuxNs3019
