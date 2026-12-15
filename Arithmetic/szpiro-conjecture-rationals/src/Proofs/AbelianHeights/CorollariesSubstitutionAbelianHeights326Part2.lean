module
public import Proofs.MatrixLinear.CorollariesLseriesDiffLt

namespace Corollaries

open WeierstrassCurve Filter Topology Real

section Substitution

variable (W : WeierstrassCurve ℚ) (v : ℚ)

private def abelianHeightsDef_326 : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, -27 * W.c₄ / v ^ 4, -54 * W.c₆ / v ^ 6⟩

private def abelianHeightsDef_380 (x : ℚ) : ℚ := (36 * x + 3 * W.b₂) / v ^ 2

private def IsAbelianHeightsIffPred8 (x y : ℚ) : ℚ := 108 * (2 * y + W.a₁ * x + W.a₃) / v ^ 3

variable {W v}

private lemma abelian_heights_iff_lem_186 {c a b : ℚ} (hc : c ≠ 0) (h : a = c * b) : a = 0 ↔ b = 0 := by
  rw [h, mul_eq_zero, or_iff_right hc]

private lemma abelian_heights_iff_lem_102 (core_arithmetic_eq_lem_15176 : v ≠ 0) (x y : ℚ) :
    (abelianHeightsDef_326 W v).toAffine.Equation (abelianHeightsDef_380 W v x) (IsAbelianHeightsIffPred8 W v x y) ↔
      W.toAffine.Equation x y := by
  rw [Affine.equation_iff', Affine.equation_iff']
  refine abelian_heights_iff_lem_186 (c := 46656 / v ^ 6) (by positivity) ?_
  simp only [abelianHeightsDef_326, abelianHeightsDef_380, IsAbelianHeightsIffPred8, c₄, c₆, b₂, b₄, b₆]
  field_simp
  ring

private lemma abelian_heights_iff_lem_26 (core_arithmetic_eq_lem_15176 : v ≠ 0) (x y : ℚ) :
    (abelianHeightsDef_326 W v).toAffine.Nonsingular (abelianHeightsDef_380 W v x) (IsAbelianHeightsIffPred8 W v x y) ↔
      W.toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff', Affine.nonsingular_iff', abelian_heights_iff_lem_102 core_arithmetic_eq_lem_15176]
  refine and_congr_right fun _ => ?_
  have hX : (abelianHeightsDef_326 W v).a₁ * IsAbelianHeightsIffPred8 W v x y -
      (3 * abelianHeightsDef_380 W v x ^ 2 + 2 * (abelianHeightsDef_326 W v).a₂ * abelianHeightsDef_380 W v x +
        (abelianHeightsDef_326 W v).a₄) =
      648 / v ^ 4 * (2 * (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) -
        W.a₁ * (2 * y + W.a₁ * x + W.a₃)) := by
    simp only [abelianHeightsDef_326, abelianHeightsDef_380, IsAbelianHeightsIffPred8, c₄, b₂, b₄]
    field_simp
    ring
  have hY : 2 * IsAbelianHeightsIffPred8 W v x y + (abelianHeightsDef_326 W v).a₁ * abelianHeightsDef_380 W v x +
      (abelianHeightsDef_326 W v).a₃ = 216 / v ^ 3 * (2 * y + W.a₁ * x + W.a₃) := by
    simp only [abelianHeightsDef_326, IsAbelianHeightsIffPred8]
    field_simp
    ring
  have h4 : (648 : ℚ) / v ^ 4 ≠ 0 := by positivity
  have h3 : (216 : ℚ) / v ^ 3 ≠ 0 := by positivity
  rw [hX, hY, ← not_iff_not, not_or, not_or, not_not, not_not, not_not, not_not,
    mul_eq_zero, mul_eq_zero, or_iff_right h4, or_iff_right h3]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1 / 2 + W.a₁ * h2 / 2, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination 2 * h1 - W.a₁ * h2, h2⟩

private lemma abelian_heights_eq_lem_1466 (core_arithmetic_eq_lem_15176 : v ≠ 0) (x₁ x₂ : ℚ) :
    abelianHeightsDef_380 W v x₁ - abelianHeightsDef_380 W v x₂ = 36 / v ^ 2 * (x₁ - x₂) := by
  simp only [abelianHeightsDef_380]
  field_simp
  ring

private lemma abelian_heights_iff_lem_120 (core_arithmetic_eq_lem_15176 : v ≠ 0) {x₁ x₂ : ℚ} :
    abelianHeightsDef_380 W v x₁ = abelianHeightsDef_380 W v x₂ ↔ x₁ = x₂ := by
  rw [← sub_eq_zero, abelian_heights_eq_lem_1466 core_arithmetic_eq_lem_15176, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero]

private lemma abelian_heights_eq_lem_508 (core_arithmetic_eq_lem_15176 : v ≠ 0) (x y₁ y₂ : ℚ) :
    IsAbelianHeightsIffPred8 W v x y₁ -
        (abelianHeightsDef_326 W v).toAffine.negY (abelianHeightsDef_380 W v x) (IsAbelianHeightsIffPred8 W v x y₂) =
      216 / v ^ 3 * (y₁ - W.toAffine.negY x y₂) := by
  simp only [Affine.negY, abelianHeightsDef_326, IsAbelianHeightsIffPred8]
  field_simp
  ring

private lemma abelian_heights_iff_lem_92 (core_arithmetic_eq_lem_15176 : v ≠ 0) {x₁ x₂ y₁ y₂ : ℚ} :
    (abelianHeightsDef_380 W v x₁ = abelianHeightsDef_380 W v x₂ ∧ IsAbelianHeightsIffPred8 W v x₁ y₁ =
        (abelianHeightsDef_326 W v).toAffine.negY (abelianHeightsDef_380 W v x₂) (IsAbelianHeightsIffPred8 W v x₂ y₂)) ↔
      (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := by
  rw [abelian_heights_iff_lem_120 core_arithmetic_eq_lem_15176]
  refine ⟨fun ⟨hx, hy⟩ => ⟨hx, ?_⟩, fun ⟨hx, hy⟩ => ⟨hx, ?_⟩⟩ <;> subst hx
  · rwa [← sub_eq_zero, abelian_heights_eq_lem_508 core_arithmetic_eq_lem_15176, mul_eq_zero, or_iff_right (by positivity),
      sub_eq_zero] at hy
  · rw [← sub_eq_zero, abelian_heights_eq_lem_508 core_arithmetic_eq_lem_15176, hy, sub_self, mul_zero]

private lemma abelian_heights_eq_lem_2026 (core_arithmetic_eq_lem_15176 : v ≠ 0) {x₁ x₂ y₁ y₂ : ℚ} (h₁ : W.toAffine.Equation x₁ y₁)
    (h₂ : W.toAffine.Equation x₂ y₂) (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (abelianHeightsDef_326 W v).toAffine.slope (abelianHeightsDef_380 W v x₁) (abelianHeightsDef_380 W v x₂)
        (IsAbelianHeightsIffPred8 W v x₁ y₁) (IsAbelianHeightsIffPred8 W v x₂ y₂) =
      3 * (2 * W.toAffine.slope x₁ x₂ y₁ y₂ + W.a₁) / v := by
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
    have hy' : IsAbelianHeightsIffPred8 W v x₁ y₁ ≠
        (abelianHeightsDef_326 W v).toAffine.negY (abelianHeightsDef_380 W v x₂) (IsAbelianHeightsIffPred8 W v x₂ y₂) :=
      fun h => hxy ((abelian_heights_iff_lem_92 core_arithmetic_eq_lem_15176).1 ⟨(abelian_heights_iff_lem_120 core_arithmetic_eq_lem_15176).2 hx, h⟩)
    have h_step_hyp_19990 : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx h_step_hyp_19990
    have hD : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := by
      intro h
      apply hy
      simp only [Affine.negY]
      linear_combination h
    rw [Affine.slope_of_Y_ne rfl hy, Affine.slope_of_Y_ne rfl hy']
    have e1 : y₁ - W.toAffine.negY x₁ y₁ = 2 * y₁ + W.a₁ * x₁ + W.a₃ := by
      simp only [Affine.negY]
      ring
    have e2 : IsAbelianHeightsIffPred8 W v x₁ y₁ -
        (abelianHeightsDef_326 W v).toAffine.negY (abelianHeightsDef_380 W v x₁) (IsAbelianHeightsIffPred8 W v x₁ y₁) =
        216 / v ^ 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
      rw [abelian_heights_eq_lem_508 core_arithmetic_eq_lem_15176, e1]
    rw [e1, e2]
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) /
        (2 * y₁ + W.a₁ * x₁ + W.a₃) = ℓ := ⟨_, rfl⟩
    have h_le_hyp_8414 := (div_eq_iff hD).1 hℓ
    have hden : 216 / v ^ 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) ≠ 0 := mul_ne_zero (by positivity) hD
    rw [hℓ, div_eq_iff hden]
    simp only [abelianHeightsDef_326, abelianHeightsDef_380, c₄, b₂, b₄]
    linear_combination (1296 / v ^ 4) * h_le_hyp_8414
  · have hx' : abelianHeightsDef_380 W v x₁ ≠ abelianHeightsDef_380 W v x₂ :=
      fun h => hx ((abelian_heights_iff_lem_120 core_arithmetic_eq_lem_15176).1 h)
    rw [Affine.slope_of_X_ne hx, Affine.slope_of_X_ne hx']
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
    rw [abelian_heights_eq_lem_1466 core_arithmetic_eq_lem_15176]
    simp only [IsAbelianHeightsIffPred8]
    field_simp
    ring

private lemma abelian_heights_eq_lem_38 (core_arithmetic_eq_lem_15176 : v ≠ 0) (x₁ x₂ ℓ : ℚ) :
    (abelianHeightsDef_326 W v).toAffine.addX (abelianHeightsDef_380 W v x₁) (abelianHeightsDef_380 W v x₂)
        (3 * (2 * ℓ + W.a₁) / v) = abelianHeightsDef_380 W v (W.toAffine.addX x₁ x₂ ℓ) := by
  simp only [Affine.addX, abelianHeightsDef_326, abelianHeightsDef_380, b₂]
  field_simp
  ring

private lemma abelian_heights_eq_lem_1756 (core_arithmetic_eq_lem_15176 : v ≠ 0) (x₁ x₂ y₁ ℓ : ℚ) :
    (abelianHeightsDef_326 W v).toAffine.addY (abelianHeightsDef_380 W v x₁) (abelianHeightsDef_380 W v x₂)
        (IsAbelianHeightsIffPred8 W v x₁ y₁) (3 * (2 * ℓ + W.a₁) / v) =
      IsAbelianHeightsIffPred8 W v (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, abelianHeightsDef_326,
    abelianHeightsDef_380, IsAbelianHeightsIffPred8, b₂]
  field_simp
  ring

private noncomputable def absDef_394 (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    W.toAffine.Point → (abelianHeightsDef_326 W v).toAffine.Point
  | .zero => .zero
  | .some x y h =>
    .some (abelianHeightsDef_380 W v x) (IsAbelianHeightsIffPred8 W v x y) ((abelian_heights_iff_lem_26 core_arithmetic_eq_lem_15176 x y).2 h)

private noncomputable def abelianHeightsDef_686 (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    W.toAffine.Point →+ (abelianHeightsDef_326 W v).toAffine.Point where
  toFun := absDef_394 core_arithmetic_eq_lem_15176
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
    · have h' := (abelian_heights_iff_lem_92 core_arithmetic_eq_lem_15176).2 hxy
      rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      exact (Affine.Point.add_of_Y_eq h'.1 h'.2).symm
    · have h' := fun h => hxy ((abelian_heights_iff_lem_92 (v := v) core_arithmetic_eq_lem_15176).1 h)
      rw [Affine.Point.add_some hxy]
      simp only [absDef_394]
      rw [Affine.Point.add_some h', Affine.Point.some.injEq, abelian_heights_eq_lem_2026 core_arithmetic_eq_lem_15176 h₁.1 h₂.1 hxy,
        abelian_heights_eq_lem_38 core_arithmetic_eq_lem_15176, abelian_heights_eq_lem_1756 core_arithmetic_eq_lem_15176]
      exact ⟨rfl, rfl⟩

private lemma abelian_heights_eq_lem_2966 (core_arithmetic_eq_lem_15176 : v ≠ 0) {x y : ℚ} (h : W.toAffine.Nonsingular x y) :
    abelianHeightsDef_686 core_arithmetic_eq_lem_15176 (.some x y h) =
      .some (abelianHeightsDef_380 W v x) (IsAbelianHeightsIffPred8 W v x y) ((abelian_heights_iff_lem_26 core_arithmetic_eq_lem_15176 x y).2 h) :=
  rfl

private lemma bij_abs_eq_lem_4 (core_arithmetic_eq_lem_15176 : v ≠ 0) : Function.Bijective (abelianHeightsDef_686 (W := W) core_arithmetic_eq_lem_15176) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · exact absurd h (by rw [abelian_heights_eq_lem_2966]; exact fun h => nomatch h)
    · exact absurd h (by rw [abelian_heights_eq_lem_2966]; exact fun h => nomatch h)
    · rw [abelian_heights_eq_lem_2966, abelian_heights_eq_lem_2966, Affine.Point.some.injEq] at h
      obtain ⟨hx, hy⟩ := h
      obtain rfl := (abelian_heights_iff_lem_120 core_arithmetic_eq_lem_15176).1 hx
      have hy' : y₁ = y₂ := by
        simp only [IsAbelianHeightsIffPred8] at hy
        field_simp at hy
        linarith
      subst hy'
      rfl
  · rintro (_ | ⟨x', y', h'⟩)
    · exact ⟨.zero, rfl⟩
    · obtain ⟨x, rfl⟩ : ∃ x, abelianHeightsDef_380 W v x = x' :=
        ⟨(v ^ 2 * x' - 3 * W.b₂) / 36, by simp only [abelianHeightsDef_380]; field_simp; ring⟩
      obtain ⟨y, rfl⟩ : ∃ y, IsAbelianHeightsIffPred8 W v x y = y' :=
        ⟨(v ^ 3 * y' / 108 - W.a₁ * x - W.a₃) / 2, by simp only [IsAbelianHeightsIffPred8]; field_simp; ring⟩
      exact ⟨.some x y ((abelian_heights_iff_lem_26 core_arithmetic_eq_lem_15176 x y).1 h'), rfl⟩

end Substitution

section Heights

open Height

private lemma log_height_le_lem_142 (a b x : ℚ) :
    logHeight₁ (a * x + b) ≤
      logHeight₁ x + (totalWeight ℚ * Real.log 2 + logHeight₁ a + logHeight₁ b) := by
  have h1 := logHeight₁_add_le (a * x) b
  have h2 := logHeight₁_mul_le a x
  linarith

variable {W : WeierstrassCurve ℚ} {v : ℚ}

private lemma abs_le_lem_1760 (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    ∃ K : ℝ, ∀ P : W.toAffine.Point, |(abelianHeightsDef_686 core_arithmetic_eq_lem_15176 P).naiveHeight - P.naiveHeight| ≤ K := by
  set K₁ := totalWeight ℚ * Real.log 2 + logHeight₁ (36 / v ^ 2) + logHeight₁ (3 * W.b₂ / v ^ 2)
  set K₂ := totalWeight ℚ * Real.log 2 + logHeight₁ (v ^ 2 / 36) + logHeight₁ (-W.b₂ / 12)
  have hK₂ : 0 ≤ K₂ := by
    have := zero_le_logHeight₁ (v ^ 2 / 36)
    have := zero_le_logHeight₁ (-W.b₂ / 12)
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (totalWeight ℚ)) (Real.log_pos
      (by norm_num : (1 : ℝ) < 2)).le
    linarith
  refine ⟨max K₁ K₂, ?_⟩
  rintro (_ | ⟨x, y, h⟩)
  · change |(0 : (abelianHeightsDef_326 W v).toAffine.Point).naiveHeight -
      (0 : W.toAffine.Point).naiveHeight| ≤ _
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.naiveHeight_eq_logHeight₁,
      Affine.Point.xRep_zero, Affine.Point.xRep_zero]
    simpa using le_max_of_le_right hK₂
  · rw [abelian_heights_eq_lem_2966, Affine.Point.naiveHeight_eq_logHeight₁,
      Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some, Affine.Point.xRep_some]
    simp only [Matrix.cons_val_zero]
    have e1 : abelianHeightsDef_380 W v x = 36 / v ^ 2 * x + 3 * W.b₂ / v ^ 2 := by
      simp only [abelianHeightsDef_380]
      ring
    have e2 : x = v ^ 2 / 36 * abelianHeightsDef_380 W v x + -W.b₂ / 12 := by
      simp only [abelianHeightsDef_380]
      field_simp
      ring
    have h1 := log_height_le_lem_142 (36 / v ^ 2) (3 * W.b₂ / v ^ 2) x
    have h2 := log_height_le_lem_142 (v ^ 2 / 36) (-W.b₂ / 12) (abelianHeightsDef_380 W v x)
    rw [← e1] at h1
    rw [← e2] at h2
    rw [abs_sub_le_iff]
    constructor
    · linarith [le_max_left K₁ K₂]
    · linarith [le_max_right K₁ K₂]

private lemma abs_exists_lem_434 (core_arithmetic_eq_lem_15176 : v ≠ 0) (W' : WeierstrassCurve ℚ)
    (hW' : W' = abelianHeightsDef_326 W v) :
    ∃ (e : W.toAffine.Point ≃+ W'.toAffine.Point) (K : ℝ),
      ∀ P, |(e P).naiveHeight - P.naiveHeight| ≤ K := by
  subst hW'
  obtain ⟨K, hK⟩ := abs_le_lem_1760 (W := W) core_arithmetic_eq_lem_15176
  exact ⟨AddEquiv.ofBijective (abelianHeightsDef_686 core_arithmetic_eq_lem_15176) (bij_abs_eq_lem_4 core_arithmetic_eq_lem_15176), K, hK⟩

end Heights

private lemma tendsto_eq_of_abs_lem_8 {f g : ℕ → ℝ} {K L : ℝ} (hK : ∀ m, |g m - f m| ≤ K)
    (hg : Tendsto (fun m => g m / 4 ^ m) atTop (𝓝 L)) :
    Tendsto (fun m => f m / 4 ^ m) atTop (𝓝 L) := by
  have h0 : Tendsto (fun m : ℕ => K / (4 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hd : Tendsto (fun m => (g m - f m) / 4 ^ m) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) h0
    have h_le_hyp_14694 : (0 : ℝ) < 4 ^ m := pow_pos (by norm_num) m
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h_le_hyp_14694]
    exact div_le_div_of_nonneg_right (hK m) h_le_hyp_14694.le
  have := hg.sub hd
  simp only [sub_zero] at this
  refine this.congr fun m => ?_
  ring

private lemma abelian_heights_le_lem_682 (artin_galois_exists_of_submodule_matrix_lem : IsAbelianHeightsNeZeroPred84) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hW : IsGloballyMinimal W) (w : ℕ) (hw : 0 < w) (h4 : (w : ℤ) ^ 4 ∣ 27 * W.c₄)
    (core_arithmetic_eq_lem_23628 : (w : ℤ) ^ 6 ∣ 54 * W.c₆) : w ≤ 36 := by
  obtain ⟨d, hd⟩ := Nat.gcd_dvd_left w 6
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_right w 6
  have hg : 0 < Nat.gcd w 6 := Nat.gcd_pos_of_pos_right w (by norm_num : 0 < 6)
  have hcop : Nat.Coprime d k := by
    have := Nat.coprime_div_gcd_div_gcd (m := w) (n := 6) hg
    have e1 : w / Nat.gcd w 6 = d :=
      Nat.div_eq_of_eq_mul_left hg (by rw [mul_comm]; exact hd)
    have e2 : 6 / Nat.gcd w 6 = k :=
      Nat.div_eq_of_eq_mul_left hg (by rw [mul_comm]; exact hk)
    rwa [e1, e2] at this
  have core_arithmetic_exists_lem_828 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, mul_zero] at hd
      omega
    · exact h
  have h_ne_zero_hyp_186 : ((Nat.gcd w 6 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hwz : (w : ℤ) = (Nat.gcd w 6 : ℤ) * d := by exact_mod_cast hd
  have h_eq_hyp_2476 : (6 : ℤ) = (Nat.gcd w 6 : ℤ) * k := by exact_mod_cast hk
  have hcz : IsCoprime (d : ℤ) (k : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have h_eq_hyp_7690 : (d : ℤ) ^ 4 ∣ W.c₄ := by
    have : (w : ℤ) ^ 4 ∣ 6 ^ 4 * W.c₄ := h4.trans ⟨48, by ring⟩
    rw [hwz, h_eq_hyp_2476, mul_pow, mul_pow, mul_assoc] at this
    exact (hcz.pow (m := 4) (n := 4)).dvd_of_dvd_mul_left
      ((mul_dvd_mul_iff_left (pow_ne_zero 4 h_ne_zero_hyp_186)).1 this)
  have h_eq_hyp_34 : (d : ℤ) ^ 6 ∣ W.c₆ := by
    have : (w : ℤ) ^ 6 ∣ 6 ^ 6 * W.c₆ := core_arithmetic_eq_lem_23628.trans ⟨864, by ring⟩
    rw [hwz, h_eq_hyp_2476, mul_pow, mul_pow, mul_assoc] at this
    exact (hcz.pow (m := 6) (n := 6)).dvd_of_dvd_mul_left
      ((mul_dvd_mul_iff_left (pow_ne_zero 6 h_ne_zero_hyp_186)).1 this)
  have h_le_hyp_7436 : d ≤ 6 := artin_galois_exists_of_submodule_matrix_lem W hΔ hW d core_arithmetic_exists_lem_828 h_eq_hyp_7690 h_eq_hyp_34
  have h_le_hyp_6990 : Nat.gcd w 6 ≤ 6 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right w 6)
  rw [hd]
  calc Nat.gcd w 6 * d ≤ 6 * 6 := Nat.mul_le_mul h_le_hyp_6990 h_le_hyp_7436
    _ = 36 := by norm_num

private lemma log_le_lem_1022 : ∃ c : ℝ, 0 < c ∧ ∀ X M : ℝ, 1 ≤ X → X ≤ 36 ^ 12 * M →
    c * Real.log X ≤ Real.log (max M 2) := by
  obtain ⟨N, h_step_hyp_57466⟩ : ∃ N : ℝ, N = 36 ^ 12 := ⟨_, rfl⟩
  have hN : 2 ≤ N := by rw [h_step_hyp_57466]; norm_num
  have h_log_le_hyp_632 : 0 < Real.log N := Real.log_pos (by linarith)
  have h_log_eq_hyp_6 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_hyp_18246 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
  refine ⟨Real.log 2 / (2 * Real.log N), by positivity, fun X M hX h_step_hyp_34626 => ?_⟩
  rw [← h_step_hyp_57466] at h_step_hyp_34626
  have hc : Real.log 2 / (2 * Real.log N) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 / 2 * (2 * Real.log N) = Real.log N := by ring
    linarith
  have h_log_le_hyp_386 : 0 ≤ Real.log X := Real.log_nonneg hX
  have h_eq_hyp_1844 : Real.log 2 ≤ Real.log (max M 2) := Real.log_le_log (by norm_num) (le_max_right _ _)
  rcases le_or_gt X (N ^ 2) with h_step_hyp_47216 | h_eq_hyp_6426
  · have : Real.log X ≤ 2 * Real.log N := by
      calc Real.log X ≤ Real.log (N ^ 2) := Real.log_le_log (by linarith) h_step_hyp_47216
        _ = 2 * Real.log N := by rw [Real.log_pow]; push_cast; ring
    calc Real.log 2 / (2 * Real.log N) * Real.log X
        ≤ Real.log 2 / (2 * Real.log N) * (2 * Real.log N) := by gcongr
      _ = Real.log 2 := by field_simp
      _ ≤ _ := h_eq_hyp_1844
  · have h_le_hyp_1950 : 0 < N := by linarith
    have hM : X / N ≤ M := by   rw [div_le_iff₀ h_le_hyp_1950]; linarith
    have h_step_hyp_39138 : 0 < X / N := by positivity
    have h1 : Real.log X - Real.log N ≤ Real.log (max M 2) := by
      rw [← Real.log_div (by linarith) h_le_hyp_1950.ne']
      exact Real.log_le_log h_step_hyp_39138 (hM.trans (le_max_left _ _))
    have h2 : 2 * Real.log N <  Real.log X := by
      calc 2 * Real.log N = Real.log (N ^ 2) := by rw [Real.log_pow]; push_cast; ring
        _ < Real.log X := Real.log_lt_log (by positivity) h_eq_hyp_6426
    calc Real.log 2 / (2 * Real.log N) * Real.log X ≤ 1 / 2 * Real.log X := by gcongr
      _ ≤ _ := by linarith

public theorem abelian_heights_eq_lem_748 : IsMatrixLinearEqPred276 := by
  intro artin_galois_exists_of_submodule_matrix_lem h_eq_hyp_9272
  obtain ⟨c, hc, hsize⟩ := log_le_lem_1022
  refine ⟨c, hc, fun W hΔ hW => ?_⟩
  have hbound := abelian_heights_le_lem_682 artin_galois_exists_of_submodule_matrix_lem W hΔ hW
  have hP1 : ((1 : ℕ) : ℤ) ^ 4 ∣ 27 * W.c₄ ∧ ((1 : ℕ) : ℤ) ^ 6 ∣ 54 * W.c₆ := by simp
  obtain ⟨h_lt_hyp_562, h_ne_zero_hyp_1914⟩ := Nat.findGreatest_spec
    (P := fun u : ℕ => (u : ℤ) ^ 4 ∣ 27 * W.c₄ ∧ (u : ℤ) ^ 6 ∣ 54 * W.c₆) (m := 1) (n := 36)
    (by norm_num) hP1
  set u := Nat.findGreatest
    (fun u : ℕ => (u : ℤ) ^ 4 ∣ 27 * W.c₄ ∧ (u : ℤ) ^ 6 ∣ 54 * W.c₆) 36 with h_step_hyp_27284
  have hu1 : 1 ≤ u := Nat.le_findGreatest (by norm_num) hP1
  have h_step_hyp_57598 : u ≤ 36 := Nat.findGreatest_le 36
  obtain ⟨a, ha⟩ := h_lt_hyp_562
  obtain ⟨b, hb⟩ := h_ne_zero_hyp_1914
  have core_arithmetic_eq_lem_15176 : (u : ℚ) ≠ 0 := by
    have : (0 : ℚ) < u := by exact_mod_cast hu1
    exact this.ne'
  have haq : (27 : ℚ) * W.c₄ = (u : ℚ) ^ 4 * a := by exact_mod_cast ha
  have hbq : (54 : ℚ) * W.c₆ = (u : ℚ) ^ 6 * b := by exact_mod_cast hb
  have h_mem_hyp_2010 : abelianHeightsDef_798 (-a) (-b) = abelianHeightsDef_326 (W.baseChange ℚ) u := by
    ext
    · rfl
    · rfl
    · rfl
    · simp only [abelianHeightsDef_798, abelianHeightsDef_326, WeierstrassCurve.baseChange, map_c₄,
        algebraMap_int_eq, eq_intCast]
      push_cast
      rw [eq_div_iff (by positivity)]
      linear_combination haq
    · simp only [abelianHeightsDef_798, abelianHeightsDef_326, WeierstrassCurve.baseChange, map_c₆,
        algebraMap_int_eq, eq_intCast]
      push_cast
      rw [eq_div_iff (by positivity)]
      linear_combination hbq
  have hdisc : wittSubspaceDef_222 (-a) (-b) ≠ 0 := by
    intro h
    apply hΔ
    have hrel := W.c_relation
    have e1 : ((u : ℤ) ^ 4 * a) ^ 3 = (27 * W.c₄) ^ 3 := by rw [ha]
    have e2 : ((u : ℤ) ^ 6 * b) ^ 2 = (54 * W.c₆) ^ 2 := by rw [hb]
    have key : wittSubspaceDef_222 (-a) (-b) * (u : ℤ) ^ 12 = -78732 * (1728 * W.Δ) := by
      simp only [wittSubspaceDef_222]
      linear_combination -4 * e1 + 27 * e2 + 78732 * hrel
    rw [h, zero_mul] at key
    linarith
  have h_step_hyp_26672 : IsPrimeDvdPred4 (-a) (-b) := by
    intro p hp ⟨h_le_hyp_6776, h_le_hyp_4154⟩
    have h_dvd_hyp_6 : ((u * p : ℕ) : ℤ) ^ 4 ∣ 27 * W.c₄ := by
      rw [ha]
      push_cast
      rw [mul_pow]
      exact mul_dvd_mul_left _ (dvd_neg.1 h_le_hyp_6776)
    have h_step_hyp_60646 : ((u * p : ℕ) : ℤ) ^ 6 ∣ 54 * W.c₆ := by
      rw [hb]
      push_cast
      rw [mul_pow]
      exact mul_dvd_mul_left _ (dvd_neg.1 h_le_hyp_4154)
    have mvpoly_poly_ideal_exists_lem_42 : u * p ≤ u :=
      Nat.le_findGreatest (hbound _ (Nat.mul_pos hu1 hp.pos) h_dvd_hyp_6 h_step_hyp_60646) ⟨h_dvd_hyp_6, h_step_hyp_60646⟩
    have hp1 : p ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using mvpoly_poly_ideal_exists_lem_42) hu1
    have := hp.two_le
    omega
  have log_height_finrank_log_le_lem_8 : c * log (normDef (W.map (Int.castRingHom ℂ))) ≤ logAbsDef (-a) (-b) := by
    have hX : normDef (W.map (Int.castRingHom ℂ)) =
        max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) := by
      simp only [normDef, map_c₄, map_c₆, eq_intCast, Complex.norm_intCast]
    rw [hX, logAbsDef]
    apply hsize
    · by_cases h4 : W.c₄ = 0
      · have core_arithmetic_eq_lem_23628 : W.c₆ ≠ 0 := by
          intro core_arithmetic_eq_lem_23628
          apply hΔ
          have := W.c_relation
          rw [h4, core_arithmetic_eq_lem_23628] at this
          linarith
        have : (1 : ℝ) ≤ |(W.c₆ : ℝ)| := by exact_mod_cast Int.one_le_abs core_arithmetic_eq_lem_23628
        exact le_max_of_le_right (one_le_pow₀ this)
      · have : (1 : ℝ) ≤ |(W.c₄ : ℝ)| := by exact_mod_cast Int.one_le_abs h4
        exact le_max_of_le_left (one_le_pow₀ this)
    · have hu' : (u : ℝ) ≤ 36 := by exact_mod_cast h_step_hyp_57598
      have h_ne_zero_hyp_1544 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
      have matrix_linear_eq_zero_lem_1486 : (27 : ℝ) * W.c₄ = (u : ℝ) ^ 4 * a := by exact_mod_cast ha
      have h_step_hyp_47926 : (54 : ℝ) * W.c₆ = (u : ℝ) ^ 6 * b := by exact_mod_cast hb
      have matrix_linear_eq_lem_13958 := congrArg abs matrix_linear_eq_zero_lem_1486
      have artin_galois_le_lem_2990 := congrArg abs h_step_hyp_47926
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 27),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ 4)] at matrix_linear_eq_lem_13958
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 54),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ 6)] at artin_galois_le_lem_2990
      have core_arithmetic_le_lem_3792 : |(W.c₄ : ℝ)| ≤ 36 ^ 4 * |(a : ℝ)| := by
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_ne_zero_hyp_1544 hu' 4) (abs_nonneg (a : ℝ))
        linarith [abs_nonneg (W.c₄ : ℝ)]
      have core_arithmetic_le_lem_5848 : |(W.c₆ : ℝ)| ≤ 36 ^ 6 * |(b : ℝ)| := by
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_ne_zero_hyp_1544 hu' 6) (abs_nonneg (b : ℝ))
        linarith [abs_nonneg (W.c₆ : ℝ)]
      have prop_fld_1064 : |(W.c₄ : ℝ)| ^ 3 ≤ 36 ^ 12 * |(a : ℝ)| ^ 3 := by
        calc |(W.c₄ : ℝ)| ^ 3 ≤ (36 ^ 4 * |(a : ℝ)|) ^ 3 :=
              pow_le_pow_left₀ (abs_nonneg _) core_arithmetic_le_lem_3792 3
          _ = 36 ^ 12 * |(a : ℝ)| ^ 3 := by ring
      have h_eq_hyp_8372 : |(W.c₆ : ℝ)| ^ 2 ≤ 36 ^ 12 * (b : ℝ) ^ 2 := by
        calc |(W.c₆ : ℝ)| ^ 2 ≤ (36 ^ 6 * |(b : ℝ)|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) core_arithmetic_le_lem_5848 2
          _ = 36 ^ 12 * (b : ℝ) ^ 2 := by rw [mul_pow, sq_abs]; ring
      push_cast
      rw [abs_neg, neg_sq]
      refine max_le (prop_fld_1064.trans ?_) (h_eq_hyp_8372.trans ?_)
      · gcongr
        exact le_max_left _ _
      · gcongr
        exact le_max_right _ _
  obtain ⟨e, K, hK⟩ := abs_exists_lem_434 (W := W.baseChange ℚ) core_arithmetic_eq_lem_15176 (abelianHeightsDef_798 (-a) (-b)) h_mem_hyp_2010
  refine ⟨-a, -b, e, hdisc, h_step_hyp_26672, log_height_finrank_log_le_lem_8, fun P => ?_⟩
  unfold matrixLinearDef_1100
  refine Tendsto.limUnder_eq (tendsto_eq_of_abs_lem_8 (f := fun m => ((2 ^ m) • P).naiveHeight)
    (g := fun m => ((2 ^ m) • e P).naiveHeight) (K := K) (fun m => ?_)
    (h_eq_hyp_9272 (-a) (-b) hdisc (e P)))
  rw [← map_nsmul]
  exact hK _

end Corollaries
