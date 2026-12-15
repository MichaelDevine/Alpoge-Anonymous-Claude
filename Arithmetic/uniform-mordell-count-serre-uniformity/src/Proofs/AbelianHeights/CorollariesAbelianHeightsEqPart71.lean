module

public import Proofs.AbelianHeights.CorollariesPrimeSpectrum64

@[expose] public section

namespace Corollaries

open WeierstrassCurve
open scoped Classical

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma abelian_heights_eq_lem_1864 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {a b : K} (h : v b < v a) :
    v (a + b) = v a := by
  refine le_antisymm ((core_arithmetic_eq_lem_15176 a b).trans (max_le le_rfl h.le)) ?_
  by_contra hlt
  push Not at hlt
  have h1 := core_arithmetic_eq_lem_15176 (a + b) (-b)
  rw [add_neg_cancel_right, AbsoluteValue.map_neg] at h1
  exact absurd h1 (not_le.mpr (max_lt hlt h))

private lemma abelian_heights_lt_lem_104 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {a b : K} {c : ℝ} (ha : v a < c)
    (hb : v b < c) : v (a + b) < c :=
  (core_arithmetic_eq_lem_15176 a b).trans_lt (max_lt ha hb)

private lemma abelian_heights_le_lem_404 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {a b : K} {c : ℝ} (ha : v a ≤ c)
    (hb : v b ≤ c) : v (a + b) ≤ c :=
  (core_arithmetic_eq_lem_15176 a b).trans (max_le ha hb)

private lemma abs_le_lem_390 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact abelian_heights_le_lem_404 core_arithmetic_eq_lem_15176 ih (by simp)

private lemma abelian_heights_eq_of_prime_lem_24 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {p : ℕ} (hp : p.Prime) (prop_fld_1748 : 5 ≤ p)
    (hvp : v (p : K) < 1) : v (2 : K) = 1 := by
  have h_val_le_hyp_16 : v (2 : K) ≤ 1 := by simpa using abs_le_lem_390 core_arithmetic_eq_lem_15176 (K := K) 2
  refine le_antisymm h_val_le_hyp_16 ?_
  by_contra h2
  push Not at h2
  obtain ⟨m, hm⟩ : Odd p := hp.odd_of_ne_two (by omega)
  have h1 : (1 : K) = p + -(2 * m) := by rw [hm]; push_cast; ring
  have hlt : v (1 : K) < 1 := by
    rw [h1]
    refine abelian_heights_lt_lem_104 core_arithmetic_eq_lem_15176 hvp ?_
    rw [AbsoluteValue.map_neg, map_mul]
    have hm1 := abs_le_lem_390 core_arithmetic_eq_lem_15176 (K := K) m
    have h_le_hyp_11598 : 0 ≤ v (2 : K) := v.nonneg _
    nlinarith
  simp at hlt

private lemma abelian_heights_eq_lem_204 {W : WeierstrassCurve K} {x y : K} (h : W.toAffine.Equation x y) :
    (y - W.toAffine.negY x y) ^ 2 = twoCubic W x := by
  rw [Affine.equation_iff] at h
  simp only [Affine.negY, twoCubic, b₂, b₄, b₆]
  linear_combination 4 * h

private lemma abelian_heights_eq_lem_2930 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {W : WeierstrassCurve K} (hN : IsAbelianHeightsNeZeroPred68 v W) :
    v W.Δ = v W.b₈ := by
  obtain ⟨hb2, h_step_hyp_38566, h_step_hyp_34224, h_eq_hyp_462, h_step_hyp_27534⟩ := hN
  have h0 : 0 < v W.b₈ := v.pos h_step_hyp_27534
  have h4 : 0 ≤ v W.b₄ := v.nonneg _
  have core_arithmetic_eq_lem_23628 : 0 ≤ v W.b₆ := v.nonneg _
  have h_step_hyp_54056 : v (8 : K) ≤ 1 := by simpa using abs_le_lem_390 core_arithmetic_eq_lem_15176 (K := K) 8
  have h_step_hyp_16966 : v (27 : K) ≤ 1 := by simpa using abs_le_lem_390 core_arithmetic_eq_lem_15176 (K := K) 27
  have h_le_hyp_2078 : v (9 : K) ≤ 1 := by simpa using abs_le_lem_390 core_arithmetic_eq_lem_15176 (K := K) 9
  have h_dvd_hyp_98 : 0 ≤ v (8 : K) := v.nonneg _
  have h_eq_hyp_3496 : 0 ≤ v (27 : K) := v.nonneg _
  have h_eq_hyp_32 : 0 ≤ v (9 : K) := v.nonneg _
  have hsq : v W.b₈ ^ 2 < v W.b₈ := by nlinarith
  have h_le_hyp_7168 : v W.b₄ ^ 3 ≤ v W.b₈ ^ 2 := by
    calc v W.b₄ ^ 3 ≤ v W.b₈ ^ 3 := by gcongr
      _ ≤ v W.b₈ ^ 2 := pow_le_pow_of_le_one h0.le h_eq_hyp_462.le (by norm_num)
  rw [Δ, show -W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2 + 9 * W.b₂ * W.b₄ * W.b₆ =
      -(W.b₂ ^ 2 * W.b₈) + (-(8 * W.b₄ ^ 3) + -(27 * W.b₆ ^ 2) + 9 * W.b₂ * W.b₄ * W.b₆) by ring]
  rw [abelian_heights_eq_lem_1864 core_arithmetic_eq_lem_15176]
  · rw [AbsoluteValue.map_neg, map_mul, map_pow, hb2, one_pow, one_mul]
  · rw [AbsoluteValue.map_neg, map_mul, map_pow, hb2, one_pow, one_mul]
    refine abelian_heights_lt_lem_104 core_arithmetic_eq_lem_15176 (abelian_heights_lt_lem_104 core_arithmetic_eq_lem_15176 ?_ ?_) ?_
    · rw [AbsoluteValue.map_neg, map_mul, map_pow]
      nlinarith [pow_nonneg h4 3]
    · rw [AbsoluteValue.map_neg, map_mul, map_pow]
      have : v W.b₆ ^ 2 ≤ v W.b₈ ^ 2 := by gcongr
      nlinarith [pow_nonneg core_arithmetic_eq_lem_23628 2]
    · rw [map_mul, map_mul, map_mul, hb2, mul_one]
      have : v W.b₄ * v W.b₆ ≤ v W.b₈ ^ 2 := by rw [sq]; exact mul_le_mul h_step_hyp_38566 h_step_hyp_34224 core_arithmetic_eq_lem_23628 h0.le
      nlinarith [mul_nonneg h4 core_arithmetic_eq_lem_23628]

private lemma abelian_heights_eq_lem_2114 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : IsAbelianHeightsNeZeroPred68 v W) (h2 : v (2 : K) = 1) {x : K} (hx : 1 < v x) :
    v (twoCubic W x) = v x ^ 3 := by
  obtain ⟨hb2, h_step_hyp_38566, h_step_hyp_34224, h_eq_hyp_462, -⟩ := id hN
  have h4 : v (4 : K) = 1 := by rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have h_le_hyp_5608 : v W.b₄ < 1 := h_step_hyp_38566.trans_lt h_eq_hyp_462
  have h_lt_hyp_514 : v W.b₆ < 1 := h_step_hyp_34224.trans_lt h_eq_hyp_462
  have h_step_hyp_61454 : 0 ≤ v W.b₄ := v.nonneg _
  have hx2 : v x ^ 2 < v x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  have hx1 : v x < v x ^ 2 := by nlinarith
  unfold twoCubic
  rw [add_assoc, add_assoc, abelian_heights_eq_lem_1864 core_arithmetic_eq_lem_15176]
  · rw [map_mul, map_pow, h4, one_mul]
  · rw [map_mul, map_pow, h4, one_mul]
    refine abelian_heights_lt_lem_104 core_arithmetic_eq_lem_15176 ?_ (abelian_heights_lt_lem_104 core_arithmetic_eq_lem_15176 ?_ ?_)
    · rw [map_mul, map_pow, hb2, one_mul]
      exact hx2
    · rw [map_mul, map_mul, h2, one_mul]
      nlinarith
    · nlinarith

private lemma abelian_heights_lt_lem_114 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : IsAbelianHeightsNeZeroPred68 v W) (h2 : v (2 : K) = 1) {x y : K} (h : W.toAffine.Nonsingular x y)
    (hy : y ≠ W.toAffine.negY x y) (hx : v x = 1) (hψ : v (twoCubic W x) < 1) :
    1 < v ((Affine.Point.some x y h + Affine.Point.some x y h).xRep 0) := by
  obtain ⟨-, h_step_hyp_38566, h_step_hyp_34224, h_eq_hyp_462, -⟩ := id hN
  rw [Affine.Point.xRep_add_self_of_Y_ne h hy]
  simp only [Matrix.cons_val_zero]
  have h_ne_zero_hyp_1598 : twoCubic W x ≠ 0 := by
    rw [← abelian_heights_eq_lem_204 h.1]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hy)
  change 1 < v ((x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) / twoCubic W x)
  have hnum : v (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) = 1 := by
    rw [show x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ =
      x ^ 4 + -(W.b₄ * x ^ 2 + 2 * W.b₆ * x + W.b₈) by ring]
    rw [abelian_heights_eq_lem_1864 core_arithmetic_eq_lem_15176] <;> rw [map_pow, hx, one_pow]
    rw [AbsoluteValue.map_neg]
    refine abelian_heights_lt_lem_104 core_arithmetic_eq_lem_15176 (abelian_heights_lt_lem_104 core_arithmetic_eq_lem_15176 ?_ ?_) h_eq_hyp_462
    · rw [map_mul, map_pow, hx, one_pow, mul_one]
      exact h_step_hyp_38566.trans_lt h_eq_hyp_462
    · rw [map_mul, map_mul, h2, hx, one_mul, mul_one]
      exact h_step_hyp_34224.trans_lt h_eq_hyp_462
  rw [map_div₀, hnum, one_lt_div (v.pos h_ne_zero_hyp_1598)]
  exact hψ

private lemma abelian_heights_eq_zero_lem_42 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : IsAbelianHeightsNeZeroPred68 v W) (h2 : v (2 : K) = 1) {x y : K} (h : W.toAffine.Nonsingular x y)
    (hx : 1 < v x) :
    Affine.Point.some x y h + Affine.Point.some x y h = 0 ∨
      1 < v ((Affine.Point.some x y h + Affine.Point.some x y h).xRep 0) := by
  by_cases hy : y = W.toAffine.negY x y
  · exact Or.inl (Affine.Point.add_self_of_Y_eq hy)
  right
  obtain ⟨-, h_step_hyp_38566, h_step_hyp_34224, h_eq_hyp_462, -⟩ := id hN
  rw [Affine.Point.xRep_add_self_of_Y_ne h hy]
  simp only [Matrix.cons_val_zero]
  change 1 < v ((x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) / twoCubic W x)
  have hx0 : 0 < v x := by linarith
  have hx2 : v x ^ 2 < v x ^ 4 := pow_lt_pow_right₀ hx (by norm_num)
  have hx1 : v x < v x ^ 4 := by nlinarith
  have h_step_hyp_61454 : 0 ≤ v W.b₄ := v.nonneg _
  have hnum : v (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) = v x ^ 4 := by
    rw [show x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ =
      x ^ 4 + -(W.b₄ * x ^ 2 + 2 * W.b₆ * x + W.b₈) by ring]
    rw [abelian_heights_eq_lem_1864 core_arithmetic_eq_lem_15176] <;> rw [map_pow]
    rw [AbsoluteValue.map_neg]
    refine abelian_heights_lt_lem_104 core_arithmetic_eq_lem_15176 (abelian_heights_lt_lem_104 core_arithmetic_eq_lem_15176 ?_ ?_) (by nlinarith)
    · rw [map_mul, map_pow]
      nlinarith
    · rw [map_mul, map_mul, h2, one_mul]
      have h_lt_hyp_514 : v W.b₆ < 1 := h_step_hyp_34224.trans_lt h_eq_hyp_462
      nlinarith [v.nonneg W.b₆]
  rw [map_div₀, hnum, abelian_heights_eq_lem_2114 core_arithmetic_eq_lem_15176 hN h2 hx,
    show v x ^ 4 = v x * v x ^ 3 by ring, mul_div_cancel_right₀ _ (by positivity)]
  exact hx

private lemma abelian_heights_lt_lem_98 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : IsAbelianHeightsNeZeroPred68 v W) (h2 : v (2 : K) = 1) {x₁ x₂ tensorLiouvilleDef_130 wittSubspaceDef_836 : K} (hx : x₁ ≠ x₂)
    (hx₁ : 1 < v x₁) (hx₂ : 1 < v x₂)
    (hsum : (wittSubspaceDef_836 + tensorLiouvilleDef_130) * (x₁ - x₂) ^ 2 = 2 * x₁ * x₂ * (x₁ + x₂) + W.b₂ * x₁ * x₂ +
      W.b₄ * (x₁ + x₂) + W.b₆)
    (mvpoly_poly_tot_deg_le_lem_206 : tensorLiouvilleDef_130 * wittSubspaceDef_836 * (x₁ - x₂) ^ 2 =
      x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ - W.b₆ * (x₁ + x₂) - W.b₈) :
    1 < v tensorLiouvilleDef_130 := by
  obtain ⟨hb2, h_step_hyp_38566, h_step_hyp_34224, h_eq_hyp_462, -⟩ := id hN
  have hδ : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  set r₁ := v x₁ with hr₁
  set r₂ := v x₂ with hr₂
  have hR : v (x₁ + x₂) ≤ max r₁ r₂ := core_arithmetic_eq_lem_15176 x₁ x₂
  have hD : v (x₁ - x₂) ≤ max r₁ r₂ := by
    rw [sub_eq_add_neg]
    exact (core_arithmetic_eq_lem_15176 _ _).trans (by rw [AbsoluteValue.map_neg])
  have h_lt_hyp_346 : 1 < max r₁ r₂ := lt_max_of_lt_left hx₁
  have h_step_hyp_55524 : max r₁ r₂ < r₁ * r₂ := max_lt (by nlinarith) (by nlinarith)
  have hsq : r₁ * r₂ < (r₁ * r₂) ^ 2 := by nlinarith
  have h_le_hyp_5608 : v W.b₄ < 1 := h_step_hyp_38566.trans_lt h_eq_hyp_462
  have h_lt_hyp_514 : v W.b₆ < 1 := h_step_hyp_34224.trans_lt h_eq_hyp_462
  have h_step_hyp_61454 : 0 ≤ v W.b₄ := v.nonneg _
  have h_le_hyp_7758 : 0 ≤ v W.b₆ := v.nonneg _
  have hs0 : 0 ≤ v (x₁ + x₂) := v.nonneg _
  have hG : v (x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ - W.b₆ * (x₁ + x₂) - W.b₈) = (r₁ * r₂) ^ 2 := by
    rw [show x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ - W.b₆ * (x₁ + x₂) - W.b₈ =
      (x₁ * x₂) ^ 2 + -(W.b₄ * x₁ * x₂ + W.b₆ * (x₁ + x₂) + W.b₈) by ring]
    rw [abelian_heights_eq_lem_1864 core_arithmetic_eq_lem_15176] <;> rw [map_pow, map_mul]
    rw [AbsoluteValue.map_neg]
    refine abelian_heights_lt_lem_104 core_arithmetic_eq_lem_15176 (abelian_heights_lt_lem_104 core_arithmetic_eq_lem_15176 ?_ ?_) (by nlinarith)
    · rw [map_mul, map_mul]
      have : v W.b₄ * r₁ * r₂ ≤ 1 * r₁ * r₂ := by gcongr
      nlinarith
    · rw [map_mul]
      have : v W.b₆ * v (x₁ + x₂) ≤ 1 * max r₁ r₂ := by gcongr
      nlinarith
  have hA : v (2 * x₁ * x₂ * (x₁ + x₂) + W.b₂ * x₁ * x₂ + W.b₄ * (x₁ + x₂) + W.b₆) ≤
      r₁ * r₂ * max r₁ r₂ := by
    have h_le_hyp_15392 : r₁ * r₂ ≤ r₁ * r₂ * max r₁ r₂ := by nlinarith
    refine abelian_heights_le_lem_404 core_arithmetic_eq_lem_15176 (abelian_heights_le_lem_404 core_arithmetic_eq_lem_15176 (abelian_heights_le_lem_404 core_arithmetic_eq_lem_15176 ?_ ?_) ?_) ?_
    · rw [map_mul, map_mul, map_mul, h2, one_mul]
      exact mul_le_mul_of_nonneg_left hR (by positivity)
    · rw [map_mul, map_mul, hb2, one_mul]
      exact h_le_hyp_15392
    · rw [map_mul]
      have : v W.b₄ * v (x₁ + x₂) ≤ 1 * max r₁ r₂ := by gcongr
      nlinarith
    · nlinarith
  have hs := congrArg v hsum
  rw [map_mul, map_pow] at hs
  have hq := congrArg v mvpoly_poly_tot_deg_le_lem_206
  rw [map_mul, map_mul, map_pow, hG] at hq
  have h_lt_hyp_780 : 0 < v (x₁ - x₂) ^ 2 := pow_pos (v.pos hδ) 2
  have h_prod_le_hyp_10 : v (x₁ - x₂) ^ 2 ≤ max r₁ r₂ ^ 2 := pow_le_pow_left₀ (v.nonneg _) hD 2
  have h_step_hyp_24112 : max r₁ r₂ ^ 2 < (r₁ * r₂) ^ 2 := pow_lt_pow_left₀ h_step_hyp_55524 (by linarith) (by norm_num)
  by_contra hlt
  push Not at hlt
  have hp0 : 0 ≤ v tensorLiouvilleDef_130 := v.nonneg _
  have hm0 : 0 ≤ v wittSubspaceDef_836 := v.nonneg _
  have ht : 1 < v wittSubspaceDef_836 := by
    by_contra ht
    push Not at ht
    have h_step_hyp_13094 : v tensorLiouvilleDef_130 * v wittSubspaceDef_836 ≤ 1 := by nlinarith
    have : v tensorLiouvilleDef_130 * v wittSubspaceDef_836 * v (x₁ - x₂) ^ 2 ≤ 1 * v (x₁ - x₂) ^ 2 :=
      mul_le_mul_of_nonneg_right h_step_hyp_13094 h_lt_hyp_780.le
    linarith
  rw [abelian_heights_eq_lem_1864 core_arithmetic_eq_lem_15176 (show v tensorLiouvilleDef_130 < v wittSubspaceDef_836 by linarith)] at hs
  have h3 : v tensorLiouvilleDef_130 * (v wittSubspaceDef_836 * v (x₁ - x₂) ^ 2) ≤ 1 * (v wittSubspaceDef_836 * v (x₁ - x₂) ^ 2) :=
    mul_le_mul_of_nonneg_right hlt (by positivity)
  have h4 : (r₁ * r₂) ^ 2 ≤ r₁ * r₂ * max r₁ r₂ := by nlinarith
  nlinarith

private lemma abelian_heights_lt_lem_158 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : IsAbelianHeightsNeZeroPred68 v W) (h2 : v (2 : K) = 1) {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂)
    (hx₁ : 1 < v x₁) (hx₂ : 1 < v x₂) :
    1 < v ((Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂).xRep 0) := by
  obtain ⟨hb2, h_step_hyp_38566, h_step_hyp_34224, h_eq_hyp_462, -⟩ := id hN
  rw [Affine.Point.xRep_add_of_X_ne h₁ h₂ hx]
  simp only [Matrix.cons_val_zero]
  change 1 < v (((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) -
    (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) / (x₁ - x₂) ^ 2)
  have e₁ : y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁ = x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆ :=
    (Affine.equation_iff _ _).mp h₁.1
  have e₂ : y₂ ^ 2 + W.a₁ * x₂ * y₂ + W.a₃ * y₂ = x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆ :=
    (Affine.equation_iff _ _).mp h₂.1
  have hδ : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  set tensorLiouvilleDef_130 := ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) -
    (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) / (x₁ - x₂) ^ 2 with hxp
  set wittSubspaceDef_836 := ((y₁ + y₂ + W.a₁ * x₂ + W.a₃) ^ 2 +
    W.a₁ * (y₁ + y₂ + W.a₁ * x₂ + W.a₃) * (x₁ - x₂) -
    (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) / (x₁ - x₂) ^ 2 with hxm
  have hp : tensorLiouvilleDef_130 * (x₁ - x₂) ^ 2 = (y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) -
      (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hδ)
  have hm : wittSubspaceDef_836 * (x₁ - x₂) ^ 2 = (y₁ + y₂ + W.a₁ * x₂ + W.a₃) ^ 2 +
      W.a₁ * (y₁ + y₂ + W.a₁ * x₂ + W.a₃) * (x₁ - x₂) -
      (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hδ)
  clear_value tensorLiouvilleDef_130 wittSubspaceDef_836
  have hsum : (wittSubspaceDef_836 + tensorLiouvilleDef_130) * (x₁ - x₂) ^ 2 = 2 * x₁ * x₂ * (x₁ + x₂) + W.b₂ * x₁ * x₂ +
      W.b₄ * (x₁ + x₂) + W.b₆ := by
    rw [add_mul, hp, hm]
    simp only [b₂, b₄, b₆]
    linear_combination 2 * e₁ + 2 * e₂
  have h_eq_hyp_4438 : (tensorLiouvilleDef_130 * (x₁ - x₂) ^ 2) * (wittSubspaceDef_836 * (x₁ - x₂) ^ 2) = (x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ -
      W.b₆ * (x₁ + x₂) - W.b₈) * (x₁ - x₂) ^ 2 := by
    rw [hp, hm]
    linear_combination (norm := skip)
      (2 * x₁ * x₂ * (x₁ + x₂) + W.b₂ * x₁ * x₂ + W.b₄ * (x₁ + x₂) + W.b₆ - twoCubic W x₂ +
        (y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁ - (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆)) -
        3 * (y₂ ^ 2 + W.a₁ * x₂ * y₂ + W.a₃ * y₂ -
          (x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆))) * e₁ +
      (2 * x₁ * x₂ * (x₁ + x₂) + W.b₂ * x₁ * x₂ + W.b₄ * (x₁ + x₂) + W.b₆ - twoCubic W x₁ +
        (y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁ - (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆)) +
        (y₂ ^ 2 + W.a₁ * x₂ * y₂ + W.a₃ * y₂ - (x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆))) * e₂
    simp only [twoCubic, b₂, b₄, b₆, b₈]
    ring
  have mvpoly_poly_tot_deg_le_lem_206 : tensorLiouvilleDef_130 * wittSubspaceDef_836 * (x₁ - x₂) ^ 2 =
      x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ - W.b₆ * (x₁ + x₂) - W.b₈ := by
    refine mul_right_cancel₀ (pow_ne_zero 2 hδ) ?_
    linear_combination h_eq_hyp_4438
  exact abelian_heights_lt_lem_98 core_arithmetic_eq_lem_15176 hN h2 hx hx₁ hx₂ hsum mvpoly_poly_tot_deg_le_lem_206

private lemma core_arithmetic_lt_lem_466 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : IsAbelianHeightsNeZeroPred68 v W) (h2 : v (2 : K) = 1) {P Q : W.toAffine.Point}
    (hP : P = 0 ∨ 1 < v (P.xRep 0)) (hQ : Q = 0 ∨ 1 < v (Q.xRep 0)) :
    P + Q = 0 ∨ 1 < v ((P + Q).xRep 0) := by
  rcases hP with rfl | hP
  · rwa [zero_add]
  rcases hQ with rfl | hQ
  · rw [add_zero]
    exact Or.inr hP
  cases P with
  | zero => simp [← Affine.Point.zero_def] at hP
  | some x₁ y₁ h₁ =>
  cases Q with
  | zero => simp [← Affine.Point.zero_def] at hQ
  | some x₂ y₂ h₂ =>
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hP hQ
  by_cases hx : x₁ = x₂
  · subst hx
    rcases Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with rfl | hy
    · exact abelian_heights_eq_zero_lem_42 core_arithmetic_eq_lem_15176 hN h2 h₁ hP
    · exact Or.inl (Affine.Point.add_of_Y_eq rfl hy)
  · exact Or.inr (abelian_heights_lt_lem_158 core_arithmetic_eq_lem_15176 hN h2 h₁ h₂ hx hP hQ)

private lemma abelian_heights_eq_zero_lem_70 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : IsAbelianHeightsNeZeroPred68 v W) (h2 : v (2 : K) = 1) {R : W.toAffine.Point}
    (hR : R = 0 ∨ 1 < v (R.xRep 0)) (m : ℕ) : m • R = 0 ∨ 1 < v ((m • R).xRep 0) := by
  induction m with
  | zero => exact Or.inl (zero_nsmul R)
  | succ m ih =>
    rw [succ_nsmul]
    exact core_arithmetic_lt_lem_466 core_arithmetic_eq_lem_15176 hN h2 ih hR

private lemma abelian_heights_le_of_prime_lem_20 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : IsAbelianHeightsNeZeroPred68 v W) (h2 : v (2 : K) = 1) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {Q : W.toAffine.Point} (hpQ : p • Q = 0) (hQ : Q ≠ 0) (hpos : abelianHeightsDef_714 v W Q = 1) :
    1 ≤ v (twoCubic W (Q.xRep 0)) := by
  have hodd : (p + 1) / 2 * 2 = p + 1 := by
    have := hp.odd_of_ne_two hp2
    obtain ⟨m, rfl⟩ := this
    omega
  have h_step_hyp_2524 : ((p + 1) / 2) • (Q + Q) = Q := by
    rw [← two_nsmul, smul_smul, hodd, succ_nsmul, hpQ, zero_add]
  cases Q with
  | zero => exact absurd (Affine.Point.zero_def).symm hQ
  | some x y h =>
  have h_eq_hyp_462 := hN.2.2.2.1
  have hx : 1 ≤ v x := by
    by_contra hlt
    push Not at hlt
    have hsq : √(v W.b₈) < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using h_eq_hyp_462)
    have : abelianHeightsDef_714 v W (Affine.Point.some x y h) < 1 := by
      unfold abelianHeightsDef_714
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
      exact max_lt (min_lt_of_left_lt hlt) hsq
    linarith
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
  by_contra hψ
  push Not at hψ
  have hx1 : v x = 1 := by
    refine le_antisymm (not_lt.mp fun h' => ?_) hx
    rw [abelian_heights_eq_lem_2114 core_arithmetic_eq_lem_15176 hN h2 h'] at hψ
    have : 1 < v x ^ 3 := one_lt_pow₀ h' (by norm_num)
    linarith
  have hy : y ≠ W.toAffine.negY x y := by
    intro hy
    rw [Affine.Point.add_self_of_Y_eq hy, nsmul_zero] at h_step_hyp_2524
    exact hQ h_step_hyp_2524.symm
  have hD := abelian_heights_lt_lem_114 core_arithmetic_eq_lem_15176 hN h2 h hy hx1 hψ
  rcases abelian_heights_eq_zero_lem_70 core_arithmetic_eq_lem_15176 hN h2 (Or.inr hD) ((p + 1) / 2) with h0 | h1
  · rw [h_step_hyp_2524] at h0
    exact hQ h0
  · rw [h_step_hyp_2524] at h1
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h1
    linarith

theorem abelian_heights_eq_lem_2040 : PrimeStruct92 := by
  intro K _ v W p T core_arithmetic_eq_lem_15176 hN hp prop_fld_1748 hvp hT hpos
  have h2 := abelian_heights_eq_of_prime_lem_24 core_arithmetic_eq_lem_15176 hp prop_fld_1748 hvp
  have hΔ := abelian_heights_eq_lem_2930 core_arithmetic_eq_lem_15176 hN
  have h_lt_hyp_264 : 0 < v W.b₈ := v.pos hN.2.2.2.2
  have hpT : p • T = 0 := hT ▸ addOrderOf_nsmul_eq_zero T
  have hk : ∀ k ∈ Finset.Ico 1 p, 1 ≤ v (twoCubic W ((k • T).xRep 0)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    refine abelian_heights_le_of_prime_lem_20 core_arithmetic_eq_lem_15176 hN h2 hp (by omega) ?_ ?_ (hpos k)
    · rw [smul_comm, hpT, smul_zero]
    · intro h0
      have := addOrderOf_dvd_of_nsmul_eq_zero h0
      rw [hT] at this
      have := Nat.le_of_dvd (by omega) this
      omega
  unfold abelianHeightsDef_502
  rw [map_div₀, map_pow, map_pow, map_prod, hΔ]
  have h1 : 1 ≤ ∏ k ∈ Finset.Ico 1 p, v (twoCubic W ((k • T).xRep 0)) := Finset.one_le_prod₀ hk
  rw [div_mul_cancel₀ _ (pow_ne_zero _ h_lt_hyp_264.ne')]
  exact one_le_pow₀ h1

end Corollaries
