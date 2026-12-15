module

public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPrimePart4
public import Proofs.AbelianHeights.CorollariesAlgebraAbs580

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField WeierstrassCurve

section h_step_hyp_19862

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (D : Γ)

private def abelianHeightsDef_32 (k : ℕ) (a : K) : Γ := v a ^ 12 / D ^ k

private lemma abelian_heights_eq_lem_2612 (k l : ℕ) (a b : K) :
    abelianHeightsDef_32 v D (k + l) (a * b) = abelianHeightsDef_32 v D k a * abelianHeightsDef_32 v D l b := by
  simp only [abelianHeightsDef_32, map_mul, mul_pow, pow_add, mul_div_mul_comm]

private lemma abelian_heights_eq_lem_3238 (k : ℕ) {u : K} (hu : v u = 1) (a : K) :
    abelianHeightsDef_32 v D k (u * a) = abelianHeightsDef_32 v D k a := by
  simp only [abelianHeightsDef_32, map_mul, hu, one_mul]

private lemma abelian_heights_le_lem_996 (k : ℕ) (a : K) : abelianHeightsDef_32 v D k (-a) = abelianHeightsDef_32 v D k a := by
  simp only [abelianHeightsDef_32, Valuation.map_neg]

private lemma abelian_heights_le_lem_316 (k : ℕ) {a b : K} (h : v a ≤ v b) :
    abelianHeightsDef_32 v D k a ≤ abelianHeightsDef_32 v D k b := by
  simp only [abelianHeightsDef_32, div_eq_mul_inv]
  exact mul_le_mul_left (pow_le_pow_left' h 12) _

private lemma abelian_heights_le_lem_968 (k : ℕ) (a b : K) :
    abelianHeightsDef_32 v D k (a + b) ≤ max (abelianHeightsDef_32 v D k a) (abelianHeightsDef_32 v D k b) := by
  rcases le_max_iff.1 (v.map_add a b) with h | h
  · exact le_max_of_le_left (abelian_heights_le_lem_316 v D k h)
  · exact le_max_of_le_right (abelian_heights_le_lem_316 v D k h)

private lemma abelian_heights_eq_lem_2994 (k : ℕ) {a b : K} (h : abelianHeightsDef_32 v D k b < abelianHeightsDef_32 v D k a) :
    abelianHeightsDef_32 v D k (a + b) = abelianHeightsDef_32 v D k a := by
  have core_arithmetic_eq_lem_15176 : v b < v a := not_le.mp fun hc => absurd (abelian_heights_le_lem_316 v D k hc) (not_le.mpr h)
  rw [abelianHeightsDef_32, v.map_add_eq_of_lt_left core_arithmetic_eq_lem_15176, abelianHeightsDef_32]

private lemma abelian_heights_le_lem_482 {k : ℕ} {a b : K} (ha : abelianHeightsDef_32 v D k a ≤ 1)
    (hb : abelianHeightsDef_32 v D k b ≤ 1) : abelianHeightsDef_32 v D k (a + b) ≤ 1 :=
  (abelian_heights_le_lem_968 v D k a b).trans (max_le ha hb)

private lemma abelian_heights_lt_lem_76 {k : ℕ} {a b : K} (ha : abelianHeightsDef_32 v D k a < 1)
    (hb : abelianHeightsDef_32 v D k b < 1) : abelianHeightsDef_32 v D k (a + b) < 1 :=
  (abelian_heights_le_lem_968 v D k a b).trans_lt (max_lt ha hb)

private lemma abelian_heights_le_lem_554 {k : ℕ} {a b : K} (ha : abelianHeightsDef_32 v D k a ≤ 1)
    (hb : abelianHeightsDef_32 v D k b ≤ 1) : abelianHeightsDef_32 v D k (a - b) ≤ 1 := by
  rw [sub_eq_add_neg]
  exact abelian_heights_le_lem_482 v D ha (by rwa [abelian_heights_le_lem_996])

private lemma abelian_heights_lt_lem_12 {k : ℕ} {a b : K} (ha : abelianHeightsDef_32 v D k a < 1)
    (hb : abelianHeightsDef_32 v D k b < 1) : abelianHeightsDef_32 v D k (a - b) < 1 := by
  rw [sub_eq_add_neg]
  exact abelian_heights_lt_lem_76 v D ha (by rwa [abelian_heights_le_lem_996])

private lemma abelian_heights_le_lem_958 {k l : ℕ} {a b : K} (ha : abelianHeightsDef_32 v D k a ≤ 1)
    (hb : abelianHeightsDef_32 v D l b ≤ 1) : abelianHeightsDef_32 v D (k + l) (a * b) ≤ 1 := by
  rw [abelian_heights_eq_lem_2612]
  exact mul_le_one' ha hb

private lemma abelian_heights_lt_lem_62 {k l : ℕ} {a b : K} (ha : abelianHeightsDef_32 v D k a < 1)
    (hb : abelianHeightsDef_32 v D l b ≤ 1) : abelianHeightsDef_32 v D (k + l) (a * b) < 1 := by
  rw [abelian_heights_eq_lem_2612]
  exact (mul_le_of_le_one_right' hb).trans_lt ha

private lemma abelian_heights_lt_lem_118 {k l : ℕ} {a b c : K} (hc : c = a * b)
    (hc1 : ¬abelianHeightsDef_32 v D (k + l) c < 1) (ha : abelianHeightsDef_32 v D k a < 1) :
    1 < abelianHeightsDef_32 v D l b := by
  by_contra hb
  rw [hc] at hc1
  exact hc1 (abelian_heights_lt_lem_62 v D ha (not_lt.mp hb))

private lemma abelian_heights_le_lem_82 {n e m k : ℕ} (hn : n * e = 12) (hk : m * e = k)
    (hD : D ≠ 0) {a : K} (h : v (a ^ n) ≤ D ^ m) : abelianHeightsDef_32 v D k a ≤ 1 := by
  rw [abelianHeightsDef_32, div_le_one₀ (pow_pos (zero_lt_iff.2 hD) _), ← hn, ← hk, pow_mul, pow_mul,
    ← map_pow]
  exact pow_le_pow_left' h e

private lemma abelian_heights_lt_lem_30 {n e m k : ℕ} (hn : n * e = 12) (hk : m * e = k)
    (he : e ≠ 0) (hD : D ≠ 0) {a : K} (h : v (a ^ n) < D ^ m) : abelianHeightsDef_32 v D k a < 1 := by
  rw [abelianHeightsDef_32, div_lt_one₀ (pow_pos (zero_lt_iff.2 hD) _), ← hn, ← hk, pow_mul, pow_mul,
    ← map_pow]
  exact pow_lt_pow_left₀ h zero_le he

private lemma abelian_heights_lt_lem_122 (hD : D ≠ 0) {a : K} (h : 1 < abelianHeightsDef_32 v D 2 a) :
    D < v (a ^ 6) := by
  by_contra hc
  have hle : v a ^ 12 ≤ D ^ 2 := by
    calc v a ^ 12 = v (a ^ 6) ^ 2 := by rw [map_pow, ← pow_mul]
      _ ≤ D ^ 2 := pow_le_pow_left' (not_lt.mp hc) 2
  exact (not_le.mpr h) ((div_le_one₀ (pow_pos (zero_lt_iff.2 hD) _)).2 hle)

private lemma abelian_heights_eq_lem_2886 (hD : D ≠ 0) {a : K} (ha : v a = D) :
    abelianHeightsDef_32 v D 12 a = 1 := by
  rw [abelianHeightsDef_32, ha]
  exact div_self (pow_ne_zero _ hD)

private lemma artin_galois_eq_lem_7778 {a b : Γ} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) :
    a = 1 := by
  refine le_antisymm ha (not_lt.mp fun hlt => ?_)
  have := (mul_le_of_le_one_right' hb (a := a)).trans_lt hlt
  rw [h] at this
  exact lt_irrefl _ this

private lemma abelian_heights_eq_lem_914 (matrix_linear_eq_lem_4296 : v 2 = 1) (h_log_le_hyp_782 : v 3 = 1) (a b : ℕ) :
    v ((2 : K) ^ a * 3 ^ b) = 1 := by
  simp only [map_mul, map_pow, matrix_linear_eq_lem_4296, h_log_le_hyp_782, one_pow, one_mul]

end h_step_hyp_19862

section CoreArithmeticNs2430

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

private lemma abelian_heights_eq_lem_1260 {W : WeierstrassCurve K} {x y : K} (h : W.toAffine.Equation x y) :
    432 * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      (12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂) - 2 * W.c₆ := by
  rw [Affine.equation_iff] at h
  simp only [b₂, b₄, b₆, c₄, c₆]
  linear_combination 1728 * h

private lemma abelian_heights_lt_lem_72 (W : WeierstrassCurve K) (matrix_linear_eq_lem_4296 : v 2 = 1)
    (h_log_le_hyp_782 : v 3 = 1) (hD : v W.Δ ≠ 0) (hc₄ : abelianHeightsDef_32 v (v W.Δ) 4 W.c₄ ≤ 1)
    (h_ne_zero_hyp_1800 : abelianHeightsDef_32 v (v W.Δ) 6 W.c₆ ≤ 1) {X Y : K}
    (hXY : 432 * Y ^ 2 = X ^ 3 - 3 * W.c₄ * X - 2 * W.c₆) (hX : abelianHeightsDef_32 v (v W.Δ) 2 X ≤ 1)
    (hY : abelianHeightsDef_32 v (v W.Δ) 3 Y < 1) : ¬abelianHeightsDef_32 v (v W.Δ) 4 (X * X - W.c₄) < 1 := by
  intro hg
  have coreArithmeticDef_2274 : 3456 * W.Δ = (X * X - W.c₄) * (W.c₄ * (X * X) - W.c₆ * X - 2 * (W.c₄ * W.c₄)) -
      432 * (Y * Y * (W.c₄ * X - W.c₆)) := by
    linear_combination 2 * W.c_relation + (W.c₄ * X - W.c₆) * hXY
  have h2 : v (2 : K) = 1 := matrix_linear_eq_lem_4296
  have h_log_hyp_88 : v (432 : K) = 1 := by
    have := abelian_heights_eq_lem_914 v matrix_linear_eq_lem_4296 h_log_le_hyp_782 4 3
    norm_num at this
    exact this
  have h_step_hyp_29194 : v (3456 : K) = 1 := by
    have := abelian_heights_eq_lem_914 v matrix_linear_eq_lem_4296 h_log_le_hyp_782 7 3
    norm_num at this
    exact this
  have hh : abelianHeightsDef_32 v (v W.Δ) 8
      (W.c₄ * (X * X) - W.c₆ * X - 2 * (W.c₄ * W.c₄)) ≤ 1 := by
    refine abelian_heights_le_lem_554 v _ (abelian_heights_le_lem_554 v _ ?_ ?_) ?_
    · exact abelian_heights_le_lem_958 v _ (k := 4) (l := 4) hc₄ (abelian_heights_le_lem_958 v _ hX hX)
    · exact abelian_heights_le_lem_958 v _ (k := 6) (l := 2) h_ne_zero_hyp_1800 hX
    · rw [abelian_heights_eq_lem_3238 v _ 8 h2]
      exact abelian_heights_le_lem_958 v _ (k := 4) (l := 4) hc₄ hc₄
  have hA : abelianHeightsDef_32 v (v W.Δ) 12 ((X * X - W.c₄) *
      (W.c₄ * (X * X) - W.c₆ * X - 2 * (W.c₄ * W.c₄))) < 1 :=
    abelian_heights_lt_lem_62 v _ (k := 4) (l := 8) hg hh
  have hB : abelianHeightsDef_32 v (v W.Δ) 12 (432 * (Y * Y * (W.c₄ * X - W.c₆))) < 1 := by
    rw [abelian_heights_eq_lem_3238 v _ 12 h_log_hyp_88]
    refine abelian_heights_lt_lem_62 v _ (k := 6) (l := 6)
      (abelian_heights_lt_lem_62 v _ (k := 3) (l := 3) hY hY.le) ?_
    exact abelian_heights_le_lem_554 v _ (abelian_heights_le_lem_958 v _ (k := 4) (l := 2) hc₄ hX) h_ne_zero_hyp_1800
  have hC := abelian_heights_lt_lem_12 v _ hA hB
  rw [← coreArithmeticDef_2274, abelian_heights_eq_lem_3238 v _ 12 h_step_hyp_29194, abelian_heights_eq_lem_2886 v _ hD rfl] at hC
  exact lt_irrefl _ hC

end CoreArithmeticNs2430

section Slope

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

private lemma abelian_heights_lt_lem_58 (W : WeierstrassCurve K) (matrix_linear_eq_lem_4296 : v 2 = 1) (h_log_le_hyp_782 : v 3 = 1)
    (hD : v W.Δ ≠ 0) (hc₄ : abelianHeightsDef_32 v (v W.Δ) 4 W.c₄ ≤ 1)
    (h_ne_zero_hyp_1800 : abelianHeightsDef_32 v (v W.Δ) 6 W.c₆ ≤ 1) {X Y Λ : K}
    (hXY : 432 * Y ^ 2 = X ^ 3 - 3 * W.c₄ * X - 2 * W.c₆) (hX : abelianHeightsDef_32 v (v W.Δ) 2 X ≤ 1)
    (hY : abelianHeightsDef_32 v (v W.Δ) 3 Y < 1) (hΛ : X * X - W.c₄ = 24 * Y * Λ) :
    1 < abelianHeightsDef_32 v (v W.Δ) 1 Λ := by
  have h_le_hyp_12202 : v (24 : K) = 1 := by
    have := abelian_heights_eq_lem_914 v matrix_linear_eq_lem_4296 h_log_le_hyp_782 3 1
    norm_num at this
    exact this
  exact abelian_heights_lt_lem_118 v _ (k := 3) (l := 1) hΛ
    (abelian_heights_lt_lem_72 v W matrix_linear_eq_lem_4296 h_log_le_hyp_782 hD hc₄ h_ne_zero_hyp_1800 hXY hX hY)
    (by rw [abelian_heights_eq_lem_3238 v _ 3 h_le_hyp_12202]; exact hY)

private lemma abelian_heights_prop_lem_364 (W : WeierstrassCurve K) (matrix_linear_eq_lem_4296 : v 2 = 1) (h_log_le_hyp_782 : v 3 = 1)
    (hD : v W.Δ ≠ 0) (hc₄ : abelianHeightsDef_32 v (v W.Δ) 4 W.c₄ ≤ 1)
    (h_ne_zero_hyp_1800 : abelianHeightsDef_32 v (v W.Δ) 6 W.c₆ ≤ 1) {X₁ Y₁ X₂ Y₂ Λ : K}
    (h_step_hyp_13808 : 432 * Y₁ ^ 2 = X₁ ^ 3 - 3 * W.c₄ * X₁ - 2 * W.c₆)
    (h_step_hyp_12896 : 432 * Y₂ ^ 2 = X₂ ^ 3 - 3 * W.c₄ * X₂ - 2 * W.c₆)
    (hX₁ : abelianHeightsDef_32 v (v W.Δ) 2 X₁ ≤ 1) (hX₂ : abelianHeightsDef_32 v (v W.Δ) 2 X₂ ≤ 1)
    (hX : abelianHeightsDef_32 v (v W.Δ) 2 (X₁ - X₂) < 1) (hY : abelianHeightsDef_32 v (v W.Δ) 3 (Y₁ - Y₂) < 1)
    (coeff_ne_zero_of_val_lem : X₁ ≠ X₂) (hΛ : 12 * (Y₁ + Y₂) = (X₁ - X₂) * Λ) :
    1 < abelianHeightsDef_32 v (v W.Δ) 1 Λ := by
  have h12 : v (12 : K) = 1 := by
    have := abelian_heights_eq_lem_914 v matrix_linear_eq_lem_4296 h_log_le_hyp_782 2 1
    norm_num at this
    exact this
  have h_eq_hyp_8478 : v (36 : K) = 1 := by
    have := abelian_heights_eq_lem_914 v matrix_linear_eq_lem_4296 h_log_le_hyp_782 2 2
    norm_num at this
    exact this
  by_cases h_eq_hyp_166 : abelianHeightsDef_32 v (v W.Δ) 3 Y₁ < 1
  · have hN : X₁ * X₁ + X₁ * X₂ + X₂ * X₂ - 3 * W.c₄ = 36 * (Y₁ - Y₂) * Λ := by
      refine mul_left_cancel₀ (sub_ne_zero.2 coeff_ne_zero_of_val_lem) ?_
      linear_combination h_step_hyp_12896 - h_step_hyp_13808 + 36 * (Y₁ - Y₂) * hΛ
    have hsplit : X₁ * X₁ + X₁ * X₂ + X₂ * X₂ - 3 * W.c₄ =
        3 * (X₁ * X₁ - W.c₄) + (X₂ - X₁) * (X₂ + 2 * X₁) := by ring
    have hA : ¬abelianHeightsDef_32 v (v W.Δ) 4 (3 * (X₁ * X₁ - W.c₄)) < 1 := by
      rw [abelian_heights_eq_lem_3238 v _ 4 h_log_le_hyp_782]
      exact abelian_heights_lt_lem_72 v W matrix_linear_eq_lem_4296 h_log_le_hyp_782 hD hc₄ h_ne_zero_hyp_1800 h_step_hyp_13808 hX₁ h_eq_hyp_166
    have hB : abelianHeightsDef_32 v (v W.Δ) 4 ((X₂ - X₁) * (X₂ + 2 * X₁)) < 1 := by
      refine abelian_heights_lt_lem_62 v _ (k := 2) (l := 2) ?_ ?_
      · rw [← neg_sub, abelian_heights_le_lem_996]
        exact hX
      · exact abelian_heights_le_lem_482 v _ hX₂ (by rw [abelian_heights_eq_lem_3238 v _ 2 matrix_linear_eq_lem_4296]; exact hX₁)
    have h_not_hyp_78 : ¬abelianHeightsDef_32 v (v W.Δ) 4 (X₁ * X₁ + X₁ * X₂ + X₂ * X₂ - 3 * W.c₄) < 1 := by
      rw [hsplit, abelian_heights_eq_lem_2994 v _ 4 (hB.trans_le (not_lt.mp hA))]
      exact hA
    exact abelian_heights_lt_lem_118 v _ (k := 3) (l := 1) hN h_not_hyp_78
      (by rw [abelian_heights_eq_lem_3238 v _ 3 h_eq_hyp_8478]; exact hY)
  · have hsum : Y₁ + Y₂ = 2 * Y₁ + -(Y₁ - Y₂) := by ring
    have h_eq_hyp_6070 : ¬abelianHeightsDef_32 v (v W.Δ) 3 (12 * (Y₁ + Y₂)) < 1 := by
      rw [abelian_heights_eq_lem_3238 v _ 3 h12, hsum, abelian_heights_eq_lem_2994           v _ 3, abelian_heights_eq_lem_3238 v _ 3 matrix_linear_eq_lem_4296]
      · exact h_eq_hyp_166
      · rw [abelian_heights_le_lem_996, abelian_heights_eq_lem_3238 v _ 3 matrix_linear_eq_lem_4296]
        exact hY.trans_le (not_lt.mp h_eq_hyp_166)
    exact abelian_heights_lt_lem_118 v _ (k := 2) (l :=                 1) hΛ h_eq_hyp_6070 hX

end Slope

section IsPrimeSpectrumIdealNormIdealExistsPred4

variable {K Γ : Type*} [Field K] [DecidableEq K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ)

private lemma abelian_heights_prop_lem_254 (W : WeierstrassCurve K) (matrix_linear_eq_lem_4296 : v 2 = 1) (h_log_le_hyp_782 : v 3 = 1)
    (hD : v W.Δ ≠ 0) (hc₄ : abelianHeightsDef_32 v (v W.Δ) 4 W.c₄ ≤ 1)
    (h_ne_zero_hyp_1800 : abelianHeightsDef_32 v (v W.Δ) 6 W.c₆ ≤ 1) {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hX₁ : abelianHeightsDef_32 v (v W.Δ) 2 (12 * x₁ + W.b₂) ≤ 1)
    (hX₂ : abelianHeightsDef_32 v (v W.Δ) 2 (12 * x₂ + W.b₂) ≤ 1)
    (hX : abelianHeightsDef_32 v (v W.Δ) 2 (12 * (x₁ - x₂)) < 1)
    (hY : abelianHeightsDef_32 v (v W.Δ) 3 (2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂)) < 1)
    (coeff_ne_zero_of_val_lem : ¬(x₁ = x₂ ∧ y₁ = y₂)) :
    1 < abelianHeightsDef_32 v (v W.Δ) 2
      (12 * W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)) +
        W.b₂) := by
  have h12 : v (12 : K) = 1 := by
    have := abelian_heights_eq_lem_914 v matrix_linear_eq_lem_4296 h_log_le_hyp_782 2 1
    norm_num at this
    exact this
  suffices hΛ : 1 < abelianHeightsDef_32 v (v W.Δ) 1
      (2 * W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) + W.a₁) by
    set ℓ := W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)
    have hsum : 12 * W.toAffine.addX x₁ x₂ ℓ + W.b₂ =
        3 * ((2 * ℓ + W.a₁) * (2 * ℓ + W.a₁)) + -((12 * x₁ + W.b₂) + (12 * x₂ + W.b₂)) := by
      simp only [Affine.addX, b₂]
      ring
    have hsq := abelian_heights_eq_lem_2612 v (v W.Δ) 1 1 (2 * ℓ + W.a₁) (2 * ℓ + W.a₁)
    norm_num only at hsq
    have h_eq_hyp_6070 : 1 < abelianHeightsDef_32 v (v W.Δ) 2 (3 * ((2 * ℓ + W.a₁) * (2 * ℓ + W.a₁))) := by
      rw [abelian_heights_eq_lem_3238 v _ 2 h_log_le_hyp_782, hsq]
      exact hΛ.trans_le (le_mul_of_one_le_right' hΛ.le)
    rw [hsum, abelian_heights_eq_lem_2994 v _ 2]
    · exact h_eq_hyp_6070
    · rw [abelian_heights_le_lem_996]
      exact (abelian_heights_le_lem_482 v _ hX₁ hX₂).trans_lt h_eq_hyp_6070
  have hS₁ := abelian_heights_eq_lem_1260 h₁
  have hS₂ := abelian_heights_eq_lem_1260 h₂
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ y₂ := fun hy => coeff_ne_zero_of_val_lem ⟨hx, hy⟩
    have hy' : y₁ = W.toAffine.negY x₂ y₂ := (Affine.Y_eq_of_X_eq h₁ h₂ hx).resolve_left hy
    have h_eq_hyp_166 : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := by
      intro h0
      apply hy
      simp only [Affine.negY] at hy'
      linear_combination h0 - hy' - W.a₁ * hx
    have hden : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := by
      simp only [Affine.negY]
      intro h0
      exact h_eq_hyp_166 (by linear_combination h0)
    have hℓ : W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) * (y₁ - W.toAffine.negY x₁ y₁) =
        3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ := by
      rw [Affine.slope_of_Y_ne hx (by rwa [Affine.negY_negY])]
      exact div_mul_cancel₀ _ hden
    generalize W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) = ℓ at hℓ ⊢
    simp only [Affine.negY] at hℓ hy'
    refine abelian_heights_lt_lem_58 v W matrix_linear_eq_lem_4296 h_log_le_hyp_782 hD hc₄ h_ne_zero_hyp_1800 hS₁ hX₁ ?_ ?_
    · have h_mem_hyp_2592 : 2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂) = 2 * (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
        linear_combination (-2) * hy' - W.a₁ * hx
      rw [h_mem_hyp_2592, abelian_heights_eq_lem_3238 v _ 3 matrix_linear_eq_lem_4296] at hY
      exact hY
    · simp only [b₂, b₄, c₄]
      linear_combination (-48) * hℓ
  · have hℓ : W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) * (x₁ - x₂) =
        y₁ - W.toAffine.negY x₂ y₂ := by
      rw [Affine.slope_of_X_ne hx]
      exact div_mul_cancel₀ _ (sub_ne_zero.2 hx)
    generalize W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) = ℓ at hℓ ⊢
    simp only [Affine.negY] at hℓ
    have hne' : 12 * x₁ + W.b₂ ≠ 12 * x₂ + W.b₂ := by
      intro h0
      have h_eq_hyp_6714 : (12 : K) ≠ 0 := fun h => by simp [h] at h12
      exact hx (mul_left_cancel₀ h_eq_hyp_6714 (by linear_combination h0))
    have h_mem_hyp_2866 : 12 * x₁ + W.b₂ - (12 * x₂ + W.b₂) = 12 * (x₁ - x₂) := by ring
    have h_tot_deg_le_hyp_96 : 2 * y₁ + W.a₁ * x₁ + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃) =
        2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂) := by ring
    refine abelian_heights_prop_lem_364 v W matrix_linear_eq_lem_4296 h_log_le_hyp_782 hD hc₄ h_ne_zero_hyp_1800 hS₁ hS₂ hX₁ hX₂ (by rwa [h_mem_hyp_2866])
      (by rwa [h_tot_deg_le_hyp_96]) hne' ?_
    linear_combination (-24) * hℓ

end IsPrimeSpectrumIdealNormIdealExistsPred4

private theorem abelian_heights_prop_lem_530 (hI : PrimeSpectrumPrimeValStruct14) :
    PrimeSpectrumPrimeValStruct22 := by
  intro L _ _ W w p x₁ y₁ x₂ y₂ h₁ h₂ hΔ hp h_step_hyp_16442 hc₄ hP₁ hP₂ hX hY
  classical
  by_contra coeff_ne_zero_of_val_lem
  have hD : w.valuation L W.Δ ≠ 0 := (Valuation.ne_zero_iff _).2 hΔ
  have h_val_le_hyp_14 : w.valuation L (6 : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (6 : 𝓞 L)
  have h_step_hyp_55770 : w.valuation L (p : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (p : 𝓞 L)
  have h_val_le_hyp_16 : w.valuation L (2 : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (2 : 𝓞 L)
  have h_le_hyp_12092 : w.valuation L (3 : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (3 : 𝓞 L)
  have core_arithmetic_eq_lem_23628 : w.valuation L (6 : L) = 1 :=
    artin_galois_eq_lem_7778 h_val_le_hyp_14 h_step_hyp_55770 (by rw [← map_mul]; exact h_step_hyp_16442)
  have h23 : w.valuation L (2 : L) * w.valuation L (3 : L) = 1 := by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, core_arithmetic_eq_lem_23628]
  have matrix_linear_eq_lem_4296 : w.valuation L (2 : L) = 1 := artin_galois_eq_lem_7778 h_val_le_hyp_16 h_le_hyp_12092 h23
  have h_log_le_hyp_782 : w.valuation L (3 : L) = 1 :=
    artin_galois_eq_lem_7778 h_le_hyp_12092 h_val_le_hyp_16 (by rw [mul_comm]; exact h23)
  have h1728 : w.valuation L (1728 : L) = 1 := by
    have := abelian_heights_eq_lem_914 (w.valuation L) matrix_linear_eq_lem_4296 h_log_le_hyp_782 6 3
    norm_num at this
    exact this
  have h_ne_zero_hyp_108 : abelianHeightsDef_32 (w.valuation L) (w.valuation L W.Δ) 4 W.c₄ ≤ 1 :=
    abelian_heights_le_lem_82 _ _ (n := 3) (e := 4) (m := 1) rfl rfl hD (by rwa [pow_one])
  have h_ne_zero_hyp_1064 : abelianHeightsDef_32 (w.valuation L) (w.valuation L W.Δ) 6 W.c₆ ≤ 1 := by
    refine abelian_heights_le_lem_82 _ _ (n := 2) (e := 6) (m := 1) rfl rfl hD ?_
    rw [pow_one, show W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ by linear_combination W.c_relation]
    refine (Valuation.map_sub _ _ _).trans (max_le hc₄ ?_)
    rw [map_mul, h1728, one_mul]
  obtain ⟨hX₁, -⟩ := hI L W w p x₁ y₁ h₁ hΔ hp h_step_hyp_16442 hc₄ hP₁
  obtain ⟨hX₂, -⟩ := hI L W w p x₂ y₂ h₂ hΔ hp h_step_hyp_16442 hc₄ hP₂
  have hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ (W.toAffine.negY x₂ y₂)) := by
    rwa [Affine.negY_negY]
  have hQ : p • (Affine.Point.some x₁ y₁ h₁ + -Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) =
      0 := by
    rw [smul_add, smul_neg, hP₁, hP₂, neg_zero, add_zero]
  rw [Affine.Point.neg_some, Affine.Point.add_some hxy] at hQ
  obtain ⟨hX₃, -⟩ := hI L W w p _ _ _ hΔ hp h_step_hyp_16442 hc₄ hQ
  refine (not_lt.mpr hX₃) (abelian_heights_lt_lem_122 _ _ hD ?_)
  exact abelian_heights_prop_lem_254 (w.valuation L) W matrix_linear_eq_lem_4296 h_log_le_hyp_782 hD h_ne_zero_hyp_108 h_ne_zero_hyp_1064 h₁.1 h₂.1
    (abelian_heights_le_lem_82 _ _ (n := 6) (e := 2) (m := 1) rfl rfl hD (by rwa [pow_one]))
    (abelian_heights_le_lem_82 _ _ (n := 6) (e := 2) (m := 1) rfl rfl hD (by rwa [pow_one]))
    (abelian_heights_lt_lem_30 _ _ (n := 6) (e := 2) (m := 1) rfl rfl two_ne_zero hD
      (by rwa [pow_one]))
    (abelian_heights_lt_lem_30 _ _ (n := 4) (e := 3) (m := 1) rfl rfl three_ne_zero hD
      (by rwa [pow_one])) coeff_ne_zero_of_val_lem

theorem abelian_heights_eq_lem_174 : PrimeSpectrumPrimeValStruct22 :=
  abelian_heights_prop_lem_530 abelian_heights_eq_lem_2556

end Corollaries
