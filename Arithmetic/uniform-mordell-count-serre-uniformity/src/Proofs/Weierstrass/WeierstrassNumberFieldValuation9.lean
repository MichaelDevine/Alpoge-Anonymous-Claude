module

public import Proofs.Weierstrass.WeierstrassGaloisNumberField36
public import Proofs.Weierstrass.WeierstrassNumberFieldMvpoly6

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField WeierstrassCurve

section h_step_17575

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (D : Γ)

private def auxDef_553 (k : ℕ) (a : K) : Γ := v a ^ 12 / D ^ k

private lemma aux_eq_lem_13629 (k l : ℕ) (a b : K) :
    auxDef_553 v D (k + l) (a * b) = auxDef_553 v D k a * auxDef_553 v D l b := by
  simp only [auxDef_553, map_mul, mul_pow, pow_add, mul_div_mul_comm]

private lemma aux_eq_lem_16630 (k : ℕ) {u : K} (hu : v u = 1) (a : K) :
    auxDef_553 v D k (u * a) = auxDef_553 v D k a := by
  simp only [auxDef_553, map_mul, hu, one_mul]

private lemma aux_eq_lem_13855 (k : ℕ) (a : K) : auxDef_553 v D k (-a) = auxDef_553 v D k a := by
  simp only [auxDef_553, Valuation.map_neg]

private lemma aux_le_lem_2486 (k : ℕ) {a b : K} (h : v a ≤ v b) :
    auxDef_553 v D k a ≤ auxDef_553 v D k b := by
  simp only [auxDef_553, div_eq_mul_inv]
  exact mul_le_mul_left (pow_le_pow_left' h 12) _

private lemma aux_le_lem_8704 (k : ℕ) (a b : K) :
    auxDef_553 v D k (a + b) ≤ max (auxDef_553 v D k a) (auxDef_553 v D k b) := by
  rcases le_max_iff.1 (v.map_add a b) with h | h
  · exact le_max_of_le_left (aux_le_lem_2486 v D k h)
  · exact le_max_of_le_right (aux_le_lem_2486 v D k h)

private lemma aux_eq_lem_15326 (k : ℕ) {a b : K} (h : auxDef_553 v D k b < auxDef_553 v D k a) :
    auxDef_553 v D k (a + b) = auxDef_553 v D k a := by
  have aux_sym_6589 : v b < v a := not_le.mp fun hc => absurd (aux_le_lem_2486 v D k hc) (not_le.mpr h)
  rw [auxDef_553, v.map_add_eq_of_lt_left aux_sym_6589, auxDef_553]

private lemma aux_le_lem_4129 {k : ℕ} {a b : K} (ha : auxDef_553 v D k a ≤ 1)
    (hb : auxDef_553 v D k b ≤ 1) : auxDef_553 v D k (a + b) ≤ 1 :=
  (aux_le_lem_8704 v D k a b).trans (max_le ha hb)

private lemma aux_lt_lem_658 {k : ℕ} {a b : K} (ha : auxDef_553 v D k a < 1)
    (hb : auxDef_553 v D k b < 1) : auxDef_553 v D k (a + b) < 1 :=
  (aux_le_lem_8704 v D k a b).trans_lt (max_lt ha hb)

private lemma aux_le_lem_4994 {k : ℕ} {a b : K} (ha : auxDef_553 v D k a ≤ 1)
    (hb : auxDef_553 v D k b ≤ 1) : auxDef_553 v D k (a - b) ≤ 1 := by
  rw [sub_eq_add_neg]
  exact aux_le_lem_4129 v D ha (by rwa [aux_eq_lem_13855])

private lemma aux_lt_lem_144 {k : ℕ} {a b : K} (ha : auxDef_553 v D k a < 1)
    (hb : auxDef_553 v D k b < 1) : auxDef_553 v D k (a - b) < 1 := by
  rw [sub_eq_add_neg]
  exact aux_lt_lem_658 v D ha (by rwa [aux_eq_lem_13855])

private lemma aux_le_lem_8563 {k l : ℕ} {a b : K} (ha : auxDef_553 v D k a ≤ 1)
    (hb : auxDef_553 v D l b ≤ 1) : auxDef_553 v D (k + l) (a * b) ≤ 1 := by
  rw [aux_eq_lem_13629]
  exact mul_le_one' ha hb

private lemma aux_lt_lem_516 {k l : ℕ} {a b : K} (ha : auxDef_553 v D k a < 1)
    (hb : auxDef_553 v D l b ≤ 1) : auxDef_553 v D (k + l) (a * b) < 1 := by
  rw [aux_eq_lem_13629]
  exact (mul_le_of_le_one_right' hb).trans_lt ha

private lemma aux_lt_lem_963 {k l : ℕ} {a b c : K} (hc : c = a * b)
    (hc1 : ¬auxDef_553 v D (k + l) c < 1) (ha : auxDef_553 v D k a < 1) :
    1 < auxDef_553 v D l b := by
  by_contra hb
  rw [hc] at hc1
  exact hc1 (aux_lt_lem_516 v D ha (not_lt.mp hb))

private lemma aux_le_lem_634 {n e m k : ℕ} (hn : n * e = 12) (hk : m * e = k)
    (hD : D ≠ 0) {a : K} (h : v (a ^ n) ≤ D ^ m) : auxDef_553 v D k a ≤ 1 := by
  rw [auxDef_553, div_le_one₀ (pow_pos (zero_lt_iff.2 hD) _), ← hn, ← hk, pow_mul, pow_mul,
    ← map_pow]
  exact pow_le_pow_left' h e

private lemma aux_lt_lem_246 {n e m k : ℕ} (hn : n * e = 12) (hk : m * e = k)
    (he : e ≠ 0) (hD : D ≠ 0) {a : K} (h : v (a ^ n) < D ^ m) : auxDef_553 v D k a < 1 := by
  rw [auxDef_553, div_lt_one₀ (pow_pos (zero_lt_iff.2 hD) _), ← hn, ← hk, pow_mul, pow_mul,
    ← map_pow]
  exact pow_lt_pow_left₀ h zero_le he

private lemma aux_lt_lem_983 (hD : D ≠ 0) {a : K} (h : 1 < auxDef_553 v D 2 a) :
    D < v (a ^ 6) := by
  by_contra hc
  have hle : v a ^ 12 ≤ D ^ 2 := by
    calc v a ^ 12 = v (a ^ 6) ^ 2 := by rw [map_pow, ← pow_mul]
      _ ≤ D ^ 2 := pow_le_pow_left' (not_lt.mp hc) 2
  exact (not_le.mpr h) ((div_le_one₀ (pow_pos (zero_lt_iff.2 hD) _)).2 hle)

private lemma aux_eq_lem_14807 (hD : D ≠ 0) {a : K} (ha : v a = D) :
    auxDef_553 v D 12 a = 1 := by
  rw [auxDef_553, ha]
  exact div_self (pow_ne_zero _ hD)

private lemma aux_eq_lem_12369 {a b : Γ} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) :
    a = 1 := by
  refine le_antisymm ha (not_lt.mp fun hlt => ?_)
  have := (mul_le_of_le_one_right' hb (a := a)).trans_lt hlt
  rw [h] at this
  exact lt_irrefl _ this

private lemma aux_eq_lem_4683 (aux_sym_3543 : v 2 = 1) (h_step_38136 : v 3 = 1) (a b : ℕ) :
    v ((2 : K) ^ a * 3 ^ b) = 1 := by
  simp only [map_mul, map_pow, aux_sym_3543, h_step_38136, one_pow, one_mul]

end h_step_17575

section AuxStruct209

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

private lemma of_weierstrass_lem_26 {W : WeierstrassCurve K} {x y : K} (h : W.toAffine.Equation x y) :
    432 * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      (12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂) - 2 * W.c₆ := by
  rw [Affine.equation_iff] at h
  simp only [b₂, b₄, b₆, c₄, c₆]
  linear_combination 1728 * h

private lemma lt_of_weierstrass_lem_7 (W : WeierstrassCurve K) (aux_sym_3543 : v 2 = 1)
    (h_step_38136 : v 3 = 1) (hD : v W.Δ ≠ 0) (hc₄ : auxDef_553 v (v W.Δ) 4 W.c₄ ≤ 1)
    (h_step_48336 : auxDef_553 v (v W.Δ) 6 W.c₆ ≤ 1) {X Y : K}
    (hXY : 432 * Y ^ 2 = X ^ 3 - 3 * W.c₄ * X - 2 * W.c₆) (hX : auxDef_553 v (v W.Δ) 2 X ≤ 1)
    (hY : auxDef_553 v (v W.Δ) 3 Y < 1) : ¬auxDef_553 v (v W.Δ) 4 (X * X - W.c₄) < 1 := by
  intro hg
  have aux_sym_8526 : 3456 * W.Δ = (X * X - W.c₄) * (W.c₄ * (X * X) - W.c₆ * X - 2 * (W.c₄ * W.c₄)) -
      432 * (Y * Y * (W.c₄ * X - W.c₆)) := by
    linear_combination 2 * W.c_relation + (W.c₄ * X - W.c₆) * hXY
  have h2 : v (2 : K) = 1 := aux_sym_3543
  have h_step_10022 : v (432 : K) = 1 := by
    have := aux_eq_lem_4683 v aux_sym_3543 h_step_38136 4 3
    norm_num at this
    exact this
  have h_step_25797 : v (3456 : K) = 1 := by
    have := aux_eq_lem_4683 v aux_sym_3543 h_step_38136 7 3
    norm_num at this
    exact this
  have hh : auxDef_553 v (v W.Δ) 8
      (W.c₄ * (X * X) - W.c₆ * X - 2 * (W.c₄ * W.c₄)) ≤ 1 := by
    refine aux_le_lem_4994 v _ (aux_le_lem_4994 v _ ?_ ?_) ?_
    · exact aux_le_lem_8563 v _ (k := 4) (l := 4) hc₄ (aux_le_lem_8563 v _ hX hX)
    · exact aux_le_lem_8563 v _ (k := 6) (l := 2) h_step_48336 hX
    · rw [aux_eq_lem_16630 v _ 8 h2]
      exact aux_le_lem_8563 v _ (k := 4) (l := 4) hc₄ hc₄
  have hA : auxDef_553 v (v W.Δ) 12 ((X * X - W.c₄) *
      (W.c₄ * (X * X) - W.c₆ * X - 2 * (W.c₄ * W.c₄))) < 1 :=
    aux_lt_lem_516 v _ (k := 4) (l := 8) hg hh
  have hB : auxDef_553 v (v W.Δ) 12 (432 * (Y * Y * (W.c₄ * X - W.c₆))) < 1 := by
    rw [aux_eq_lem_16630 v _ 12 h_step_10022]
    refine aux_lt_lem_516 v _ (k := 6) (l := 6)
      (aux_lt_lem_516 v _ (k := 3) (l := 3) hY hY.le) ?_
    exact aux_le_lem_4994 v _ (aux_le_lem_8563 v _ (k := 4) (l := 2) hc₄ hX) h_step_48336
  have hC := aux_lt_lem_144 v _ hA hB
  rw [← aux_sym_8526, aux_eq_lem_16630 v _ 12 h_step_25797, aux_eq_lem_14807 v _ hD rfl] at hC
  exact lt_irrefl _ hC

end AuxStruct209

section Slope

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

private lemma lt_of_weierstrass_lem_5 (W : WeierstrassCurve K) (aux_sym_3543 : v 2 = 1) (h_step_38136 : v 3 = 1)
    (hD : v W.Δ ≠ 0) (hc₄ : auxDef_553 v (v W.Δ) 4 W.c₄ ≤ 1)
    (h_step_48336 : auxDef_553 v (v W.Δ) 6 W.c₆ ≤ 1) {X Y Λ : K}
    (hXY : 432 * Y ^ 2 = X ^ 3 - 3 * W.c₄ * X - 2 * W.c₆) (hX : auxDef_553 v (v W.Δ) 2 X ≤ 1)
    (hY : auxDef_553 v (v W.Δ) 3 Y < 1) (hΛ : X * X - W.c₄ = 24 * Y * Λ) :
    1 < auxDef_553 v (v W.Δ) 1 Λ := by
  have h_step_43846 : v (24 : K) = 1 := by
    have := aux_eq_lem_4683 v aux_sym_3543 h_step_38136 3 1
    norm_num at this
    exact this
  exact aux_lt_lem_963 v _ (k := 3) (l := 1) hΛ
    (lt_of_weierstrass_lem_7 v W aux_sym_3543 h_step_38136 hD hc₄ h_step_48336 hXY hX hY)
    (by rw [aux_eq_lem_16630 v _ 3 h_step_43846]; exact hY)

private lemma lt_of_weierstrass_lem_6 (W : WeierstrassCurve K) (aux_sym_3543 : v 2 = 1) (h_step_38136 : v 3 = 1)
    (hD : v W.Δ ≠ 0) (hc₄ : auxDef_553 v (v W.Δ) 4 W.c₄ ≤ 1)
    (h_step_48336 : auxDef_553 v (v W.Δ) 6 W.c₆ ≤ 1) {X₁ Y₁ X₂ Y₂ Λ : K}
    (h_step_12171 : 432 * Y₁ ^ 2 = X₁ ^ 3 - 3 * W.c₄ * X₁ - 2 * W.c₆)
    (h_step_11379 : 432 * Y₂ ^ 2 = X₂ ^ 3 - 3 * W.c₄ * X₂ - 2 * W.c₆)
    (hX₁ : auxDef_553 v (v W.Δ) 2 X₁ ≤ 1) (hX₂ : auxDef_553 v (v W.Δ) 2 X₂ ≤ 1)
    (hX : auxDef_553 v (v W.Δ) 2 (X₁ - X₂) < 1) (hY : auxDef_553 v (v W.Δ) 3 (Y₁ - Y₂) < 1)
    (aux_sym_8036 : X₁ ≠ X₂) (hΛ : 12 * (Y₁ + Y₂) = (X₁ - X₂) * Λ) :
    1 < auxDef_553 v (v W.Δ) 1 Λ := by
  have h12 : v (12 : K) = 1 := by
    have := aux_eq_lem_4683 v aux_sym_3543 h_step_38136 2 1
    norm_num at this
    exact this
  have h_step_48463 : v (36 : K) = 1 := by
    have := aux_eq_lem_4683 v aux_sym_3543 h_step_38136 2 2
    norm_num at this
    exact this
  by_cases h_step_1081 : auxDef_553 v (v W.Δ) 3 Y₁ < 1
  · have hN : X₁ * X₁ + X₁ * X₂ + X₂ * X₂ - 3 * W.c₄ = 36 * (Y₁ - Y₂) * Λ := by
      refine mul_left_cancel₀ (sub_ne_zero.2 aux_sym_8036) ?_
      linear_combination h_step_11379 - h_step_12171 + 36 * (Y₁ - Y₂) * hΛ
    have hsplit : X₁ * X₁ + X₁ * X₂ + X₂ * X₂ - 3 * W.c₄ =
        3 * (X₁ * X₁ - W.c₄) + (X₂ - X₁) * (X₂ + 2 * X₁) := by ring
    have hA : ¬auxDef_553 v (v W.Δ) 4 (3 * (X₁ * X₁ - W.c₄)) < 1 := by
      rw [aux_eq_lem_16630 v _ 4 h_step_38136]
      exact lt_of_weierstrass_lem_7 v W aux_sym_3543 h_step_38136 hD hc₄ h_step_48336 h_step_12171 hX₁ h_step_1081
    have hB : auxDef_553 v (v W.Δ) 4 ((X₂ - X₁) * (X₂ + 2 * X₁)) < 1 := by
      refine aux_lt_lem_516 v _ (k := 2) (l := 2) ?_ ?_
      · rw [← neg_sub, aux_eq_lem_13855]
        exact hX
      · exact aux_le_lem_4129 v _ hX₂ (by rw [aux_eq_lem_16630 v _ 2 aux_sym_3543]; exact hX₁)
    have h_step_18730 : ¬auxDef_553 v (v W.Δ) 4 (X₁ * X₁ + X₁ * X₂ + X₂ * X₂ - 3 * W.c₄) < 1 := by
      rw [hsplit, aux_eq_lem_15326 v _ 4 (hB.trans_le (not_lt.mp hA))]
      exact hA
    exact aux_lt_lem_963 v _ (k := 3) (l := 1) hN h_step_18730
      (by rw [aux_eq_lem_16630 v _ 3 h_step_48463]; exact hY)
  · have hsum : Y₁ + Y₂ = 2 * Y₁ + -(Y₁ - Y₂) := by ring
    have h_step_34892 : ¬auxDef_553 v (v W.Δ) 3 (12 * (Y₁ + Y₂)) < 1 := by
      rw [aux_eq_lem_16630 v _ 3 h12, hsum, aux_eq_lem_15326           v _ 3, aux_eq_lem_16630 v _ 3 aux_sym_3543]
      · exact h_step_1081
      · rw [aux_eq_lem_13855, aux_eq_lem_16630 v _ 3 aux_sym_3543]
        exact hY.trans_le (not_lt.mp h_step_1081)
    exact aux_lt_lem_963 v _ (k := 2) (l :=                 1) hΛ h_step_34892 hX

end Slope

section numberFieldFinrankIdealDef_4

variable {K Γ : Type*} [Field K] [DecidableEq K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ)

private lemma lt_of_weierstrass_lem_3 (W : WeierstrassCurve K) (aux_sym_3543 : v 2 = 1) (h_step_38136 : v 3 = 1)
    (hD : v W.Δ ≠ 0) (hc₄ : auxDef_553 v (v W.Δ) 4 W.c₄ ≤ 1)
    (h_step_48336 : auxDef_553 v (v W.Δ) 6 W.c₆ ≤ 1) {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hX₁ : auxDef_553 v (v W.Δ) 2 (12 * x₁ + W.b₂) ≤ 1)
    (hX₂ : auxDef_553 v (v W.Δ) 2 (12 * x₂ + W.b₂) ≤ 1)
    (hX : auxDef_553 v (v W.Δ) 2 (12 * (x₁ - x₂)) < 1)
    (hY : auxDef_553 v (v W.Δ) 3 (2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂)) < 1)
    (aux_sym_8036 : ¬(x₁ = x₂ ∧ y₁ = y₂)) :
    1 < auxDef_553 v (v W.Δ) 2
      (12 * W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)) +
        W.b₂) := by
  have h12 : v (12 : K) = 1 := by
    have := aux_eq_lem_4683 v aux_sym_3543 h_step_38136 2 1
    norm_num at this
    exact this
  suffices hΛ : 1 < auxDef_553 v (v W.Δ) 1
      (2 * W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) + W.a₁) by
    set ℓ := W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)
    have hsum : 12 * W.toAffine.addX x₁ x₂ ℓ + W.b₂ =
        3 * ((2 * ℓ + W.a₁) * (2 * ℓ + W.a₁)) + -((12 * x₁ + W.b₂) + (12 * x₂ + W.b₂)) := by
      simp only [Affine.addX, b₂]
      ring
    have hsq := aux_eq_lem_13629 v (v W.Δ) 1 1 (2 * ℓ + W.a₁) (2 * ℓ + W.a₁)
    norm_num only at hsq
    have h_step_34892 : 1 < auxDef_553 v (v W.Δ) 2 (3 * ((2 * ℓ + W.a₁) * (2 * ℓ + W.a₁))) := by
      rw [aux_eq_lem_16630 v _ 2 h_step_38136, hsq]
      exact hΛ.trans_le (le_mul_of_one_le_right' hΛ.le)
    rw [hsum, aux_eq_lem_15326 v _ 2]
    · exact h_step_34892
    · rw [aux_eq_lem_13855]
      exact (aux_le_lem_4129 v _ hX₁ hX₂).trans_lt h_step_34892
  have hS₁ := of_weierstrass_lem_26 h₁
  have hS₂ := of_weierstrass_lem_26 h₂
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ y₂ := fun hy => aux_sym_8036 ⟨hx, hy⟩
    have hy' : y₁ = W.toAffine.negY x₂ y₂ := (Affine.Y_eq_of_X_eq h₁ h₂ hx).resolve_left hy
    have h_step_1081 : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := by
      intro h0
      apply hy
      simp only [Affine.negY] at hy'
      linear_combination h0 - hy' - W.a₁ * hx
    have hden : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := by
      simp only [Affine.negY]
      intro h0
      exact h_step_1081 (by linear_combination h0)
    have hℓ : W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) * (y₁ - W.toAffine.negY x₁ y₁) =
        3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ := by
      rw [Affine.slope_of_Y_ne hx (by rwa [Affine.negY_negY])]
      exact div_mul_cancel₀ _ hden
    generalize W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) = ℓ at hℓ ⊢
    simp only [Affine.negY] at hℓ hy'
    refine lt_of_weierstrass_lem_5 v W aux_sym_3543 h_step_38136 hD hc₄ h_step_48336 hS₁ hX₁ ?_ ?_
    · have h_step_33477 : 2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂) = 2 * (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
        linear_combination (-2) * hy' - W.a₁ * hx
      rw [h_step_33477, aux_eq_lem_16630 v _ 3 aux_sym_3543] at hY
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
      have h_step_38535 : (12 : K) ≠ 0 := fun h => by simp [h] at h12
      exact hx (mul_left_cancel₀ h_step_38535 (by linear_combination h0))
    have h_step_37235 : 12 * x₁ + W.b₂ - (12 * x₂ + W.b₂) = 12 * (x₁ - x₂) := by ring
    have h_step_53363 : 2 * y₁ + W.a₁ * x₁ + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃) =
        2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂) := by ring
    refine lt_of_weierstrass_lem_6 v W aux_sym_3543 h_step_38136 hD hc₄ h_step_48336 hS₁ hS₂ hX₁ hX₂ (by rwa [h_step_37235])
      (by rwa [h_step_53363]) hne' ?_
    linear_combination (-24) * hℓ

end numberFieldFinrankIdealDef_4

private theorem aux_lem_23460 (hI : weierstrassNumberFieldPrimeDef_10) :
    weierstrassNumberFieldPrimeDef_16 := by
  intro L _ _ W w p x₁ y₁ x₂ y₂ h₁ h₂ hΔ hp h_step_14477 hc₄ hP₁ hP₂ hX hY
  classical
  by_contra aux_sym_8036
  have hD : w.valuation L W.Δ ≠ 0 := (Valuation.ne_zero_iff _).2 hΔ
  have h_step_30577 : w.valuation L (6 : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (6 : 𝓞 L)
  have h_step_49394 : w.valuation L (p : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (p : 𝓞 L)
  have h_step_31538 : w.valuation L (2 : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (2 : 𝓞 L)
  have h_step_43518 : w.valuation L (3 : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (3 : 𝓞 L)
  have aux_sym_10106 : w.valuation L (6 : L) = 1 :=
    aux_eq_lem_12369 h_step_30577 h_step_49394 (by rw [← map_mul]; exact h_step_14477)
  have h23 : w.valuation L (2 : L) * w.valuation L (3 : L) = 1 := by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, aux_sym_10106]
  have aux_sym_3543 : w.valuation L (2 : L) = 1 := aux_eq_lem_12369 h_step_31538 h_step_43518 h23
  have h_step_38136 : w.valuation L (3 : L) = 1 :=
    aux_eq_lem_12369 h_step_43518 h_step_31538 (by rw [mul_comm]; exact h23)
  have h1728 : w.valuation L (1728 : L) = 1 := by
    have := aux_eq_lem_4683 (w.valuation L) aux_sym_3543 h_step_38136 6 3
    norm_num at this
    exact this
  have h_step_3357 : auxDef_553 (w.valuation L) (w.valuation L W.Δ) 4 W.c₄ ≤ 1 :=
    aux_le_lem_634 _ _ (n := 3) (e := 4) (m := 1) rfl rfl hD (by rwa [pow_one])
  have h_step_29235 : auxDef_553 (w.valuation L) (w.valuation L W.Δ) 6 W.c₆ ≤ 1 := by
    refine aux_le_lem_634 _ _ (n := 2) (e := 6) (m := 1) rfl rfl hD ?_
    rw [pow_one, show W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ by linear_combination W.c_relation]
    refine (Valuation.map_sub _ _ _).trans (max_le hc₄ ?_)
    rw [map_mul, h1728, one_mul]
  obtain ⟨hX₁, -⟩ := hI L W w p x₁ y₁ h₁ hΔ hp h_step_14477 hc₄ hP₁
  obtain ⟨hX₂, -⟩ := hI L W w p x₂ y₂ h₂ hΔ hp h_step_14477 hc₄ hP₂
  have hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ (W.toAffine.negY x₂ y₂)) := by
    rwa [Affine.negY_negY]
  have hQ : p • (Affine.Point.some x₁ y₁ h₁ + -Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) =
      0 := by
    rw [smul_add, smul_neg, hP₁, hP₂, neg_zero, add_zero]
  rw [Affine.Point.neg_some, Affine.Point.add_some hxy] at hQ
  obtain ⟨hX₃, -⟩ := hI L W w p _ _ _ hΔ hp h_step_14477 hc₄ hQ
  refine (not_lt.mpr hX₃) (aux_lt_lem_983 _ _ hD ?_)
  exact lt_of_weierstrass_lem_3 (w.valuation L) W aux_sym_3543 h_step_38136 hD h_step_3357 h_step_29235 h₁.1 h₂.1
    (aux_le_lem_634 _ _ (n := 6) (e := 2) (m := 1) rfl rfl hD (by rwa [pow_one]))
    (aux_le_lem_634 _ _ (n := 6) (e := 2) (m := 1) rfl rfl hD (by rwa [pow_one]))
    (aux_lt_lem_246 _ _ (n := 6) (e := 2) (m := 1) rfl rfl two_ne_zero hD
      (by rwa [pow_one]))
    (aux_lt_lem_246 _ _ (n := 4) (e := 3) (m := 1) rfl rfl three_ne_zero hD
      (by rwa [pow_one])) aux_sym_8036

theorem aux_lem_2091 : weierstrassNumberFieldPrimeDef_16 :=
  aux_lem_23460 aux_lem_26604

end AuxNs3019
