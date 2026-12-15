module
public import Proofs.WittSubspace.CorollariesWittSubspace686

namespace Corollaries

open WeierstrassCurve NumberField
open scoped Classical

variable {L : Type} [Field L]

private lemma witt_subspace_eq_lem_1658 {W : WeierstrassCurve L} {x₁ y₁ x₂ y₂ : L}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    ((36 * x₁ + 3 * W.b₂) - (36 * x₂ + 3 * W.b₂)) ^ 2 *
        ((36 * (Affine.Point.some _ _ h₁ + Affine.Point.some _ _ h₂).xRep 0 + 3 * W.b₂) +
          (36 * (Affine.Point.some _ _ h₁ - Affine.Point.some _ _ h₂).xRep 0 + 3 * W.b₂)) =
      2 * (((36 * x₁ + 3 * W.b₂) + (36 * x₂ + 3 * W.b₂)) *
        ((36 * x₁ + 3 * W.b₂) * (36 * x₂ + 3 * W.b₂) + -27 * W.c₄) + 2 * (-54 * W.c₆)) ∧
    ((36 * x₁ + 3 * W.b₂) - (36 * x₂ + 3 * W.b₂)) ^ 2 *
        ((36 * (Affine.Point.some _ _ h₁ + Affine.Point.some _ _ h₂).xRep 0 + 3 * W.b₂) *
          (36 * (Affine.Point.some _ _ h₁ - Affine.Point.some _ _ h₂).xRep 0 + 3 * W.b₂)) =
      ((36 * x₁ + 3 * W.b₂) * (36 * x₂ + 3 * W.b₂) - -27 * W.c₄) ^ 2 -
        4 * (-54 * W.c₆) * ((36 * x₁ + 3 * W.b₂) + (36 * x₂ + 3 * W.b₂)) := by
  rw [Affine.Point.xRep_add_of_X_ne h₁ h₂ hx, Affine.Point.xRep_sub_of_X_ne h₁ h₂ hx]
  simp only [Matrix.cons_val_zero]
  have e₁ := (Affine.equation_iff _ _).mp h₁.1
  have e₂ := (Affine.equation_iff _ _).mp h₂.1
  have hd : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hx)
  generalize h_lt_hyp_628 : (y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2
    = MatrixLinearNs1202
  generalize h_eq_hyp_1912 : (y₁ + y₂ + W.a₁ * x₂ + W.a₃) ^ 2 + W.a₁ * (y₁ + y₂ + W.a₁ * x₂ + W.a₃) *
    (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 = MatrixLinearNs1586
  have hu : (x₁ - x₂) ^ 2 * (MatrixLinearNs1202 / (x₁ - x₂) ^ 2) = MatrixLinearNs1202 := mul_div_cancel₀ _ hd
  have core_arithmetic_eq_lem_15176 : (x₁ - x₂) ^ 2 * (MatrixLinearNs1586 / (x₁ - x₂) ^ 2) = MatrixLinearNs1586 := mul_div_cancel₀ _ hd
  generalize MatrixLinearNs1202 / (x₁ - x₂) ^ 2 = IsMvpolyPolyCoeffEventuallyPred at hu ⊢
  generalize MatrixLinearNs1586 / (x₁ - x₂) ^ 2 = core_arithmetic_eq_lem_13686 at core_arithmetic_eq_lem_15176 ⊢
  subst h_lt_hyp_628 h_eq_hyp_1912
  constructor
  · linear_combination (norm := skip) 46656 * hu + 46656 * core_arithmetic_eq_lem_15176 + 93312 * e₁ + 93312 * e₂
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.c₄, WeierstrassCurve.c₆]
    ring1
  · apply mul_left_cancel₀ hd
    linear_combination (norm := skip)
      46656 * (36 * ((x₁ - x₂) ^ 2 * core_arithmetic_eq_lem_13686) + 3 * W.b₂ * (x₁ - x₂) ^ 2) * hu +
      46656 * (36 * ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) -
        (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) + 3 * W.b₂ * (x₁ - x₂) ^ 2) * core_arithmetic_eq_lem_15176 +
      (279936*W.a₁^2*x₁^2 + 1119744*W.a₁^2*x₁*x₂ - 1399680*W.a₁^2*x₂^2 + 1679616*W.a₁*W.a₃*x₁
       - 1679616*W.a₁*W.a₃*x₂ + 1679616*W.a₁*x₁*y₁ - 3359232*W.a₁*x₂*y₂ - 559872*W.a₂*x₁^2
       + 4478976*W.a₂*x₁*x₂ - 2239488*W.a₂*x₂^2 + 1679616*W.a₃*y₁ - 3359232*W.a₃*y₂
       + 1679616*W.a₄*x₁
       + 1679616*W.a₆ - 1679616*x₁^3 + 3359232*x₁^2*x₂ + 3359232*x₁*x₂^2 - 3359232*x₂^3
       + 1679616*y₁^2 - 3359232*y₂^2) * e₁ +
      (-1399680*W.a₁^2*x₁^2 + 1119744*W.a₁^2*x₁*x₂ + 279936*W.a₁^2*x₂^2 - 1679616*W.a₁*W.a₃*x₁
       + 1679616*W.a₁*W.a₃*x₂ + 1679616*W.a₁*x₂*y₂ - 5598720*W.a₂*x₁^2 + 4478976*W.a₂*x₁*x₂
       - 559872*W.a₂*x₂^2 + 1679616*W.a₃*y₂ - 3359232*W.a₄*x₁ + 1679616*W.a₄*x₂ - 1679616*W.a₆
       - 6718464*x₁^3 + 3359232*x₁^2*x₂ + 3359232*x₁*x₂^2 - 1679616*x₂^3 + 1679616*y₂^2) * e₂
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.c₄, WeierstrassCurve.c₆]
    ring1

private lemma witt_subspace_eq_lem_778 {W : WeierstrassCurve L} {x y : L}
    (h : W.toAffine.Nonsingular x y) (hy : y ≠ W.toAffine.negY x y) :
    4 * ((36 * x + 3 * W.b₂) ^ 3 + -27 * W.c₄ * (36 * x + 3 * W.b₂) + -54 * W.c₆) *
        (36 * (Affine.Point.some _ _ h + Affine.Point.some _ _ h).xRep 0 + 3 * W.b₂) =
      (36 * x + 3 * W.b₂) ^ 4 - 2 * (-27 * W.c₄) * (36 * x + 3 * W.b₂) ^ 2 -
        8 * (-54 * W.c₆) * (36 * x + 3 * W.b₂) + (-27 * W.c₄) ^ 2 := by
  rw [Affine.Point.xRep_add_self_of_Y_ne h hy]
  simp only [Matrix.cons_val_zero]
  have e := (Affine.equation_iff _ _).mp h.1
  have hsq : (y - W.toAffine.negY x y) ^ 2 =
      4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
    simp only [Affine.negY, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    linear_combination 4 * e
  have hD : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 := by
    rw [← hsq]; exact pow_ne_zero _ (sub_ne_zero.mpr hy)
  have hu := mul_div_cancel₀ (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) hD
  generalize (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
    (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) = r at hu ⊢
  linear_combination (norm := skip) 4 * 11664 * 36 * hu
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring1

private lemma witt_subspace_eq_lem_562 {W : WeierstrassCurve L} {Q₁ Q₂ : W.toAffine.Point}
    (h₁ : Q₁ ≠ 0) (h₂ : Q₂ ≠ 0) (coeff_ne_zero_of_val_lem : Q₁ ≠ Q₂) (hne' : Q₁ ≠ -Q₂) :
    ((36 * Q₁.xRep 0 + 3 * W.b₂) - (36 * Q₂.xRep 0 + 3 * W.b₂)) ^ 2 *
        ((36 * (Q₁ + Q₂).xRep 0 + 3 * W.b₂) + (36 * (Q₁ - Q₂).xRep 0 + 3 * W.b₂)) =
      2 * (((36 * Q₁.xRep 0 + 3 * W.b₂) + (36 * Q₂.xRep 0 + 3 * W.b₂)) *
        ((36 * Q₁.xRep 0 + 3 * W.b₂) * (36 * Q₂.xRep 0 + 3 * W.b₂) + -27 * W.c₄) +
          2 * (-54 * W.c₆)) ∧
    ((36 * Q₁.xRep 0 + 3 * W.b₂) - (36 * Q₂.xRep 0 + 3 * W.b₂)) ^ 2 *
        ((36 * (Q₁ + Q₂).xRep 0 + 3 * W.b₂) * (36 * (Q₁ - Q₂).xRep 0 + 3 * W.b₂)) =
      ((36 * Q₁.xRep 0 + 3 * W.b₂) * (36 * Q₂.xRep 0 + 3 * W.b₂) - -27 * W.c₄) ^ 2 -
        4 * (-54 * W.c₆) * ((36 * Q₁.xRep 0 + 3 * W.b₂) + (36 * Q₂.xRep 0 + 3 * W.b₂)) := by
  cases Q₁ with
  | zero => exact (h₁ rfl).elim
  | some x₁ y₁ hs₁ =>
    cases Q₂ with
    | zero => exact (h₂ rfl).elim
    | some x₂ y₂ hs₂ =>
      have hx : x₁ ≠ x₂ := by
        intro hx
        rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
          (by simp [hx] : (Affine.Point.some _ _ hs₁).xRep = (Affine.Point.some _ _ hs₂).xRep)
          with h | h
        exacts [coeff_ne_zero_of_val_lem h, hne' h]
      exact witt_subspace_eq_lem_1658 hs₁ hs₂ hx

private lemma witt_subspace_eq_lem_2386 {W : WeierstrassCurve L} {Q : W.toAffine.Point}
    (h : Q ≠ 0) (h₂ : Q + Q ≠ 0) :
    4 * ((36 * Q.xRep 0 + 3 * W.b₂) ^ 3 + -27 * W.c₄ * (36 * Q.xRep 0 + 3 * W.b₂) + -54 * W.c₆) *
        (36 * (Q + Q).xRep 0 + 3 * W.b₂) =
      (36 * Q.xRep 0 + 3 * W.b₂) ^ 4 - 2 * (-27 * W.c₄) * (36 * Q.xRep 0 + 3 * W.b₂) ^ 2 -
        8 * (-54 * W.c₆) * (36 * Q.xRep 0 + 3 * W.b₂) + (-27 * W.c₄) ^ 2 := by
  cases Q with
  | zero => exact (h rfl).elim
  | some x y hs =>
    exact witt_subspace_eq_lem_778 hs fun hy => h₂ (Affine.Point.add_self_of_Y_eq hy)

section Place

variable [NumberField L]

private lemma witt_subspace_le_of_fin_place_lem_48 (v : FinitePlace L) (n : ℕ) : v (n : L) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (FinitePlace.add_le v _ _).trans (max_le ih (by simp))

private lemma inf_place_le_lem (v : FinitePlace L) {x y : L} {c : ℝ} (hx : v x ≤ c) (hy : v y ≤ c) :
    v (x + y) ≤ c :=
  (FinitePlace.add_le v x y).trans (max_le hx hy)

private lemma inf_place_sum_le_lem (v : FinitePlace L) {x y : L} {c : ℝ} (hx : v x ≤ c) (hy : v y ≤ c) :
    v (x - y) ≤ c := by
  rw [sub_eq_add_neg]
  exact inf_place_le_lem v hx (by rwa [map_neg_eq_map])

private lemma witt_subspace_le_of_fin_place_lem_106 (v : FinitePlace L) (n : ℕ) {x : L} {c : ℝ} (hx : v x ≤ c) :
    v (n * x) ≤ c := by
  rw [map_mul]
  exact (mul_le_of_le_one_left (by positivity) (witt_subspace_le_of_fin_place_lem_48 v n)).trans hx

private lemma witt_subspace_le_of_fin_place_lem_116 (v : FinitePlace L) (n : ℕ) [n.AtLeastTwo] {x : L} {c : ℝ}
    (hx : v x ≤ c) : v ((OfNat.ofNat n : L) * x) ≤ c := by
  have h := witt_subspace_le_of_fin_place_lem_106 v (OfNat.ofNat n) hx
  rwa [Nat.cast_ofNat] at h

private lemma witt_subspace_eq_of_fin_place_lem_54 (v : FinitePlace L) {r : L} (hr : v r < 1) : v (1 + r) = 1 := by
  apply le_antisymm (inf_place_le_lem v (by simp) hr.le)
  by_contra h
  have h2 := FinitePlace.add_le v (1 + r) (-r)
  rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h2
  exact absurd h2 (not_le.mpr (max_lt (not_le.mp h) hr))

private lemma witt_subspace_le_of_fin_place_lem_112 (v : FinitePlace L) {x y z : L} {c d e : ℝ} (hx : v x ≤ c)
    (hy : v y ≤ d) (hz : v z ≤ e) : v (x * y * z) ≤ c * d * e := by
  rw [map_mul, map_mul]
  have hd : 0 ≤ d := (by positivity : 0 ≤ v y).trans hy
  have hc : 0 ≤ c := (by positivity : 0 ≤ v x).trans hx
  exact mul_le_mul (mul_le_mul hx hy (by positivity) hc) hz (by positivity) (mul_nonneg hc hd)

private lemma core_arithmetic_prop_lem_1050 (v : FinitePlace L) {A B a b u w : L} {S μ : ℝ} (hS : 0 ≤ S)
    (h_mem_hyp_2228 : S * μ < 1) (hA : v A ≤ S ^ 2) (hB : v B ≤ S ^ 3) (ha : a ≠ 0) (hb : b ≠ 0)
    (hva : v a⁻¹ ≤ μ) (hvb : v b⁻¹ ≤ μ) (hw : w ≠ 0)
    (hsum : (a - b) ^ 2 * (u + w) = 2 * ((a + b) * (a * b + A) + 2 * B))
    (mvpoly_poly_tot_deg_le_lem_206 : (a - b) ^ 2 * (u * w) = (a * b - A) ^ 2 - 4 * B * (a + b)) :
    u ≠ 0 ∧ v (u⁻¹ + w⁻¹ - 2 * a⁻¹ - 2 * b⁻¹) ≤ S ^ 2 * μ ^ 3 := by
  have hμ : 0 ≤ μ := (by positivity : 0 ≤ v a⁻¹).trans hva
  have ht : 0 ≤ S * μ := mul_nonneg hS hμ
  have core_arithmetic_eq_lem_1284 : S * μ ≤ 1 := h_mem_hyp_2228.le
  have h32 : (S * μ) ^ 3 ≤ (S * μ) ^ 2 := pow_le_pow_of_le_one ht core_arithmetic_eq_lem_1284 (by norm_num)
  have h42 : (S * μ) ^ 4 ≤ (S * μ) ^ 2 := pow_le_pow_of_le_one ht core_arithmetic_eq_lem_1284 (by norm_num)
  have h2 : (S * μ) ^ 2 < 1 := pow_lt_one₀ ht h_mem_hyp_2228 (by norm_num)
  have hs : v (a⁻¹ + b⁻¹) ≤ μ := inf_place_le_lem v hva hvb
  have m1 : v (A * a⁻¹ * b⁻¹) ≤ (S * μ) ^ 2 := by
    calc _ ≤ S ^ 2 * μ * μ := witt_subspace_le_of_fin_place_lem_112 v hA hva hvb
      _ = _ := by ring
  have log_sum_prod_exists_lem : v (B * a⁻¹ * b⁻¹ * (a⁻¹ + b⁻¹)) ≤ (S * μ) ^ 2 := by
    calc _ ≤ S ^ 3 * μ * μ * μ := by
          rw [map_mul]
          exact mul_le_mul (witt_subspace_le_of_fin_place_lem_112 v hB hva hvb) hs (by positivity)
            (by positivity)
      _ = (S * μ) ^ 3 := by ring
      _ ≤ _ := h32
  have abelian_heights_eq_lem_2914 : v ((A * a⁻¹ * b⁻¹) ^ 2) ≤ (S * μ) ^ 2 := by
    rw [map_pow]
    calc _ ≤ ((S * μ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) m1 2
      _ = (S * μ) ^ 4 := by ring
      _ ≤ _ := h42
  have hden : v ((1 - A * a⁻¹ * b⁻¹) ^ 2 - 4 * B * a⁻¹ * b⁻¹ * (a⁻¹ + b⁻¹)) = 1 := by
    have e : (1 - A * a⁻¹ * b⁻¹) ^ 2 - 4 * B * a⁻¹ * b⁻¹ * (a⁻¹ + b⁻¹) =
        1 + ((A * a⁻¹ * b⁻¹) ^ 2 - 2 * (A * a⁻¹ * b⁻¹) - 4 * (B * a⁻¹ * b⁻¹ * (a⁻¹ + b⁻¹))) := by
      ring
    rw [e]
    apply witt_subspace_eq_of_fin_place_lem_54
    exact lt_of_le_of_lt (inf_place_sum_le_lem v (inf_place_sum_le_lem v abelian_heights_eq_lem_2914 (witt_subspace_le_of_fin_place_lem_116 v 2 m1))
      (witt_subspace_le_of_fin_place_lem_116 v 4 log_sum_prod_exists_lem)) h2
  have e : (1 - A * a⁻¹ * b⁻¹) ^ 2 - 4 * B * a⁻¹ * b⁻¹ * (a⁻¹ + b⁻¹) =
      ((a * b - A) ^ 2 - 4 * B * (a + b)) * (a⁻¹ * b⁻¹) ^ 2 := by
    field_simp
    ring
  have hD : (a * b - A) ^ 2 - 4 * B * (a + b) ≠ 0 := by
    intro hD
    rw [e, hD, zero_mul, map_zero] at hden
    exact zero_ne_one hden
  have hab : (a - b) ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at mvpoly_poly_tot_deg_le_lem_206
    exact hD mvpoly_poly_tot_deg_le_lem_206.symm
  have hu : u ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero] at mvpoly_poly_tot_deg_le_lem_206
    exact hD mvpoly_poly_tot_deg_le_lem_206.symm
  refine ⟨hu, ?_⟩
  have hinv : u⁻¹ + w⁻¹ = 2 * ((a + b) * (a * b + A) + 2 * B) /
      ((a * b - A) ^ 2 - 4 * B * (a + b)) := by
    rw [← hsum, ← mvpoly_poly_tot_deg_le_lem_206, mul_div_mul_left _ _ hab]
    field_simp
    ring
  have he : (u⁻¹ + w⁻¹ - 2 * a⁻¹ - 2 * b⁻¹) *
      ((1 - A * a⁻¹ * b⁻¹) ^ 2 - 4 * B * a⁻¹ * b⁻¹ * (a⁻¹ + b⁻¹)) =
      2 * ((a⁻¹ + b⁻¹) * (3 * (A * a⁻¹ * b⁻¹) - (A * a⁻¹ * b⁻¹) ^ 2 +
        4 * (B * a⁻¹ * b⁻¹ * (a⁻¹ + b⁻¹))) + 2 * (B * (a⁻¹ * b⁻¹) ^ 2)) := by
    rw [e, hinv]
    generalize h_step_hyp_43102 : (a * b - A) ^ 2 - 4 * B * (a + b) = D at hD ⊢
    field_simp
    subst h_step_hyp_43102
    ring
  have zmodDef_48 := congrArg v he
  rw [map_mul, hden, mul_one] at zmodDef_48
  rw [zmodDef_48]
  apply witt_subspace_le_of_fin_place_lem_116 v 2
  apply inf_place_le_lem
  · rw [map_mul]
    calc _ ≤ μ * (S * μ) ^ 2 :=
          mul_le_mul hs (inf_place_le_lem v (inf_place_sum_le_lem v (witt_subspace_le_of_fin_place_lem_116 v 3 m1) abelian_heights_eq_lem_2914)
            (witt_subspace_le_of_fin_place_lem_116 v 4 log_sum_prod_exists_lem)) (by positivity) hμ
      _ = _ := by ring
  · apply witt_subspace_le_of_fin_place_lem_116 v 2
    rw [map_mul, map_pow, map_mul]
    calc _ ≤ S ^ 3 * (μ * μ) ^ 2 := by
          gcongr
      _ = S ^ 2 * μ ^ 3 * (S * μ) := by ring
      _ ≤ S ^ 2 * μ ^ 3 * 1 := by gcongr
      _ = _ := by ring

private lemma witt_subspace_ne_zero_of_fin_place_lem_2 (v : FinitePlace L) {A B a u : L} {S μ : ℝ} (hS : 0 ≤ S)
    (h_mem_hyp_2228 : S * μ < 1) (hA : v A ≤ S ^ 2) (hB : v B ≤ S ^ 3) (ha : a ≠ 0) (hva : v a⁻¹ ≤ μ)
    (h_step_hyp_4156 : 4 * (a ^ 3 + A * a + B) * u = a ^ 4 - 2 * A * a ^ 2 - 8 * B * a + A ^ 2) :
    u ≠ 0 ∧ v (u⁻¹ - 4 * a⁻¹) ≤ S ^ 2 * μ ^ 3 := by
  have hμ : 0 ≤ μ := (by positivity : 0 ≤ v a⁻¹).trans hva
  have ht : 0 ≤ S * μ := mul_nonneg hS hμ
  have core_arithmetic_eq_lem_1284 : S * μ ≤ 1 := h_mem_hyp_2228.le
  have h32 : (S * μ) ^ 3 ≤ (S * μ) ^ 2 := pow_le_pow_of_le_one ht core_arithmetic_eq_lem_1284 (by norm_num)
  have h42 : (S * μ) ^ 4 ≤ (S * μ) ^ 2 := pow_le_pow_of_le_one ht core_arithmetic_eq_lem_1284 (by norm_num)
  have h2 : (S * μ) ^ 2 < 1 := pow_lt_one₀ ht h_mem_hyp_2228 (by norm_num)
  have m1 : v (A * a⁻¹ * a⁻¹) ≤ (S * μ) ^ 2 := by
    calc _ ≤ S ^ 2 * μ * μ := witt_subspace_le_of_fin_place_lem_112 v hA hva hva
      _ = _ := by ring
  have log_sum_prod_exists_lem : v (B * a⁻¹ * a⁻¹ * a⁻¹) ≤ (S * μ) ^ 2 := by
    calc _ ≤ S ^ 3 * μ * μ * μ := by
          rw [map_mul]
          exact mul_le_mul (witt_subspace_le_of_fin_place_lem_112 v hB hva hva) hva (by positivity) (by positivity)
      _ = (S * μ) ^ 3 := by ring
      _ ≤ _ := h32
  have abelian_heights_eq_lem_2914 : v ((A * a⁻¹ * a⁻¹) ^ 2) ≤ (S * μ) ^ 2 := by
    rw [map_pow]
    calc _ ≤ ((S * μ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) m1 2
      _ = (S * μ) ^ 4 := by ring
      _ ≤ _ := h42
  have hden :
      v (1 - 2 * (A * a⁻¹ * a⁻¹) - 8 * (B * a⁻¹ * a⁻¹ * a⁻¹) + (A * a⁻¹ * a⁻¹) ^ 2) = 1 := by
    have e : 1 - 2 * (A * a⁻¹ * a⁻¹) - 8 * (B * a⁻¹ * a⁻¹ * a⁻¹) + (A * a⁻¹ * a⁻¹) ^ 2 =
        1 + ((A * a⁻¹ * a⁻¹) ^ 2 - 2 * (A * a⁻¹ * a⁻¹) - 8 * (B * a⁻¹ * a⁻¹ * a⁻¹)) := by
      ring
    rw [e]
    apply witt_subspace_eq_of_fin_place_lem_54
    exact lt_of_le_of_lt (inf_place_sum_le_lem v (inf_place_sum_le_lem v abelian_heights_eq_lem_2914 (witt_subspace_le_of_fin_place_lem_116 v 2 m1))
      (witt_subspace_le_of_fin_place_lem_116 v 8 log_sum_prod_exists_lem)) h2
  have e : 1 - 2 * (A * a⁻¹ * a⁻¹) - 8 * (B * a⁻¹ * a⁻¹ * a⁻¹) + (A * a⁻¹ * a⁻¹) ^ 2 =
      (a ^ 4 - 2 * A * a ^ 2 - 8 * B * a + A ^ 2) * a⁻¹ ^ 4 := by
    field_simp
  have hD : a ^ 4 - 2 * A * a ^ 2 - 8 * B * a + A ^ 2 ≠ 0 := by
    intro hD
    rw [e, hD, zero_mul, map_zero] at hden
    exact zero_ne_one hden
  have hu : u ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h_step_hyp_4156
    exact hD h_step_hyp_4156.symm
  have hC : 4 * (a ^ 3 + A * a + B) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h_step_hyp_4156
    exact hD h_step_hyp_4156.symm
  refine ⟨hu, ?_⟩
  have hinv : u⁻¹ = 4 * (a ^ 3 + A * a + B) / (a ^ 4 - 2 * A * a ^ 2 - 8 * B * a + A ^ 2) := by
    rw [← h_step_hyp_4156, div_mul_cancel_left₀ hC]
  have he : (u⁻¹ - 4 * a⁻¹) *
      (1 - 2 * (A * a⁻¹ * a⁻¹) - 8 * (B * a⁻¹ * a⁻¹ * a⁻¹) + (A * a⁻¹ * a⁻¹) ^ 2) =
      4 * (a⁻¹ * (3 * (A * a⁻¹ * a⁻¹) + 9 * (B * a⁻¹ * a⁻¹ * a⁻¹) - (A * a⁻¹ * a⁻¹) ^ 2)) := by
    rw [e, hinv]
    generalize h_step_hyp_43102 : a ^ 4 - 2 * A * a ^ 2 - 8 * B * a + A ^ 2 = D at hD ⊢
    field_simp
    subst h_step_hyp_43102
    ring
  have zmodDef_48 := congrArg v he
  rw [map_mul, hden, mul_one] at zmodDef_48
  rw [zmodDef_48]
  apply witt_subspace_le_of_fin_place_lem_116 v 4
  rw [map_mul]
  calc _ ≤ μ * (S * μ) ^ 2 :=
        mul_le_mul hva (inf_place_sum_le_lem v (inf_place_le_lem v (witt_subspace_le_of_fin_place_lem_116 v 3 m1)
          (witt_subspace_le_of_fin_place_lem_116 v 9 log_sum_prod_exists_lem)) abelian_heights_eq_lem_2914) (by positivity) hμ
    _ = _ := by ring

private lemma inf_place_log_ne_zero_lem (v : FinitePlace L) {x : L} (hx : x ≠ 0) : 0 < v x :=
  FinitePlace.pos_iff.mpr hx

private lemma artin_galois_exists_lem_198 (v : FinitePlace L) {A B : L} {S : ℝ} (hS : 0 ≤ S) (hA : v A ≤ S ^ 2)
    (hB : v B ≤ S ^ 3) (N : ℕ) (X : ℕ → L) (hX1 : S < v (X 1))
    (h_step_hyp_4156 : 4 * (X 1 ^ 3 + A * X 1 + B) * X 2 = X 1 ^ 4 - 2 * A * X 1 ^ 2 - 8 * B * X 1 + A ^ 2)
    (hsum : ∀ n, 2 ≤ n → n ≤ N → (X n - X 1) ^ 2 * (X (n + 1) + X (n - 1)) =
      2 * ((X n + X 1) * (X n * X 1 + A) + 2 * B))
    (mvpoly_poly_tot_deg_le_lem_206 : ∀ n, 2 ≤ n → n ≤ N → (X n - X 1) ^ 2 * (X (n + 1) * X (n - 1)) =
      (X n * X 1 - A) ^ 2 - 4 * B * (X n + X 1))
    (hN : 1 ≤ N) (IsTensorLiouvillePropPred10 : X (N + 1) = X N) :
    v ((2 * N + 1 : ℕ) : L) * v (X 1) ^ 2 ≤ S ^ 2 := by
  have h_ne_zero_hyp_1014 : X 1 ≠ 0 := by
    intro h
    rw [h, map_zero] at hX1
    linarith
  have h_lt_hyp_1674 : 0 < v (X 1)⁻¹ := inf_place_log_ne_zero_lem v (inv_ne_zero h_ne_zero_hyp_1014)
  have h_le_hyp_15368 : v (X 1) * v (X 1)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h_ne_zero_hyp_1014, map_one]
  have h_mem_hyp_2228 : S * v (X 1)⁻¹ < 1 := by
    calc S * v (X 1)⁻¹ < v (X 1) * v (X 1)⁻¹ := mul_lt_mul_of_pos_right hX1 h_lt_hyp_1674
      _ = 1 := h_le_hyp_15368
  have h_step_hyp_47216 : S ^ 2 * v (X 1)⁻¹ ^ 3 ≤ v (X 1)⁻¹ := by
    have h2 : (S * v (X 1)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h_mem_hyp_2228.le
    calc S ^ 2 * v (X 1)⁻¹ ^ 3 = v (X 1)⁻¹ * (S * v (X 1)⁻¹) ^ 2 := by ring
      _ ≤ v (X 1)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 h_lt_hyp_1674.le
      _ = _ := mul_one _
  have hq : ∀ m : ℕ, v ((X m)⁻¹ - (m : L) ^ 2 * (X 1)⁻¹) ≤ S ^ 2 * v (X 1)⁻¹ ^ 3 →
      v (X m)⁻¹ ≤ v (X 1)⁻¹ := by
    intro m hm
    have e : (X m)⁻¹ = ((X m)⁻¹ - (m : L) ^ 2 * (X 1)⁻¹) + ((m ^ 2 : ℕ) : L) * (X 1)⁻¹ := by
      push_cast
      ring
    rw [e]
    exact inf_place_le_lem v (hm.trans h_step_hyp_47216) (witt_subspace_le_of_fin_place_lem_106 v _ le_rfl)
  have key : ∀ n, 1 ≤ n → n ≤ N → X n ≠ 0 ∧ X (n + 1) ≠ 0 ∧
      v ((X n)⁻¹ - (n : L) ^ 2 * (X 1)⁻¹) ≤ S ^ 2 * v (X 1)⁻¹ ^ 3 ∧
      v ((X (n + 1))⁻¹ - ((n + 1 : ℕ) : L) ^ 2 * (X 1)⁻¹) ≤ S ^ 2 * v (X 1)⁻¹ ^ 3 := by
    intro n hn1
    induction n, hn1 using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨h2, he⟩ := witt_subspace_ne_zero_of_fin_place_lem_2 v hS h_mem_hyp_2228 hA hB h_ne_zero_hyp_1014 le_rfl h_step_hyp_4156
      refine ⟨h_ne_zero_hyp_1014, h2, ?_, ?_⟩
      · simp only [Nat.cast_one, one_pow, one_mul, sub_self, map_zero]
        positivity
      · convert he using 3
        norm_num
    | succ n hn ih =>
      intro hnN
      obtain ⟨core_arithmetic_le_lem_1142, h_step_hyp_43486, hd, core_arithmetic_eq_lem_3242⟩ := ih (by omega)
      have hs := hsum (n + 1) (by omega) hnN
      have hp := mvpoly_poly_tot_deg_le_lem_206 (n + 1) (by omega) hnN
      rw [Nat.add_sub_cancel] at hs hp
      obtain ⟨hu, he⟩ := core_arithmetic_prop_lem_1050 v hS h_mem_hyp_2228 hA hB h_step_hyp_43486 h_ne_zero_hyp_1014 (hq _ core_arithmetic_eq_lem_3242) le_rfl core_arithmetic_le_lem_1142 hs hp
      refine ⟨h_step_hyp_43486, hu, core_arithmetic_eq_lem_3242, ?_⟩
      have e : (X (n + 1 + 1))⁻¹ - ((n + 1 + 1 : ℕ) : L) ^ 2 * (X 1)⁻¹ =
          (2 * ((X (n + 1))⁻¹ - ((n + 1 : ℕ) : L) ^ 2 * (X 1)⁻¹) -
            ((X n)⁻¹ - (n : L) ^ 2 * (X 1)⁻¹)) +
          ((X (n + 1 + 1))⁻¹ + (X n)⁻¹ - 2 * (X (n + 1))⁻¹ - 2 * (X 1)⁻¹) := by
        push_cast
        ring
      rw [e]
      exact inf_place_le_lem v (inf_place_sum_le_lem v (witt_subspace_le_of_fin_place_lem_116 v 2 core_arithmetic_eq_lem_3242) hd) he
  obtain ⟨-, -, h_le_hyp_7720, h_le_hyp_8092⟩ := key N hN le_rfl
  have e : ((2 * N + 1 : ℕ) : L) * (X 1)⁻¹ =
      ((X N)⁻¹ - (N : L) ^ 2 * (X 1)⁻¹) - ((X (N + 1))⁻¹ - ((N + 1 : ℕ) : L) ^ 2 * (X 1)⁻¹) := by
    rw [IsTensorLiouvillePropPred10]
    push_cast
    ring
  have hb := inf_place_sum_le_lem v h_le_hyp_7720 h_le_hyp_8092
  rw [← e, map_mul] at hb
  have hb' : v ((2 * N + 1 : ℕ) : L) ≤ S ^ 2 * v (X 1)⁻¹ ^ 2 := by
    have h3 : v ((2 * N + 1 : ℕ) : L) * v (X 1)⁻¹ ≤ S ^ 2 * v (X 1)⁻¹ ^ 2 * v (X 1)⁻¹ := by
      calc _ ≤ S ^ 2 * v (X 1)⁻¹ ^ 3 := hb
        _ = _ := by ring
    exact le_of_mul_le_mul_right h3 h_lt_hyp_1674
  calc v ((2 * N + 1 : ℕ) : L) * v (X 1) ^ 2 ≤ S ^ 2 * v (X 1)⁻¹ ^ 2 * v (X 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hb' (by positivity)
    _ = S ^ 2 * (v (X 1) * v (X 1)⁻¹) ^ 2 := by ring
    _ = S ^ 2 := by rw [h_le_hyp_15368, one_pow, mul_one]

public theorem witt_subspace_eq_lem_870 : FinPlacePrimeStruct2 := by
  intro L _ _ W p T _ hp prop_fld_1748 hT k hk v
  obtain ⟨schemes_curves_mem_lem_272, hkp⟩ := Finset.mem_Ico.mp hk
  have hmul : ∀ m : ℕ, 1 ≤ m → m < p → m • (k • T) ≠ 0 := by
    intro m hm1 hmp h
    rw [smul_smul, ← addOrderOf_dvd_iff_nsmul_eq_zero, hT] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hpP : p • (k • T) = 0 := by
    rw [smul_smul, mul_comm, ← smul_smul, ← hT, addOrderOf_nsmul_eq_zero, smul_zero]
  set P := k • T with hP
  obtain ⟨N, hN⟩ : ∃ N, p = 2 * N + 1 := by
    rcases hp.eq_two_or_odd' with h | h
    · omega
    · obtain ⟨N, hN⟩ := h
      exact ⟨N, hN⟩
  set X : ℕ → L := fun n => 36 * (n • P).xRep 0 + 3 * W.b₂ with hX
  set A : L := -27 * W.c₄ with h_step_hyp_60346
  set B : L := -54 * W.c₆ with h_step_hyp_21066
  set M := max (v W.c₄ ^ 3) (v W.c₆ ^ 2) with hM
  have prop_fld_1538 : 0 ≤ M := le_max_of_le_left (by positivity)
  set S := M ^ ((1 : ℝ) / 6) with h_step_hyp_43226
  have hS : 0 ≤ S := Real.rpow_nonneg prop_fld_1538 _
  have h_norm_le_hyp_38 : S ^ 6 = M := by
    rw [h_step_hyp_43226, ← Real.rpow_natCast, ← Real.rpow_mul prop_fld_1538]
    norm_num
  have hc₄ : v W.c₄ ≤ S ^ 2 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)]
    calc v W.c₄ ^ 3 ≤ M := le_max_left _ _
      _ = (S ^ 2) ^ 3 := by rw [← h_norm_le_hyp_38]; ring
  have h_ne_zero_hyp_1800 : v W.c₆ ≤ S ^ 3 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)]
    calc v W.c₆ ^ 2 ≤ M := le_max_right _ _
      _ = (S ^ 3) ^ 2 := by rw [← h_norm_le_hyp_38]; ring
  have hA : v A ≤ S ^ 2 := by
    rw [h_step_hyp_60346, neg_mul, map_neg_eq_map]
    exact witt_subspace_le_of_fin_place_lem_116 v 27 hc₄
  have hB : v B ≤ S ^ 3 := by
    rw [h_step_hyp_21066, neg_mul, map_neg_eq_map]
    exact witt_subspace_le_of_fin_place_lem_116 v 54 h_ne_zero_hyp_1800
  have hvp : v (p : L) ≤ 1 := witt_subspace_le_of_fin_place_lem_48 v p
  have hgoal : v (36 * (p : L) ^ 2) * v ((k • T).xRep 0 + W.b₂ / 12) = v (p : L) ^ 2 * v (X 1) := by
    rw [← map_mul, ← map_pow, ← map_mul]
    congr 1
    simp only [hX, one_smul, hP]
    ring
  rw [hgoal]
  have hX1 : 0 ≤ v (X 1) := by positivity
  by_cases h_step_hyp_47216 : v (X 1) ≤ S
  · have ht : v (p : L) ^ 2 * v (X 1) ≤ S := by
      calc _ ≤ 1 * S := mul_le_mul (pow_le_one₀ (by positivity) hvp) h_step_hyp_47216 hX1 zero_le_one
        _ = S := one_mul S
    calc (v (p : L) ^ 2 * v (X 1)) ^ 6 ≤ S ^ 6 := pow_le_pow_left₀ (by positivity) ht 6
      _ = M := h_norm_le_hyp_38
  · rw [not_le] at h_step_hyp_47216
    have hN1 : 1 ≤ N := by omega
    have h_step_hyp_4156 : 4 * (X 1 ^ 3 + A * X 1 + B) * X 2 =
        X 1 ^ 4 - 2 * A * X 1 ^ 2 - 8 * B * X 1 + A ^ 2 := by
      have h := witt_subspace_eq_lem_2386 (hmul 1 le_rfl (by omega))
        (by rw [← two_nsmul]; exact hmul 2 (by norm_num) (by omega))
      simp only [hX, h_step_hyp_60346, h_step_hyp_21066, one_smul, two_nsmul]
      exact h
    have hrel : ∀ n, 2 ≤ n → n ≤ N → (n • P ≠ 0 ∧ P ≠ 0 ∧ n • P ≠ P ∧ n • P ≠ -P) ∧
        n • P + P = (n + 1) • P ∧ n • P - P = (n - 1) • P := by
      intro n hn2 hnN
      have hsub : n • P - P = (n - 1) • P := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [succ_nsmul, add_sub_cancel_right, Nat.add_sub_cancel]
      refine ⟨⟨hmul n (by omega) (by omega), by simpa using hmul 1 le_rfl (by omega), ?_, ?_⟩,
        (succ_nsmul P n).symm, hsub⟩
      · intro h
        have h' : n • P - P = 0 := by rw [h, sub_self]
        rw [hsub] at h'
        exact hmul (n - 1) (by omega) (by omega) h'
      · intro h
        have h' : n • P + P = 0 := by rw [h, neg_add_cancel]
        rw [← succ_nsmul] at h'
        exact hmul (n + 1) (by omega) (by omega) h'
    have hsum : ∀ n, 2 ≤ n → n ≤ N → (X n - X 1) ^ 2 * (X (n + 1) + X (n - 1)) =
        2 * ((X n + X 1) * (X n * X 1 + A) + 2 * B) := by
      intro n hn2 hnN
      obtain ⟨⟨h₁, h₂, coeff_ne_zero_of_val_lem, hne'⟩, matrix_linear_le_lem_250, hsub⟩ := hrel n hn2 hnN
      have h := (witt_subspace_eq_lem_562 h₁ h₂ coeff_ne_zero_of_val_lem hne').1
      rw [matrix_linear_le_lem_250, hsub] at h
      simp only [hX, h_step_hyp_60346, h_step_hyp_21066, one_smul]
      exact h
    have mvpoly_poly_tot_deg_le_lem_206 : ∀ n, 2 ≤ n → n ≤ N → (X n - X 1) ^ 2 * (X (n + 1) * X (n - 1)) =
        (X n * X 1 - A) ^ 2 - 4 * B * (X n + X 1) := by
      intro n hn2 hnN
      obtain ⟨⟨h₁, h₂, coeff_ne_zero_of_val_lem, hne'⟩, matrix_linear_le_lem_250, hsub⟩ := hrel n hn2 hnN
      have h := (witt_subspace_eq_lem_562 h₁ h₂ coeff_ne_zero_of_val_lem hne').2
      rw [matrix_linear_le_lem_250, hsub] at h
      simp only [hX, h_step_hyp_60346, h_step_hyp_21066, one_smul]
      exact h
    have IsTensorLiouvillePropPred10 : X (N + 1) = X N := by
      have h : (N + 1) • P = -(N • P) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← add_nsmul, show N + 1 + N = p by omega, hpP]
      simp only [hX, h, Affine.Point.xRep_neg]
    have hc := artin_galois_exists_lem_198 v hS hA hB N X h_step_hyp_47216 h_step_hyp_4156 hsum mvpoly_poly_tot_deg_le_lem_206 hN1 IsTensorLiouvillePropPred10
    rw [← hN] at hc
    have ht : (v (p : L) ^ 2 * v (X 1)) ^ 2 ≤ S ^ 2 := by
      calc (v (p : L) ^ 2 * v (X 1)) ^ 2 = v (p : L) ^ 3 * (v (p : L) * v (X 1) ^ 2) := by ring
        _ ≤ 1 * S ^ 2 := mul_le_mul (pow_le_one₀ (by positivity) hvp) hc (by positivity)
            zero_le_one
        _ = S ^ 2 := one_mul _
    calc (v (p : L) ^ 2 * v (X 1)) ^ 6 = ((v (p : L) ^ 2 * v (X 1)) ^ 2) ^ 3 := by ring
      _ ≤ (S ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) ht 3
      _ = M := by rw [← h_norm_le_hyp_38]; ring

end Place

end Corollaries
