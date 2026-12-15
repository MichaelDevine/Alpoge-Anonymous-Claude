module

public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPrimePart4

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve
open scoped NNReal

section Algebra

variable {L : Type*} [Field L] [CharZero L] [DecidableEq L] (W : WeierstrassCurve L)

private noncomputable def absDef_580 (R : W.toAffine.Point) : L :=
  12 * R.xRep 0 + W.b₂ * R.xRep 1

private noncomputable def abelianHeightsDef_364 (R : W.toAffine.Point) : L :=
  R.xRep 1 / absDef_580 W R

private def abelianHeightsDef_368 (s t u : L) : L :=
  s ^ 2 + 6 * W.c₄ * s * u + 8 * W.c₆ * t * u + 9 * W.c₄ ^ 2 * u ^ 2

private def abelianHeightsDef_588 (s t u : L) : L :=
  2 * t * s - 6 * W.c₄ * t * u - 8 * W.c₆ * u ^ 2

private def IsAbelianHeightsExistsPred210 (s t u : L) : L :=
  t ^ 2 - 4 * s * u

private lemma abelian_heights_ne_zero_lem_186 (P Q : W.toAffine.Point) : ∃ μ : L, μ ≠ 0 ∧
    μ * (absDef_580 W (P + Q) * absDef_580 W (P - Q)) =
      abelianHeightsDef_368 W (absDef_580 W P * absDef_580 W Q)
        (absDef_580 W P * Q.xRep 1 + P.xRep 1 * absDef_580 W Q) (P.xRep 1 * Q.xRep 1) ∧
    μ * (absDef_580 W (P + Q) * (P - Q).xRep 1 + (P + Q).xRep 1 * absDef_580 W (P - Q)) =
      abelianHeightsDef_588 W (absDef_580 W P * absDef_580 W Q)
        (absDef_580 W P * Q.xRep 1 + P.xRep 1 * absDef_580 W Q) (P.xRep 1 * Q.xRep 1) ∧
    μ * ((P + Q).xRep 1 * (P - Q).xRep 1) =
      IsAbelianHeightsExistsPred210 (absDef_580 W P * absDef_580 W Q)
        (absDef_580 W P * Q.xRep 1 + P.xRep 1 * absDef_580 W Q) (P.xRep 1 * Q.xRep 1) := by
  obtain ⟨τ, hτ, h⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Affine.Point.sym2x_eq, addSubMap, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero, map_sub,
    map_pow, MvPolynomial.eval_X, map_mul, MvPolynomial.eval_C, Matrix.cons_val,
    Matrix.cons_val_one, map_add] at h0 h1 h2
  refine ⟨144 * τ, mul_ne_zero (by norm_num) hτ, ?_, ?_, ?_⟩
  · simp only [absDef_580, abelianHeightsDef_368, c₄, c₆]
    linear_combination 144 * (144 * h0 + 12 * W.b₂ * h1 + W.b₂ ^ 2 * h2) -
      5184 * (P.xRep 1 * Q.xRep 1) ^ 2 * W.b_relation
  · simp only [absDef_580, abelianHeightsDef_588, c₄, c₆]
    linear_combination 144 * (12 * h1 + 2 * W.b₂ * h2)
  · simp only [absDef_580, IsAbelianHeightsExistsPred210]
    linear_combination 144 * h2

end Algebra

section CombinatoricsGraphNs850

variable {L : Type*} [Field L] {W : WeierstrassCurve L} {f : AbsoluteValue L ℝ}

private lemma abelian_heights_le_lem_404 (hf : IsNonarchimedean f) {a b : L} {c : ℝ} (ha : f a ≤ c)
    (hb : f b ≤ c) : f (a + b) ≤ c :=
  (hf a b).trans (max_le ha hb)

private lemma abelian_heights_le_lem_1022 (hf : IsNonarchimedean f) {a b : L} {c : ℝ} (ha : f a ≤ c)
    (hb : f b ≤ c) : f (a - b) ≤ c := by
  rw [sub_eq_add_neg]
  exact abelian_heights_le_lem_404 hf ha (by rwa [map_neg_eq_map])

private lemma abs_le_lem_390 (hf : IsNonarchimedean f) (n : ℕ) : f n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact abelian_heights_le_lem_404 hf ih (by simp)

private lemma abelian_heights_le_lem_356 (hf : IsNonarchimedean f) (n : ℕ) [n.AtLeastTwo] :
    f (OfNat.ofNat n : L) ≤ 1 := by
  exact abs_le_lem_390 hf n

private lemma abelian_heights_ne_zero_lem_306 [CharZero L] [DecidableEq L] (hf : IsNonarchimedean f) {ρ e : ℝ}
    (hρ : 0 < ρ)
    (h4 : f W.c₄ ≤ ρ ^ 4) (core_arithmetic_eq_lem_23628 : f W.c₆ ≤ ρ ^ 6) (he : ρ ^ 2 * e < 1)
    {R Q : W.toAffine.Point} (hR : absDef_580 W R ≠ 0) (hQ : absDef_580 W Q ≠ 0)
    (h_step_hyp_58844 : f (abelianHeightsDef_364 W R) ≤ e) (hQe : f (abelianHeightsDef_364 W Q) ≤ e) :
    absDef_580 W (R + Q) ≠ 0 ∧ absDef_580 W (R - Q) ≠ 0 ∧
      f (abelianHeightsDef_364 W (R + Q) + abelianHeightsDef_364 W (R - Q) -
        2 * (abelianHeightsDef_364 W R + abelianHeightsDef_364 W Q)) ≤ ρ ^ 4 * e ^ 3 := by
  obtain ⟨μ, hμ, h0, h1, -⟩ := abelian_heights_ne_zero_lem_186 W R Q
  have h_step_hyp_37832 : R.xRep 1 = abelianHeightsDef_364 W R * absDef_580 W R := (div_mul_cancel₀ _ hR).symm
  have hQx : Q.xRep 1 = abelianHeightsDef_364 W Q * absDef_580 W Q := (div_mul_cancel₀ _ hQ).symm
  rw [h_step_hyp_37832, hQx] at h0 h1
  set a := absDef_580 W R
  set b := absDef_580 W Q
  set h_step_hyp_61294 := abelianHeightsDef_364 W R
  set h_step_hyp_29826 := abelianHeightsDef_364 W Q
  set S := h_step_hyp_61294 + h_step_hyp_29826 with hS
  set T := h_step_hyp_61294 * h_step_hyp_29826 with hT
  set matrixLinearDef_936 := 1 + 6 * W.c₄ * T + 8 * W.c₆ * S * T + 9 * W.c₄ ^ 2 * T ^ 2 with hg0
  set g1 := 2 * S - 6 * W.c₄ * S * T - 8 * W.c₆ * T ^ 2 with hg1
  have e0 : μ * (absDef_580 W (R + Q) * absDef_580 W (R - Q)) = (a * b) ^ 2 * matrixLinearDef_936 := by
    rw [h0]; simp only [abelianHeightsDef_368, hg0, hS, hT]; ring
  have e1 : μ * (absDef_580 W (R + Q) * (R - Q).xRep 1 + (R + Q).xRep 1 * absDef_580 W (R - Q)) =
      (a * b) ^ 2 * g1 := by
    rw [h1]; simp only [abelianHeightsDef_588, hg1, hS, hT]; ring
  have he0 : 0 ≤ e := (AbsoluteValue.nonneg _ _).trans h_step_hyp_58844
  have hr0 : 0 ≤ ρ ^ 2 * e := by positivity
  have IsCoreArithmeticEqPred1338 : f S ≤ e := abelian_heights_le_lem_404 hf h_step_hyp_58844 hQe
  have artinGaloisDef_540 : f T ≤ e ^ 2 := by
    rw [map_mul, sq]
    exact mul_le_mul h_step_hyp_58844 hQe (AbsoluteValue.nonneg _ _) he0
  have linear_recurrence_eq_lem_836 := AbsoluteValue.nonneg f W.c₄
  have linear_recurrence_iff_lem_14 := AbsoluteValue.nonneg f W.c₆
  have h_eq_hyp_5390 := AbsoluteValue.nonneg f S
  have val_fld_5190 := AbsoluteValue.nonneg f T
  have hr1 : ρ ^ 2 * e ≤ 1 := he.le
  have t1 : f (6 * W.c₄ * T) ≤ ρ ^ 2 * e := by
    rw [map_mul, map_mul]
    calc f 6 * f W.c₄ * f T ≤ 1 * ρ ^ 4 * e ^ 2 := by
          gcongr
          exact abelian_heights_le_lem_356 hf 6
      _ = (ρ ^ 2 * e) * (ρ ^ 2 * e) := by ring
      _ ≤ (ρ ^ 2 * e) * 1 := by gcongr
      _ = ρ ^ 2 * e := mul_one _
  have t2 : f (8 * W.c₆ * S * T) ≤ ρ ^ 2 * e := by
    rw [map_mul, map_mul, map_mul]
    calc f 8 * f W.c₆ * f S * f T ≤ 1 * ρ ^ 6 * e * e ^ 2 := by
          gcongr
          exact abelian_heights_le_lem_356 hf 8
      _ = (ρ ^ 2 * e) * (ρ ^ 2 * e) ^ 2 := by ring
      _ ≤ (ρ ^ 2 * e) * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = ρ ^ 2 * e := mul_one _
  have matrix_linear_le_lem_2088 : f (9 * W.c₄ ^ 2 * T ^ 2) ≤ ρ ^ 2 * e := by
    rw [map_mul, map_mul, map_pow, map_pow]
    calc f 9 * f W.c₄ ^ 2 * f T ^ 2 ≤ 1 * (ρ ^ 4) ^ 2 * (e ^ 2) ^ 2 := by
          gcongr
          exact abelian_heights_le_lem_356 hf 9
      _ = (ρ ^ 2 * e) * (ρ ^ 2 * e) ^ 3 := by ring
      _ ≤ (ρ ^ 2 * e) * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = ρ ^ 2 * e := mul_one _
  have h_step_hyp_39736 : f (matrixLinearDef_936 - 1) ≤ ρ ^ 2 * e := by
    have : matrixLinearDef_936 - 1 = 6 * W.c₄ * T + 8 * W.c₆ * S * T + 9 * W.c₄ ^ 2 * T ^ 2 := by
      rw [hg0]; ring
    rw [this]
    exact abelian_heights_le_lem_404 hf (abelian_heights_le_lem_404 hf t1 t2) matrix_linear_le_lem_2088
  have h_le_hyp_6476 : 1 ≤ f matrixLinearDef_936 := by
    by_contra hlt
    rw [not_le] at hlt
    have : f (matrixLinearDef_936 - (matrixLinearDef_936 - 1)) ≤ max (f matrixLinearDef_936) (ρ ^ 2 * e) :=
      abelian_heights_le_lem_1022 hf (le_max_left _ _) (h_step_hyp_39736.trans (le_max_right _ _))
    rw [sub_sub_cancel, map_one] at this
    exact absurd this (not_le.mpr (max_lt hlt he))
  have h_ne_zero_hyp_866 : matrixLinearDef_936 ≠ 0 := by
    intro h
    rw [h, map_zero] at h_le_hyp_6476
    linarith
  have hab : (a * b) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero hR hQ)
  have mvpoly_poly_tot_deg_le_lem_206 : absDef_580 W (R + Q) * absDef_580 W (R - Q) ≠ 0 := by
    intro h
    rw [h, mul_zero] at e0
    exact mul_ne_zero hab h_ne_zero_hyp_866 e0.symm
  have h_step_hyp_1454 := left_ne_zero_of_mul mvpoly_poly_tot_deg_le_lem_206
  have h_le_hyp_10800 := right_ne_zero_of_mul mvpoly_poly_tot_deg_le_lem_206
  refine ⟨h_step_hyp_1454, h_le_hyp_10800, ?_⟩
  have h_eq_hyp_322 : (abelianHeightsDef_364 W (R + Q) + abelianHeightsDef_364 W (R - Q)) * matrixLinearDef_936 = g1 := by
    have h' : (abelianHeightsDef_364 W (R + Q) + abelianHeightsDef_364 W (R - Q)) * ((a * b) ^ 2 * matrixLinearDef_936) =
        (a * b) ^ 2 * g1 := by
      rw [← e0, ← e1]
      simp only [abelianHeightsDef_364]
      field_simp
      ring
    have h'' : (a * b) ^ 2 * ((abelianHeightsDef_364 W (R + Q) + abelianHeightsDef_364 W (R - Q)) * matrixLinearDef_936) =
        (a * b) ^ 2 * g1 := by
      rw [← h']; ring
    exact mul_left_cancel₀ hab h''
  have hdiff : abelianHeightsDef_364 W (R + Q) + abelianHeightsDef_364 W (R - Q) - 2 * (h_step_hyp_61294 + h_step_hyp_29826) =
      (g1 - 2 * S * matrixLinearDef_936) / matrixLinearDef_936 := by
    rw [eq_div_iff h_ne_zero_hyp_866, sub_mul, h_eq_hyp_322]
  have hnum : g1 - 2 * S * matrixLinearDef_936 = -(18 * W.c₄ * S * T) - 8 * W.c₆ * T ^ 2 -
      16 * W.c₆ * S ^ 2 * T - 18 * W.c₄ ^ 2 * S * T ^ 2 := by
    rw [hg0, hg1]; ring
  have u1 : f (18 * W.c₄ * S * T) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_mul]
    calc f 18 * f W.c₄ * f S * f T ≤ 1 * ρ ^ 4 * e * e ^ 2 := by
          gcongr
          exact abelian_heights_le_lem_356 hf 18
      _ = ρ ^ 4 * e ^ 3 := by ring
  have core_arithmetic_eq_lem_20322 : f (8 * W.c₆ * T ^ 2) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_pow]
    calc f 8 * f W.c₆ * f T ^ 2 ≤ 1 * ρ ^ 6 * (e ^ 2) ^ 2 := by
          gcongr
          exact abelian_heights_le_lem_356 hf 8
      _ = ρ ^ 4 * e ^ 3 * (ρ ^ 2 * e) := by ring
      _ ≤ ρ ^ 4 * e ^ 3 * 1 := by gcongr
      _ = ρ ^ 4 * e ^ 3 := mul_one _
  have wittMvpolyPolyDef_84 : f (16 * W.c₆ * S ^ 2 * T) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_mul, map_pow]
    calc f 16 * f W.c₆ * f S ^ 2 * f T ≤ 1 * ρ ^ 6 * e ^ 2 * e ^ 2 := by
          gcongr
          exact abelian_heights_le_lem_356 hf 16
      _ = ρ ^ 4 * e ^ 3 * (ρ ^ 2 * e) := by ring
      _ ≤ ρ ^ 4 * e ^ 3 * 1 := by gcongr
      _ = ρ ^ 4 * e ^ 3 := mul_one _
  have u4 : f (18 * W.c₄ ^ 2 * S * T ^ 2) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_mul, map_pow, map_pow]
    calc f 18 * f W.c₄ ^ 2 * f S * f T ^ 2 ≤ 1 * (ρ ^ 4) ^ 2 * e * (e ^ 2) ^ 2 := by
          gcongr
          exact abelian_heights_le_lem_356 hf 18
      _ = ρ ^ 4 * e ^ 3 * (ρ ^ 2 * e) ^ 2 := by ring
      _ ≤ ρ ^ 4 * e ^ 3 * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = ρ ^ 4 * e ^ 3 := mul_one _
  have h_step_hyp_19506 : f (g1 - 2 * S * matrixLinearDef_936) ≤ ρ ^ 4 * e ^ 3 := by
    rw [hnum]
    refine abelian_heights_le_lem_1022 hf (abelian_heights_le_lem_1022 hf (abelian_heights_le_lem_1022 hf ?_ core_arithmetic_eq_lem_20322) wittMvpolyPolyDef_84) u4
    rwa [map_neg_eq_map]
  rw [hdiff, map_div₀]
  calc f (g1 - 2 * S * matrixLinearDef_936) / f matrixLinearDef_936 ≤ f (g1 - 2 * S * matrixLinearDef_936) / 1 := by
        gcongr
    _ ≤ ρ ^ 4 * e ^ 3 := by rw [div_one]; exact h_step_hyp_19506

end CombinatoricsGraphNs850

section h_step_hyp_30374

variable {L : Type*} [Field L] [CharZero L] [DecidableEq L] {W : WeierstrassCurve L}
  {f : AbsoluteValue L ℝ}

private lemma abelian_heights_ne_zero_lem_6 (hf : IsNonarchimedean f) {ρ : ℝ} (hρ : 0 < ρ)
    (h4 : f W.c₄ ≤ ρ ^ 4) (core_arithmetic_eq_lem_23628 : f W.c₆ ≤ ρ ^ 6) {P : W.toAffine.Point}
    (hP : absDef_580 W P ≠ 0) (hPs : ρ ^ 2 * f (abelianHeightsDef_364 W P) < 1) (n : ℕ) :
    absDef_580 W (n • P) ≠ 0 ∧
      f (abelianHeightsDef_364 W (n • P) - (n : L) ^ 2 * abelianHeightsDef_364 W P) ≤
        ρ ^ 4 * f (abelianHeightsDef_364 W P) ^ 3 := by
  set e := f (abelianHeightsDef_364 W P) with he
  have he0 : 0 ≤ e := AbsoluteValue.nonneg _ _
  have hr0 : 0 ≤ ρ ^ 2 * e := by positivity
  have small : ∀ (R : W.toAffine.Point) (k : ℕ),
      f (abelianHeightsDef_364 W R - (k : L) ^ 2 * abelianHeightsDef_364 W P) ≤ ρ ^ 4 * e ^ 3 →
        f (abelianHeightsDef_364 W R) ≤ e := by
    intro R k hR
    have hsplit : abelianHeightsDef_364 W R = (abelianHeightsDef_364 W R - (k : L) ^ 2 * abelianHeightsDef_364 W P) +
        (k : L) ^ 2 * abelianHeightsDef_364 W P := by ring
    rw [hsplit]
    refine abelian_heights_le_lem_404 hf (hR.trans ?_) ?_
    · calc ρ ^ 4 * e ^ 3 = e * (ρ ^ 2 * e) ^ 2 := by ring
        _ ≤ e * 1 := by gcongr; exact pow_le_one₀ hr0 hPs.le
        _ = e := mul_one e
    · rw [map_mul, map_pow, ← he]
      calc f (k : L) ^ 2 * e ≤ 1 * e := by
            gcongr
            exact pow_le_one₀ (AbsoluteValue.nonneg _ _) (abs_le_lem_390 hf k)
        _ = e := one_mul e
  have pair : ∀ k : ℕ, (absDef_580 W (k • P) ≠ 0 ∧
      f (abelianHeightsDef_364 W (k • P) - (k : L) ^ 2 * abelianHeightsDef_364 W P) ≤ ρ ^ 4 * e ^ 3) ∧
      (absDef_580 W ((k + 1) • P) ≠ 0 ∧
      f (abelianHeightsDef_364 W ((k + 1) • P) - ((k + 1 : ℕ) : L) ^ 2 * abelianHeightsDef_364 W P) ≤
        ρ ^ 4 * e ^ 3) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp [absDef_580]
      · have h0 : abelianHeightsDef_364 W ((0 : ℕ) • P) - ((0 : ℕ) : L) ^ 2 * abelianHeightsDef_364 W P = 0 := by
          simp [abelianHeightsDef_364]
        rw [h0, map_zero]
        positivity
      · simpa using hP
      · have h1 : abelianHeightsDef_364 W ((0 + 1 : ℕ) • P) - ((0 + 1 : ℕ) : L) ^ 2 * abelianHeightsDef_364 W P =
            0 := by
          simp
        rw [h1, map_zero]
        positivity
    | succ k ih =>
      obtain ⟨⟨-, hk⟩, ⟨h_le_hyp_6414, schemes_curves_mem_lem_272⟩⟩ := ih
      refine ⟨⟨h_le_hyp_6414, schemes_curves_mem_lem_272⟩, ?_⟩
      obtain ⟨h_step_hyp_1454, -, hE⟩ :=
        abelian_heights_ne_zero_lem_306 hf hρ h4 core_arithmetic_eq_lem_23628 hPs (R := (k + 1) • P) (Q := P) h_le_hyp_6414 hP
        (small _ _ schemes_curves_mem_lem_272) le_rfl
      have e1 : (k + 1) • P + P = (k + 1 + 1) • P := (succ_nsmul P (k + 1)).symm
      have e2 : (k + 1) • P - P = k • P := by rw [succ_nsmul, add_sub_cancel_right]
      rw [e1, e2] at hE
      rw [e1] at h_step_hyp_1454
      refine ⟨h_step_hyp_1454, ?_⟩
      have hsplit :
          abelianHeightsDef_364 W ((k + 1 + 1) • P) - ((k + 1 + 1 : ℕ) : L) ^ 2 * abelianHeightsDef_364 W P =
          (abelianHeightsDef_364 W ((k + 1 + 1) • P) + abelianHeightsDef_364 W (k • P) -
            2 * (abelianHeightsDef_364 W ((k + 1) • P) + abelianHeightsDef_364 W P)) -
          (abelianHeightsDef_364 W (k • P) - (k : L) ^ 2 * abelianHeightsDef_364 W P) +
          2 * (abelianHeightsDef_364 W ((k + 1) • P) - ((k + 1 : ℕ) : L) ^ 2 * abelianHeightsDef_364 W P) := by
        push_cast
        ring
      rw [hsplit]
      refine abelian_heights_le_lem_404 hf (abelian_heights_le_lem_1022 hf hE hk) ?_
      rw [map_mul]
      calc f 2 * f (abelianHeightsDef_364 W ((k + 1) • P) - ((k + 1 : ℕ) : L) ^ 2 * abelianHeightsDef_364 W P) ≤
            1 * (ρ ^ 4 * e ^ 3) := by
            gcongr
            exact abelian_heights_le_lem_356 hf 2
        _ = ρ ^ 4 * e ^ 3 := one_mul _
  exact (pair n).1

end h_step_hyp_30374

section Place

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private noncomputable def IsAbelianHeightsLtPred28 : AbsoluteValue L ℝ :=
  w.adicAbv (show (1 : ℝ≥0) < 2 by norm_num)

private lemma val_iff_lem_366 : IsNonarchimedean (IsAbelianHeightsLtPred28 w) :=
  w.isNonarchimedean_adicAbv _

private lemma val_norm_iff_lem (a b : L) :
    w.valuation L a ≤ w.valuation L b ↔ IsAbelianHeightsLtPred28 w a ≤ IsAbelianHeightsLtPred28 w b := by
  change _ ↔ (w.adicAbvDef _ a : ℝ) ≤ (w.adicAbvDef _ b : ℝ)
  rw [NNReal.coe_le_coe, HeightOneSpectrum.adicAbvDef, HeightOneSpectrum.adicAbvDef]
  exact ((WithZeroMulInt.toNNReal_strictMono (show (1 : ℝ≥0) < 2 by norm_num)).le_iff_le).symm

private lemma abelian_heights_eq_of_val_lem_16 {a : L} (ha : w.valuation L a = 1) : IsAbelianHeightsLtPred28 w a = 1 := by
  apply le_antisymm
  · rw [← map_one (IsAbelianHeightsLtPred28 w), ← val_norm_iff_lem, ha, map_one]
  · rw [← map_one (IsAbelianHeightsLtPred28 w), ← val_norm_iff_lem, ha, map_one]

end Place

theorem abelian_heights_eq_lem_2556 : PrimeSpectrumPrimeValStruct14 := by
  intro L _ _ W w p x y h hΔ hp h_step_hyp_16442 h4 hpP
  classical
  set f := IsAbelianHeightsLtPred28 w with h_step_hyp_24744
  have hf : IsNonarchimedean f := val_iff_lem_366 w
  have key := val_norm_iff_lem w
  have h_step_hyp_46416 : f (2 * 3 * p) = 1 := by
    have := abelian_heights_eq_of_val_lem_16 w h_step_hyp_16442
    rwa [show (6 : L) = 2 * 3 by norm_num] at this
  rw [map_mul, map_mul] at h_step_hyp_46416
  have h_ne_zero_hyp_236 := abelian_heights_le_lem_356 hf (f := f) 2
  have h_eq_hyp_1388 := abelian_heights_le_lem_356 hf (f := f) 3
  have matrix_linear_eq_lem_8968 := abs_le_lem_390 hf (f := f) p
  have h_le_hyp_11598 := AbsoluteValue.nonneg f (2 : L)
  have h_le_hyp_10858 := AbsoluteValue.nonneg f (3 : L)
  have hp0 := AbsoluteValue.nonneg f (p : L)
  have h2 : f 2 = 1 := by nlinarith [mul_le_mul h_eq_hyp_1388 matrix_linear_eq_lem_8968 hp0 zero_le_one]
  have h3 : f 3 = 1 := by nlinarith [mul_le_mul h_ne_zero_hyp_236 matrix_linear_eq_lem_8968 hp0 zero_le_one]
  have hpf : f p = 1 := by nlinarith [mul_le_mul h_ne_zero_hyp_236 h_eq_hyp_1388 h_le_hyp_10858 zero_le_one]
  have h_lt_hyp_2000 : 0 < f W.Δ := AbsoluteValue.pos _ hΔ
  set ρ := f W.Δ ^ ((12 : ℕ) : ℝ)⁻¹ with h_step_hyp_49854
  have hρ : 0 < ρ := Real.rpow_pos_of_pos h_lt_hyp_2000 _
  have h_lt_hyp_1532 : ρ ^ 12 = f W.Δ := Real.rpow_inv_natCast_pow h_lt_hyp_2000.le (by norm_num)
  have h_eq_hyp_1426 : f W.c₄ ≤ ρ ^ 4 := by
    have h_eq_hyp_1048 := (key _ _).1 h4
    rw [map_pow, ← h_lt_hyp_1532] at h_eq_hyp_1048
    exact le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) (by
      rw [← pow_mul]; exact h_eq_hyp_1048)
  have h_step_hyp_53056 : f W.c₆ ≤ ρ ^ 6 := by
    have hrel : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
    have hle : f (W.c₆ ^ 2) ≤ ρ ^ 12 := by
      rw [hrel]
      refine abelian_heights_le_lem_1022 hf ?_ ?_
      · rw [map_pow]
        calc f W.c₄ ^ 3 ≤ (ρ ^ 4) ^ 3 := by gcongr
          _ = ρ ^ 12 := by ring
      · rw [map_mul, h_lt_hyp_1532]
        calc f 1728 * f W.Δ ≤ 1 * f W.Δ := by gcongr; exact abelian_heights_le_lem_356 hf 1728
          _ = f W.Δ := one_mul _
    rw [map_pow] at hle
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (by
      rw [← pow_mul]; exact hle)
  have hX : f (12 * x + W.b₂) ≤ ρ ^ 2 := by
    by_contra hlt
    rw [not_le] at hlt
    have h_eq_hyp_7576 : absDef_580 W (Affine.Point.some x y h) = 12 * x + W.b₂ := by
      simp [absDef_580]
    have h_step_hyp_61424 : 12 * x + W.b₂ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hlt
      have : 0 < ρ ^ 2 := by positivity
      linarith
    have hinv : abelianHeightsDef_364 W (Affine.Point.some x y h) = (12 * x + W.b₂)⁻¹ := by
      simp [abelianHeightsDef_364, h_eq_hyp_7576]
    have hPs : ρ ^ 2 * f (abelianHeightsDef_364 W (Affine.Point.some x y h)) < 1 := by
      rw [hinv, map_inv₀, ← div_eq_mul_inv, div_lt_one (AbsoluteValue.pos _ h_step_hyp_61424)]
      exact hlt
    obtain ⟨-, hbound⟩ := abelian_heights_ne_zero_lem_6 hf hρ h_eq_hyp_1426 h_step_hyp_53056 (h_eq_hyp_7576 ▸ h_step_hyp_61424) hPs p
    rw [hpP, hinv] at hbound
    have witt_subspace_eq_zero_lem_174 : abelianHeightsDef_364 W (0 : W.toAffine.Point) = 0 := by simp [abelianHeightsDef_364]
    rw [witt_subspace_eq_zero_lem_174, zero_sub, map_neg_eq_map, map_mul, map_pow, hpf, one_pow, one_mul] at hbound
    have he : 0 < f (12 * x + W.b₂)⁻¹ := AbsoluteValue.pos _ (inv_ne_zero h_step_hyp_61424)
    have h_step_hyp_47216 : ρ ^ 2 * f (12 * x + W.b₂)⁻¹ < 1 := hinv ▸ hPs
    have : ρ ^ 4 * f (12 * x + W.b₂)⁻¹ ^ 3 < f (12 * x + W.b₂)⁻¹ := by
      calc ρ ^ 4 * f (12 * x + W.b₂)⁻¹ ^ 3 =
            f (12 * x + W.b₂)⁻¹ * (ρ ^ 2 * f (12 * x + W.b₂)⁻¹) ^ 2 := by ring
        _ < f (12 * x + W.b₂)⁻¹ * 1 := by
          gcongr
          exact pow_lt_one₀ (by positivity) h_step_hyp_47216 (by norm_num)
        _ = f (12 * x + W.b₂)⁻¹ := mul_one _
    linarith
  have h_step_hyp_61424 := AbsoluteValue.nonneg f (12 * x + W.b₂)
  refine ⟨?_, ?_⟩
  · rw [key, map_pow, ← h_lt_hyp_1532]
    calc f (12 * x + W.b₂) ^ 6 ≤ (ρ ^ 2) ^ 6 := by gcongr
      _ = ρ ^ 12 := by ring
  · have heq := (W.toAffine.equation_iff x y).mp h.1
    have hY : (432 : L) * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
        (12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂) - 2 * W.c₆ := by
      simp only [c₄, c₆, b₂, b₄, b₆]
      linear_combination 1728 * heq
    have h_log_hyp_88 : f 432 = 1 := by
      rw [show (432 : L) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
      norm_num
    have h_mem_hyp_2592 : f (2 * y + W.a₁ * x + W.a₃) ^ 2 ≤ ρ ^ 6 := by
      have := congrArg f hY
      rw [map_mul, h_log_hyp_88, one_mul, map_pow] at this
      rw [this]
      refine abelian_heights_le_lem_1022 hf (abelian_heights_le_lem_1022 hf ?_ ?_) ?_
      · rw [map_pow]
        calc f (12 * x + W.b₂) ^ 3 ≤ (ρ ^ 2) ^ 3 := by gcongr
          _ = ρ ^ 6 := by ring
      · rw [map_mul, map_mul]
        calc f 3 * f W.c₄ * f (12 * x + W.b₂) ≤ 1 * ρ ^ 4 * ρ ^ 2 := by
              gcongr
          _ = ρ ^ 6 := by ring
      · rw [map_mul]
        calc f 2 * f W.c₆ ≤ 1 * ρ ^ 6 := by gcongr
          _ = ρ ^ 6 := one_mul _
    rw [key, map_pow, ← h_lt_hyp_1532]
    calc f (2 * y + W.a₁ * x + W.a₃) ^ 4 = (f (2 * y + W.a₁ * x + W.a₃) ^ 2) ^ 2 := by ring
      _ ≤ (ρ ^ 6) ^ 2 := by gcongr
      _ = ρ ^ 12 := by ring

end Corollaries
