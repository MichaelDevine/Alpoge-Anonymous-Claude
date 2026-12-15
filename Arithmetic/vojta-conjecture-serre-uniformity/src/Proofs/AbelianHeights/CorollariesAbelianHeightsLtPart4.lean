module

public import Proofs.AbelianHeights.CorollariesAbelianHeights466

@[expose] public section

namespace Corollaries

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma abelian_heights_lt_lem_24 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {x y : K} {c : ℝ} (hx : v x < c)
    (hy : v y < c) : v (x + y) < c :=
  (core_arithmetic_eq_lem_15176 x y).trans_lt (max_lt hx hy)

private lemma abelian_heights_lt_lem (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {x y : K} (h : v y < v x) :
    v (x + y) = v x :=
  core_arithmetic_eq_lem_15176.add_eq_left_of_lt (fun z ↦ v.map_neg z) h

private lemma core_arithmetic_le_lem_5624 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (x y : K) : v (x - y) ≤ max (v x) (v y) := by
  simpa [sub_eq_add_neg] using core_arithmetic_eq_lem_15176 x (-y)

private lemma abelian_heights_eq_lem_582 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {x y : K} (h : v x ≠ v y) :
    v (x - y) = max (v x) (v y) := by
  rw [sub_eq_add_neg, core_arithmetic_eq_lem_15176.add_eq_max_of_ne (fun z ↦ v.map_neg z) (by rwa [v.map_neg]),
    v.map_neg]

theorem abelian_heights_ne_zero_lem_344 : IsAbelianHeightsEqPred628 := by
  classical
  intro h_step_hyp_29076 K _ v W core_arithmetic_eq_lem_15176 ⟨hb₂, h_ne_zero_hyp_388, h_eq_hyp_7738, h_eq_hyp_9462, h_step_hyp_57896⟩ P Q core_arithmetic_eq_lem_22782 hba polynomial_rings_lt_lem_106
  have coeff_ne_zero_of_val_lem (R : W.toAffine.Point) (hR : v (R.xRep 0) < 1) : R ≠ 0 := by
    rintro rfl
    simp [Affine.Point.xRep_zero] at hR
  obtain ⟨-, -, hroots, witt_subspace_eq_zero_lem_174, -⟩ :=
    h_step_hyp_29076 K v W core_arithmetic_eq_lem_15176 P Q (coeff_ne_zero_of_val_lem P polynomial_rings_lt_lem_106) (coeff_ne_zero_of_val_lem Q (hba.trans_lt polynomial_rings_lt_lem_106)) _ _ _ _ _ rfl rfl rfl rfl rfl
  set A := v ((P + Q).xRep 0)
  set B := v ((P - Q).xRep 0)
  set β := v W.b₈
  set r := √β with h_step_hyp_22344
  set x := P.xRep 0
  set y := Q.xRep 0
  set a := v x
  set b := v y
  set s := v (abelianHeightsDef_466 W x y)
  set t := v (abelianHeightsDef_458 W x y)
  set u := v (x - y) ^ 2 with h_step_hyp_42056
  set c : ℝ → ℝ := fun z ↦ max (min z 1) r with hc
  have hpos (R : W.toAffine.Point) : abelianHeightsDef_714 v W R = c (v (R.xRep 0)) := rfl
  have hβ : 0 < β := v.pos h_step_hyp_57896
  have hr : 0 < r := Real.sqrt_pos.2 hβ
  have hr1 : r < 1 := by rw [h_step_hyp_22344, Real.sqrt_lt' one_pos, one_pow]; exact h_eq_hyp_9462
  have h_eq_hyp_2206 : r ^ 2 = β := Real.sq_sqrt hβ.le
  have polynomial_rings_eq_lem_496 : 0 < b := hr.trans core_arithmetic_eq_lem_22782
  have ha0 : 0 < a := polynomial_rings_eq_lem_496.trans_le hba
  have h_eq_hyp_1056 : 0 < a * b := mul_pos ha0 polynomial_rings_eq_lem_496
  have h_lt_hyp_500 : β < b := by nlinarith
  have h_log_hyp_264 : β < b ^ 2 := by nlinarith
  have h_lt_hyp_1368 : β < a * b := h_log_hyp_264.trans_le (by nlinarith)
  have h_lt_hyp_1894 : a * b < 1 := by nlinarith
  have hxy : v (x * y) = a * b := v.map_mul x y
  have hsum : v (x + y) ≤ a := (core_arithmetic_eq_lem_15176 x y).trans (max_le le_rfl hba)
  have htwo : v 2 ≤ 1 := by simpa [one_add_one_eq_two] using core_arithmetic_eq_lem_15176 1 1
  have ht : t = a * b := by
    have h : abelianHeightsDef_458 W x y =
        W.b₂ * (x * y) + (2 * (x + y) * (x * y) + W.b₄ * (x + y) + W.b₆) := by
      unfold abelianHeightsDef_458
      ring
    have hlead : v (W.b₂ * (x * y)) = a * b := by rw [v.map_mul, hb₂, one_mul, hxy]
    change v (abelianHeightsDef_458 W x y) = a * b
    rw [h, abelian_heights_lt_lem core_arithmetic_eq_lem_15176, hlead]
    rw [hlead]
    refine abelian_heights_lt_lem_24 core_arithmetic_eq_lem_15176 (abelian_heights_lt_lem_24 core_arithmetic_eq_lem_15176 ?_ ?_) (h_eq_hyp_7738.trans_lt h_lt_hyp_1368)
    · have h2 := mul_le_mul htwo hsum (v.nonneg _) zero_le_one
      rw [v.map_mul, v.map_mul, hxy]
      nlinarith
    · rw [v.map_mul]
      nlinarith [mul_le_mul h_ne_zero_hyp_388 hsum (v.nonneg _) hβ.le]
  have h_eq_hyp_310 : v (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) = β := by
    rw [add_comm, abelian_heights_lt_lem core_arithmetic_eq_lem_15176]
    refine abelian_heights_lt_lem_24 core_arithmetic_eq_lem_15176 ?_ ?_
    · rw [v.map_mul, hxy]
      nlinarith [mul_le_mul_of_nonneg_right h_ne_zero_hyp_388 h_eq_hyp_1056.le]
    · rw [v.map_mul]
      nlinarith [mul_le_mul h_eq_hyp_7738 hsum (v.nonneg _) hβ.le]
  have mvpoly_poly_tot_deg_le_lem_206 : abelianHeightsDef_466 W x y = (x * y) ^ 2 - (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) := by
    unfold abelianHeightsDef_466
    ring
  have hsq : v ((x * y) ^ 2) = (a * b) ^ 2 := by rw [map_pow, hxy]
  have hsle : s ≤ max ((a * b) ^ 2) β := by
    have h := core_arithmetic_le_lem_5624 core_arithmetic_eq_lem_15176 ((x * y) ^ 2) (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈)
    rwa [hsq, h_eq_hyp_310, ← mvpoly_poly_tot_deg_le_lem_206] at h
  have hs0 : 0 ≤ s := v.nonneg _
  set M := max (a * b) (β / (a * b)) with hM
  have hrM : r ≤ M := by
    rcases le_or_gt r (a * b) with h | h
    · exact le_max_of_le_left h
    · refine le_max_of_le_right ?_
      rw [le_div_iff₀ h_eq_hyp_1056]
      nlinarith
  have hM1 : M < 1 := max_lt h_lt_hyp_1894 ((div_lt_one h_eq_hyp_1056).2 h_lt_hyp_1368)
  have hst : c (s / t) = M := by
    rw [ht]
    by_cases coeff_ne_zero_of_val_lem : (a * b) ^ 2 = β
    · have h_step_hyp_18314 : a * b = r := (pow_left_inj₀ h_eq_hyp_1056.le hr.le two_ne_zero).1 (coeff_ne_zero_of_val_lem.trans h_eq_hyp_2206.symm)
      have hMr : M = r := by rw [hM, ← coeff_ne_zero_of_val_lem, h_step_hyp_18314, sq, mul_div_cancel_right₀ _ hr.ne', max_self]
      have hsr : s / (a * b) ≤ r := by
        rw [div_le_iff₀ h_eq_hyp_1056, h_step_hyp_18314, ← sq, h_eq_hyp_2206]
        simpa [← coeff_ne_zero_of_val_lem] using hsle
      rw [hMr, hc]
      exact max_eq_right ((min_le_left _ _).trans hsr)
    · have hseq : s = max ((a * b) ^ 2) β := by
        simp only [s, mvpoly_poly_tot_deg_le_lem_206]
        rw [abelian_heights_eq_lem_582 core_arithmetic_eq_lem_15176 (by rwa [hsq, h_eq_hyp_310]), hsq, h_eq_hyp_310]
      rw [hseq, ← max_div_div_right h_eq_hyp_1056.le, sq, mul_self_div_self, hc]
      simp only
      rw [min_eq_left hM1.le, max_eq_left hrM]
  have h_step_hyp_4914 : ∃ X, c X = b / a ∧
      ({A, B} : Multiset ℝ) = {X, s / t} := by
    rcases hba.lt_or_eq with hlt | heq
    · have hu : u = a ^ 2 := by
        rw [h_step_hyp_42056, sub_eq_add_neg, abelian_heights_lt_lem core_arithmetic_eq_lem_15176 (by rwa [v.map_neg])]
      have finrank_le_lem_260 : s < b ^ 2 := hsle.trans_lt (max_lt (by
        rw [mul_pow]
        exact mul_lt_of_lt_one_left (pow_pos polynomial_rings_eq_lem_496 2) (pow_lt_one₀ ha0.le polynomial_rings_lt_lem_106 two_ne_zero)) h_log_hyp_264)
      refine ⟨t / u, ?_, hroots (by rw [hu]; positivity) ?_⟩
      · have h_lt_hyp_1536 : b / a < 1 := (div_lt_one ha0).2 hlt
        have h_eq_hyp_4556 : t / u = b / a := by
          rw [ht, hu, sq, mul_div_mul_left _ _ ha0.ne']
        rw [h_eq_hyp_4556, hc]
        simp only
        rw [min_eq_left h_lt_hyp_1536.le, max_eq_left (core_arithmetic_eq_lem_22782.le.trans (le_div_self polynomial_rings_eq_lem_496.le ha0 polynomial_rings_lt_lem_106.le))]
      · rw [hu, ht]
        exact (mul_lt_mul_of_pos_right finrank_le_lem_260 (pow_pos ha0 2)).trans_eq (by ring)
    · have hab : b / a = 1 := by rw [heq, div_self ha0.ne']
      have hc1 (X : ℝ) (hX : 1 ≤ X) : c X = b / a := by
        rw [hab, hc]
        simp only
        rw [min_eq_right hX, max_eq_left hr1.le]
      have hua : u ≤ a ^ 2 := by
        rw [h_step_hyp_42056]
        exact pow_le_pow_left₀ (v.nonneg _) ((core_arithmetic_le_lem_5624 core_arithmetic_eq_lem_15176 x y).trans (max_le le_rfl hba)) 2
      rcases (sq_nonneg (v (x - y))).lt_or_eq with hu0 | hu0
      · have hsa : s < a ^ 2 := hsle.trans_lt (max_lt (by
          rw [mul_pow]
          exact mul_lt_of_lt_one_right (pow_pos ha0 2) (pow_lt_one₀ polynomial_rings_eq_lem_496.le (hba.trans_lt polynomial_rings_lt_lem_106)
            two_ne_zero)) (heq ▸ h_log_hyp_264))
        refine ⟨t / u, hc1 _ ?_, hroots hu0 ?_⟩
        · rw [one_le_div hu0, ht, heq, ← sq]
          exact hua
        · calc s * u ≤ s * a ^ 2 := mul_le_mul_of_nonneg_left hua hs0
            _ < a ^ 2 * a ^ 2 := mul_lt_mul_of_pos_right hsa (pow_pos ha0 2)
            _ = t ^ 2 := by rw [ht, heq]; ring
      · exact ⟨1, hc1 1 le_rfl, witt_subspace_eq_zero_lem_174 hu0.symm (ht ▸ h_eq_hyp_1056)⟩
  obtain ⟨X, hX, hAB⟩ := h_step_hyp_4914
  have h_step_hyp_49018 : abelianHeightsDef_714 v W P = a := by
    rw [hpos, hc]
    simp only
    rw [min_eq_left polynomial_rings_lt_lem_106.le, max_eq_left (core_arithmetic_eq_lem_22782.trans_le hba).le]
  have h_step_hyp_39698 : abelianHeightsDef_714 v W Q = b := by
    rw [hpos, hc]
    simp only
    rw [min_eq_left (hba.trans_lt polynomial_rings_lt_lem_106).le, max_eq_left core_arithmetic_eq_lem_22782.le]
  rw [IsAbelianHeightsPropPred34, h_step_hyp_49018, h_step_hyp_39698, min_eq_right hba, max_eq_left hba, hpos (P + Q), hpos (P - Q)]
  simpa [hX, hst] using congrArg (Multiset.map c) hAB

end Corollaries
