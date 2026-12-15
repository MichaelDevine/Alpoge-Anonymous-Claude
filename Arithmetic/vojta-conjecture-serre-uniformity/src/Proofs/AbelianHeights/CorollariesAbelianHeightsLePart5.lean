module

public import Proofs.AbelianHeights.CorollariesAbelianHeights466

@[expose] public section

namespace Corollaries

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma abelian_heights_le_lem_368 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {x y : K} {c : ℝ} (hx : v x ≤ c)
    (hy : v y ≤ c) : v (x + y) ≤ c :=
  (core_arithmetic_eq_lem_15176 x y).trans (max_le hx hy)

private lemma abelian_heights_le_lem_1008 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {x y : K} {c : ℝ} (hx : v x ≤ c)
    (hy : v y ≤ c) : v (x - y) ≤ c := by
  rw [sub_eq_add_neg]
  exact abelian_heights_le_lem_368 core_arithmetic_eq_lem_15176 hx (by rwa [v.map_neg])

private lemma abelian_heights_eq_lem_742 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {x y : K} (h : v y < v x) :
    v (x - y) = v x := by
  rw [sub_eq_add_neg]
  exact IsNonarchimedean.add_eq_left_of_lt (f_neg := fun z ↦ v.map_neg z)
    (h_lt := by rwa [v.map_neg]) (hna := core_arithmetic_eq_lem_15176)

theorem abelian_heights_eq_lem_346 : IsAbelianHeightsEqPred846 := by
  classical
  intro h_step_hyp_29076 K _ v W core_arithmetic_eq_lem_15176 ⟨hb₂, h_ne_zero_hyp_388, h_eq_hyp_7738, h_eq_hyp_9462, h_step_hyp_57896⟩ P Q hP hQ
  set β := v W.b₈
  set r := √β with h_step_hyp_22344
  have hβ : 0 < β := v.pos h_step_hyp_57896
  have hr : 0 < r := Real.sqrt_pos.2 hβ
  have hr1 : r < 1 := by rw [h_step_hyp_22344, Real.sqrt_lt' one_pos, one_pow]; exact h_eq_hyp_9462
  have h_eq_hyp_2206 : r ^ 2 = β := Real.sq_sqrt hβ.le
  have h_step_hyp_50636 : β ≤ r := by nlinarith
  have hpos : ∀ R, abelianHeightsDef_714 v W R = max (min (v (R.xRep 0)) 1) r := fun _ ↦ rfl
  set q := max (v (Q.xRep 0)) r
  have hrq : r ≤ q := le_max_right _ _
  have polynomial_rings_eq_lem_774 : q < 1 := max_lt hQ hr1
  have hq : 0 < q := hr.trans_le hrq
  have h_step_hyp_39698 : abelianHeightsDef_714 v W Q = q := by rw [hpos, min_eq_left hQ.le]
  suffices h : abelianHeightsDef_714 v W (P + Q) = q ∧ abelianHeightsDef_714 v W (P - Q) = q by
    have h_step_hyp_49018 : abelianHeightsDef_714 v W P = 1 := by rw [hpos, min_eq_right hP, max_eq_left hr1.le]
    have h_step_hyp_6870 : β / q ≤ q := by
      rw [div_le_iff₀ hq]
      nlinarith [mul_le_mul hrq hrq hr.le hq.le]
    rw [IsAbelianHeightsPropPred34, h.1, h.2, h_step_hyp_49018, h_step_hyp_39698, min_eq_right polynomial_rings_eq_lem_774.le, max_eq_left polynomial_rings_eq_lem_774.le, div_one,
      one_mul, max_eq_left h_step_hyp_6870]
  rcases eq_or_ne P 0 with rfl | hP0
  · rw [zero_add, zero_sub, hpos (-Q), Affine.Point.xRep_neg, ← hpos]
    exact ⟨h_step_hyp_39698, h_step_hyp_39698⟩
  have h_ne_zero_hyp_604 : Q ≠ 0 := by
    rintro rfl
    simp [Affine.Point.xRep_zero] at hQ
  obtain ⟨hi, hii, -, -, -⟩ := h_step_hyp_29076 K v W core_arithmetic_eq_lem_15176 P Q hP0 h_ne_zero_hyp_604 _ _ _ _ _ rfl rfl rfl rfl rfl
  set x := P.xRep 0
  set y := Q.xRep 0
  set a := v x
  set b := v y
  have hb : 0 ≤ b := v.nonneg y
  have hba : b < a := hQ.trans_le hP
  have ha : 0 < a := hb.trans_lt hba
  have matrix_linear_eq_lem_2406 : a ≤ a ^ 2 := by nlinarith
  have h_le_hyp_14002 : 1 ≤ a ^ 2 := by nlinarith
  have hab : a * b ≤ a ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hba.le ha.le]
  have hxy : v (x * y) = a * b := v.map_mul x y
  have hsum : v (x + y) ≤ a := abelian_heights_le_lem_368 core_arithmetic_eq_lem_15176 le_rfl hba.le
  have hu : v (x - y) ^ 2 = a ^ 2 := by rw [abelian_heights_eq_lem_742 core_arithmetic_eq_lem_15176 hba]
  have hu0 : 0 < v (x - y) ^ 2 := by rw [hu]; positivity
  have h_eq_hyp_310 : v (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) ≤ β * a ^ 2 := by
    refine abelian_heights_le_lem_368 core_arithmetic_eq_lem_15176 (abelian_heights_le_lem_368 core_arithmetic_eq_lem_15176 ?_ ?_) (le_mul_of_one_le_right hβ.le h_le_hyp_14002)
    · rw [v.map_mul, hxy]
      exact (mul_le_mul_of_nonneg_right h_ne_zero_hyp_388 (mul_nonneg ha.le hb)).trans
        (mul_le_mul_of_nonneg_left hab hβ.le)
    · rw [v.map_mul]
      exact (mul_le_mul h_eq_hyp_7738 hsum (v.nonneg _) hβ.le).trans (mul_le_mul_of_nonneg_left matrix_linear_eq_lem_2406 hβ.le)
  have mvpoly_poly_tot_deg_le_lem_206 : abelianHeightsDef_466 W x y = (x * y) ^ 2 - (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) := by
    unfold abelianHeightsDef_466
    ring
  have htwo : v 2 ≤ 1 := by
    rw [← one_add_one_eq_two]
    exact abelian_heights_le_lem_368 core_arithmetic_eq_lem_15176 v.map_one.le v.map_one.le
  have ht : v (abelianHeightsDef_458 W x y) ≤ q * v (x - y) ^ 2 := by
    have hbq : b ≤ q := le_max_left _ _
    have h_le_hyp_38 : a ^ 2 * b ≤ a ^ 2 * q := mul_le_mul_of_nonneg_left hbq (sq_nonneg a)
    rw [hu]
    unfold abelianHeightsDef_458
    refine abelian_heights_le_lem_368 core_arithmetic_eq_lem_15176 (abelian_heights_le_lem_368 core_arithmetic_eq_lem_15176 (abelian_heights_le_lem_368 core_arithmetic_eq_lem_15176 ?_ ?_) ?_) ?_
    · rw [v.map_mul, v.map_mul, hxy]
      have := mul_le_mul_of_nonneg_right (mul_le_mul htwo hsum (v.nonneg _) zero_le_one)
        (mul_nonneg ha.le hb)
      linarith
    · rw [v.map_mul, hxy, hb₂, one_mul]
      linarith [mul_le_mul_of_nonneg_left hbq ha.le, mul_le_mul_of_nonneg_right matrix_linear_eq_lem_2406 hq.le]
    · rw [v.map_mul]
      linarith [mul_le_mul h_ne_zero_hyp_388 hsum (v.nonneg _) hβ.le, mul_le_mul h_step_hyp_50636 matrix_linear_eq_lem_2406 ha.le hr.le,
        mul_le_mul_of_nonneg_right hrq (sq_nonneg a)]
    · linarith [le_mul_of_one_le_right hq.le h_le_hyp_14002]
  rcases lt_or_ge r b with core_arithmetic_eq_lem_22782 | h_step_hyp_47926
  · have hqb : q = b := max_eq_left core_arithmetic_eq_lem_22782.le
    have h_log_hyp_264 : β < b ^ 2 := by nlinarith [mul_lt_mul'' core_arithmetic_eq_lem_22782 core_arithmetic_eq_lem_22782 hr.le hr.le]
    have hs : v (abelianHeightsDef_466 W x y) = q ^ 2 * v (x - y) ^ 2 := by
      rw [mvpoly_poly_tot_deg_le_lem_206, abelian_heights_eq_lem_742 core_arithmetic_eq_lem_15176, map_pow, hxy, hu, hqb]
      · ring
      · rw [map_pow, hxy]
        linarith [mul_lt_mul_of_pos_left h_log_hyp_264 (pow_pos ha 2)]
    obtain ⟨hA, hB⟩ := hi q hq hu0 hs ht
    rw [hpos, hpos, hA, hB, min_eq_left polynomial_rings_eq_lem_774.le, max_eq_left hrq]
    exact ⟨rfl, rfl⟩
  · have hqr : q = r := max_eq_right h_step_hyp_47926
    have hs : v (abelianHeightsDef_466 W x y) ≤ q ^ 2 * v (x - y) ^ 2 := by
      rw [mvpoly_poly_tot_deg_le_lem_206, hu, hqr, h_eq_hyp_2206]
      refine abelian_heights_le_lem_1008 core_arithmetic_eq_lem_15176 ?_ (by linarith)
      have hb2 : b ^ 2 ≤ β := by nlinarith [mul_le_mul h_step_hyp_47926 h_step_hyp_47926 hb hr.le]
      rw [map_pow, hxy]
      linarith [mul_le_mul_of_nonneg_left hb2 (sq_nonneg a)]
    obtain ⟨hA, hB⟩ := hii q hq hu0 hs ht
    have h_step_hyp_52390 : ∀ R : W.toAffine.Point, v (R.xRep 0) ≤ q → abelianHeightsDef_714 v W R = q := by
      intro R hR
      rw [hpos, max_eq_right ((min_le_left _ _).trans (hR.trans hqr.le)), hqr]
    exact ⟨h_step_hyp_52390 _ hA, h_step_hyp_52390 _ hB⟩

end Corollaries
