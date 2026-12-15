module

public import Proofs.AbelianHeights.CorollariesAbelianHeights466

public section

namespace Corollaries

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma abelian_heights_le_lem_916 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (x y : K) :
    v (x - y) ≤ max (v x) (v y) := by
  simpa [sub_eq_add_neg] using core_arithmetic_eq_lem_15176 x (-y)

private lemma abelian_heights_le_lem_390 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hW : IsAbelianHeightsNeZeroPred68 v W) {x y : K} (hx : v x < 1) (hy : v y ≤ √(v W.b₈)) :
    v (abelianHeightsDef_466 W x y) = v W.b₈ ∧ v (abelianHeightsDef_458 W x y) ≤ max (v x * v y) (v W.b₈) := by
  obtain ⟨hb₂, h_ne_zero_hyp_388, h_eq_hyp_7738, h_step_hyp_33886, h_eq_hyp_9462⟩ := hW
  have hβ : 0 < v W.b₈ := v.pos h_eq_hyp_9462
  have hr0 : 0 < √(v W.b₈) := Real.sqrt_pos.2 hβ
  have hr : √(v W.b₈) ^ 2 = v W.b₈ := Real.sq_sqrt hβ.le
  have hr1 : √(v W.b₈) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h_step_hyp_33886
  have ha := v.nonneg x
  have hb := v.nonneg y
  have hs1 : v (x + y) < 1 := (core_arithmetic_eq_lem_15176 x y).trans_lt (max_lt hx (hy.trans_lt hr1))
  have hs0 := v.nonneg (x + y)
  have h2 : v 2 ≤ 1 := by simpa [one_add_one_eq_two] using core_arithmetic_eq_lem_15176 1 1
  have hab : v x * v y < √(v W.b₈) := by nlinarith
  have h_eq_hyp_1056 := mul_nonneg ha hb
  have h_lt_hyp_1894 : v x * v y < 1 := hab.trans hr1
  have h_prod_mem_hyp_4 : v ((x * y) ^ 2 - W.b₄ * (x * y) - W.b₆ * (x + y)) < v (-W.b₈) := by
    rw [v.map_neg]
    refine (abelian_heights_le_lem_916 core_arithmetic_eq_lem_15176 _ _).trans_lt
      (max_lt ((abelian_heights_le_lem_916 core_arithmetic_eq_lem_15176 _ _).trans_lt (max_lt ?_ ?_)) ?_)
    · simp only [map_pow, map_mul]
      nlinarith [mul_self_lt_mul_self h_eq_hyp_1056 hab]
    · simp only [map_mul]
      nlinarith [v.nonneg W.b₄]
    · simp only [map_mul]
      nlinarith [v.nonneg W.b₆]
  refine ⟨?_, ?_⟩
  · have h := core_arithmetic_eq_lem_15176.add_eq_right_of_lt (fun z ↦ v.map_neg z) h_prod_mem_hyp_4
    rwa [v.map_neg, ← sub_eq_add_neg] at h
  · rw [abelianHeightsDef_458]
    refine (core_arithmetic_eq_lem_15176 _ _).trans (max_le ((core_arithmetic_eq_lem_15176 _ _).trans (max_le ((core_arithmetic_eq_lem_15176 _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · simp only [map_mul]
      have h2s := mul_le_mul h2 hs1.le hs0 zero_le_one
      exact le_max_of_le_left (by nlinarith [v.nonneg (2 : K)])
    · simp only [map_mul, hb₂, one_mul]
      exact le_max_left _ _
    · simp only [map_mul]
      exact le_max_of_le_right (by nlinarith [v.nonneg W.b₄])
    · exact le_max_of_le_right h_eq_hyp_7738

theorem abelian_heights_eq_lem_1984 : IsAbelianHeightsEqPred256 := by
  unfold IsAbelianHeightsEqPred256 AbelianHeightsStruct98
  intro h_step_hyp_29076 K _ v W core_arithmetic_eq_lem_15176 hW P Q hP hQ
  obtain ⟨hs, ht⟩ := abelian_heights_le_lem_390 core_arithmetic_eq_lem_15176 hW hP hQ
  have hβ : 0 < v W.b₈ := v.pos hW.2.2.2.2
  have h_le_hyp_2972 : v W.b₈ < 1 := hW.2.2.2.1
  set r := √(v W.b₈) with h_step_hyp_7974
  have hr0 : 0 < r := Real.sqrt_pos.2 hβ
  have hr : r ^ 2 = v W.b₈ := Real.sq_sqrt hβ.le
  have hr1 : r < 1 := by rw [h_step_hyp_7974, Real.sqrt_lt' one_pos]; simpa using h_le_hyp_2972
  have coeff_ne_zero_of_val_lem (R : W.toAffine.Point) (hR : v (R.xRep 0) < 1) : R ≠ 0 := by
    rintro rfl
    simp [Affine.Point.xRep_zero] at hR
  obtain ⟨h_eq, -, -, -, h_one⟩ :=
    h_step_hyp_29076 K v W core_arithmetic_eq_lem_15176 P Q (coeff_ne_zero_of_val_lem P hP) (coeff_ne_zero_of_val_lem Q (hQ.trans_lt hr1)) _ _ _ _ _ rfl rfl rfl rfl rfl
  have h_step_hyp_39698 : abelianHeightsDef_714 v W Q = r := by
    rw [abelianHeightsDef_714, min_eq_left (hQ.trans hr1.le)]
    exact max_eq_right hQ
  set a := v (P.xRep 0)
  have hb := v.nonneg (Q.xRep 0)
  rw [IsAbelianHeightsPropPred34, h_step_hyp_39698]
  rcases le_or_gt a r with matrix_linear_eq_zero_lem_1486 | matrix_linear_eq_zero_lem_1486
  · have hu : v (P.xRep 0 - Q.xRep 0) ^ 2 ≤ v W.b₈ := by
      rw [← hr]
      exact pow_le_pow_left₀ (v.nonneg _) ((abelian_heights_le_lem_916 core_arithmetic_eq_lem_15176 _ _).trans (max_le matrix_linear_eq_zero_lem_1486 hQ)) 2
    have hab : a * v (Q.xRep 0) ≤ v W.b₈ := by nlinarith [v.nonneg (P.xRep 0)]
    obtain ⟨h1, h2⟩ := h_one (by rw [hs]; exact hβ) (by rw [hs]; exact ht.trans (max_le hab le_rfl))
      (by rw [hs]; exact hu)
    have hpos (R : W.toAffine.Point) (hR : 1 ≤ v (R.xRep 0)) : abelianHeightsDef_714 v W R = 1 := by
      rw [abelianHeightsDef_714, min_eq_right hR]
      exact max_eq_left hr1.le
    have h_step_hyp_49018 : abelianHeightsDef_714 v W P = r := by
      rw [abelianHeightsDef_714, min_eq_left hP.le]
      exact max_eq_right matrix_linear_eq_zero_lem_1486
    have h_eq_hyp_2206 : r * r = v W.b₈ := by rw [← sq, hr]
    rw [h_step_hyp_49018, hpos _ h1, hpos _ h2, min_self, max_self, div_self hr0.ne', h_eq_hyp_2206,
      div_self hβ.ne', max_eq_right h_le_hyp_2972.le]
  · have ha0 : 0 < a := hr0.trans matrix_linear_eq_zero_lem_1486
    have hdiff : v (P.xRep 0 - Q.xRep 0) = a := by
      rw [sub_eq_add_neg]
      exact core_arithmetic_eq_lem_15176.add_eq_left_of_lt (fun z ↦ v.map_neg z) (by rw [v.map_neg]; exact hQ.trans_lt matrix_linear_eq_zero_lem_1486)
    have hra : r / a < 1 := (div_lt_one ha0).2 matrix_linear_eq_zero_lem_1486
    have hle : a * r ≤ r / a := by
      rw [le_div_iff₀ ha0]
      have prop_fld_1970 : a * a < 1 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_right prop_fld_1970 hr0]
    have hsum : v (abelianHeightsDef_458 W (P.xRep 0) (Q.xRep 0)) ≤ a * r :=
      ht.trans (max_le (by nlinarith) (by nlinarith))
    have h_step_hyp_27680 : r / a * a ^ 2 = a * r := by
      rw [div_mul_eq_mul_div, div_eq_iff ha0.ne']
      ring
    obtain ⟨h1, h2⟩ := h_eq (r / a) (div_pos hr0 ha0) (by rw [hdiff]; positivity)
      (by rw [hs, hdiff, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 ha0.ne'), hr])
      (by rw [hdiff, h_step_hyp_27680]; exact hsum)
    have hpos (R : W.toAffine.Point) (hR : v (R.xRep 0) = r / a) : abelianHeightsDef_714 v W R = r / a := by
      rw [abelianHeightsDef_714, hR, min_eq_left hra.le]
      exact max_eq_left (le_div_self hr0.le ha0 hP.le)
    have h_step_hyp_49018 : abelianHeightsDef_714 v W P = a := by
      rw [abelianHeightsDef_714, min_eq_left hP.le]
      exact max_eq_left matrix_linear_eq_zero_lem_1486.le
    have h_step_hyp_30944 : v W.b₈ / (a * r) = r / a := by
      rw [← hr, div_eq_div_iff (by positivity) ha0.ne']
      ring
    rw [h_step_hyp_49018, hpos _ h1, hpos _ h2, min_eq_right matrix_linear_eq_zero_lem_1486.le, max_eq_left matrix_linear_eq_zero_lem_1486.le, h_step_hyp_30944,
      max_eq_right hle]

end Corollaries
