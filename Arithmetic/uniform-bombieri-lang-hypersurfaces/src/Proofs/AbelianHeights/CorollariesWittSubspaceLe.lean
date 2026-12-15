module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart29

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma witt_subspace_le_lem_1106 {b c : WithZero (Multiplicative ℤ)} (hc : c ≠ 0)
    (h : b * c ≤ c) : b ≤ 1 := by
  have h' := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_assoc, mul_inv_cancel₀ hc, mul_one] at h'

open Classical in
theorem abelian_heights_le_lem_1024 (hW : AbelianHeightsStruct50 val W) {P Q : W.toAffine.Point} (hP : P ≠ 0)
    (hQ : Q ≠ 0) (hxP : 1 < val (P.xRep 0)) (hxQ : val (Q.xRep 0) ≤ 1) :
    val ((P + Q).xRep 0) ≤ 1 := by
  set x := P.xRep 0 with h_step_hyp_23350
  set y := Q.xRep 0 with h_step_hyp_61354
  set a := val x with h_step_hyp_7092
  have polynomial_rings_lt_lem_106 : 1 ≤ a := hxP.le
  have hya : val y ≤ a := hxQ.trans polynomial_rings_lt_lem_106
  have hyx : val y < val x := hxQ.trans_lt hxP
  have hxy : x ≠ y := fun h => hyx.ne (by rw [h])
  have ha0 : a ≠ 0 := ne_of_gt (zero_lt_one.trans hxP)
  have prop_fld_1970 : a ≤ a * a := le_mul_of_one_le_left' polynomial_rings_lt_lem_106
  have h_le_hyp_12906 : 1 ≤ a * a := polynomial_rings_lt_lem_106.trans prop_fld_1970
  have h2 : val (2 : K) = 1 := hW.discr_eq_of_nat_deg_lem
  have h4 : val (4 : K) = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hb₂ : W.b₂ = 0 := by simp [WeierstrassCurve.b₂, hW.a₁_eq, hW.a₂_eq]
  have h_ne_zero_hyp_388 : W.b₄ = 2 * W.a₄ := by simp [WeierstrassCurve.b₄, hW.a₁_eq, hW.a₃_eq]
  have h_eq_hyp_7738 : W.b₆ = 4 * W.a₆ := by simp [WeierstrassCurve.b₆, hW.a₃_eq]
  have h_eq_hyp_9462 : W.b₈ = -W.a₄ ^ 2 := by
    simp [WeierstrassCurve.b₈, hW.a₁_eq, hW.a₂_eq, hW.a₃_eq]
  have hsum : val (x + y) ≤ a := Valuation.map_add_le _ le_rfl hya
  have mvpoly_poly_tot_deg_le_lem_206 : val (x * y) ≤ a := by
    rw [map_mul]
    simpa using mul_le_mul' (le_refl a) hxQ
  have h_step_hyp_28442 : val (2 * W.a₄) ≤ 1 := by rw [map_mul, h2, one_mul]; exact hW.prop_fld_2006
  have h_step_hyp_55728 : val (4 * W.a₆) ≤ 1 := by rw [map_mul, h4, one_mul]; exact hW.prop_fld_792
  have hs : val (abelianHeightsDef_458 W x y) ≤ a * a := by
    unfold abelianHeightsDef_458
    rw [hb₂, h_ne_zero_hyp_388, h_eq_hyp_7738]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
    · rw [map_mul, map_mul, h2, one_mul]
      exact mul_le_mul' hsum mvpoly_poly_tot_deg_le_lem_206
    · simp
    · rw [map_mul]
      exact (mul_le_mul' h_step_hyp_28442 hsum).trans (by rw [one_mul]; exact prop_fld_1970)
    · exact h_step_hyp_55728.trans h_le_hyp_12906
  have ht : val (abelianHeightsDef_466 W x y) ≤ a * a := by
    unfold abelianHeightsDef_466
    rw [h_ne_zero_hyp_388, h_eq_hyp_7738, h_eq_hyp_9462]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · rw [map_pow, sq]
      exact mul_le_mul' mvpoly_poly_tot_deg_le_lem_206 mvpoly_poly_tot_deg_le_lem_206
    · rw [map_mul]
      exact (mul_le_mul' h_step_hyp_28442 mvpoly_poly_tot_deg_le_lem_206).trans (by rw [one_mul]; exact prop_fld_1970)
    · rw [map_mul]
      exact (mul_le_mul' h_step_hyp_55728 hsum).trans (by rw [one_mul]; exact prop_fld_1970)
    · rw [Valuation.map_neg, map_pow, sq]
      exact (mul_le_mul' hW.prop_fld_2006 hW.prop_fld_2006).trans (by rw [one_mul]; exact h_le_hyp_12906)
  have hU : val ((x - y) ^ 2) = a * a := by
    rw [map_pow, sq, Valuation.map_sub_eq_of_lt_left _ hyx]
  have h_step_hyp_40784 : a * a ≠ 0 := mul_ne_zero ha0 ha0
  obtain ⟨hr₁, hr₂⟩ := abelian_heights_eq_lem_786 W hP hQ hxy
  set X := (P + Q).xRep 0
  set X' := (P - Q).xRep 0
  have h_step_hyp_30444 : val (X + X') ≤ 1 := by
    refine witt_subspace_le_lem_1106 h_step_hyp_40784 ?_
    rw [← hU, ← map_mul, hr₁, hU]
    exact hs
  have h_step_hyp_52712 : val (X * X') ≤ 1 := by
    refine witt_subspace_le_lem_1106 h_step_hyp_40784 ?_
    rw [← hU, ← map_mul, hr₂, hU]
    exact ht
  by_contra hX
  rw [not_le] at hX
  by_cases hXe : val X' = val X
  · rw [map_mul, hXe] at h_step_hyp_52712
    exact (one_lt_mul'' hX hX).not_ge h_step_hyp_52712
  · rw [Valuation.map_add_of_distinct_val _ (Ne.symm hXe)] at h_step_hyp_30444
    exact (hX.trans_le (le_max_left _ _)).not_ge h_step_hyp_30444

open Classical in
theorem AbelianHeightsNs280.core_arithmetic_prop_lem_12 (hW : AbelianHeightsStruct50 val W) {S T : W.toAffine.Point}
    (hS : AbelianHeightsNs280 val S) (hT : AbelianHeightsNs280 val T) :
    AbelianHeightsNs280 val (S - T) := by
  rcases hT with rfl | hT
  · simpa using hS
  have val_fld_2864 : T ≠ 0 := by
    rintro rfl
    simp at hT
  by_contra hST
  unfold AbelianHeightsNs280 at hST
  push Not at hST
  obtain ⟨h_le_hyp_1740, h_step_hyp_48638⟩ := hST
  rcases hS with rfl | hS
  · rw [zero_sub, Affine.Point.xRep_neg] at h_step_hyp_48638
    exact hT.not_ge h_step_hyp_48638
  · have e : T + (S - T) = S := by abel
    have h := abelian_heights_le_lem_1024 hW            val_fld_2864 h_le_hyp_1740 hT h_step_hyp_48638
    rw [e] at h
    exact hS.not_ge h

end Corollaries
