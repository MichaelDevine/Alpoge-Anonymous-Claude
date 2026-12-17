module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix14

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma aux_le_lem_8821 {b c : WithZero (Multiplicative ℤ)} (hc : c ≠ 0)
    (h : b * c ≤ c) : b ≤ 1 := by
  have h' := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_assoc, mul_inv_cancel₀ hc, mul_one] at h'

open Classical in
theorem aux_le_lem_9243 (hW : WeierstrassValuationStruct val W) {P Q : W.toAffine.Point} (hP : P ≠ 0)
    (hQ : Q ≠ 0) (hxP : 1 < val (P.xRep 0)) (hxQ : val (Q.xRep 0) ≤ 1) :
    val ((P + Q).xRep 0) ≤ 1 := by
  set x := P.xRep 0 with h_step_20676
  set y := Q.xRep 0 with h_step_54288
  set a := val x with h_step_6211
  have aux_sym_4153 : 1 ≤ a := hxP.le
  have hya : val y ≤ a := hxQ.trans aux_sym_4153
  have hyx : val y < val x := hxQ.trans_lt hxP
  have hxy : x ≠ y := fun h => hyx.ne (by rw [h])
  have ha0 : a ≠ 0 := ne_of_gt (zero_lt_one.trans hxP)
  have aux_sym_9233 : a ≤ a * a := le_mul_of_one_le_left' aux_sym_4153
  have h_step_46444 : 1 ≤ a * a := aux_sym_4153.trans aux_sym_9233
  have h2 : val (2 : K) = 1 := hW.aux_sym_2699
  have h4 : val (4 : K) = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hb₂ : W.b₂ = 0 := by simp [WeierstrassCurve.b₂, hW.a₁_eq, hW.a₂_eq]
  have h_step_11590 : W.b₄ = 2 * W.a₄ := by simp [WeierstrassCurve.b₄, hW.a₁_eq, hW.a₃_eq]
  have h_step_44475 : W.b₆ = 4 * W.a₆ := by simp [WeierstrassCurve.b₆, hW.a₃_eq]
  have h_step_54017 : W.b₈ = -W.a₄ ^ 2 := by
    simp [WeierstrassCurve.b₈, hW.a₁_eq, hW.a₂_eq, hW.a₃_eq]
  have hsum : val (x + y) ≤ a := Valuation.map_add_le _ le_rfl hya
  have aux_sym_8200 : val (x * y) ≤ a := by
    rw [map_mul]
    simpa using mul_le_mul' (le_refl a) hxQ
  have h_step_25145 : val (2 * W.a₄) ≤ 1 := by rw [map_mul, h2, one_mul]; exact hW.fld_2512
  have h_step_49350 : val (4 * W.a₆) ≤ 1 := by rw [map_mul, h4, one_mul]; exact hW.fld_1050
  have hs : val (weierstrassDef_32 W x y) ≤ a * a := by
    unfold weierstrassDef_32
    rw [hb₂, h_step_11590, h_step_44475]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
    · rw [map_mul, map_mul, h2, one_mul]
      exact mul_le_mul' hsum aux_sym_8200
    · simp
    · rw [map_mul]
      exact (mul_le_mul' h_step_25145 hsum).trans (by rw [one_mul]; exact aux_sym_9233)
    · exact h_step_49350.trans h_step_46444
  have ht : val (weierstrassDef_33 W x y) ≤ a * a := by
    unfold weierstrassDef_33
    rw [h_step_11590, h_step_44475, h_step_54017]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · rw [map_pow, sq]
      exact mul_le_mul' aux_sym_8200 aux_sym_8200
    · rw [map_mul]
      exact (mul_le_mul' h_step_25145 aux_sym_8200).trans (by rw [one_mul]; exact aux_sym_9233)
    · rw [map_mul]
      exact (mul_le_mul' h_step_49350 hsum).trans (by rw [one_mul]; exact aux_sym_9233)
    · rw [Valuation.map_neg, map_pow, sq]
      exact (mul_le_mul' hW.fld_2512 hW.fld_2512).trans (by rw [one_mul]; exact h_step_46444)
  have hU : val ((x - y) ^ 2) = a * a := by
    rw [map_pow, sq, Valuation.map_sub_eq_of_lt_left _ hyx]
  have h_step_36029 : a * a ≠ 0 := mul_ne_zero ha0 ha0
  obtain ⟨hr₁, hr₂⟩ := of_weierstrass_lem_14 W hP hQ hxy
  set X := (P + Q).xRep 0
  set X' := (P - Q).xRep 0
  have h_step_26865 : val (X + X') ≤ 1 := by
    refine aux_le_lem_8821 h_step_36029 ?_
    rw [← hU, ← map_mul, hr₁, hU]
    exact hs
  have h_step_46668 : val (X * X') ≤ 1 := by
    refine aux_le_lem_8821 h_step_36029 ?_
    rw [← hU, ← map_mul, hr₂, hU]
    exact ht
  by_contra hX
  rw [not_le] at hX
  by_cases hXe : val X' = val X
  · rw [map_mul, hXe] at h_step_46668
    exact (one_lt_mul'' hX hX).not_ge h_step_46668
  · rw [Valuation.map_add_of_distinct_val _ (Ne.symm hXe)] at h_step_26865
    exact (hX.trans_le (le_max_left _ _)).not_ge h_step_26865

open Classical in
theorem AuxNs3232.aux_sym_60 (hW : WeierstrassValuationStruct val W) {S T : W.toAffine.Point}
    (hS : AuxNs3232 val S) (hT : AuxNs3232 val T) :
    AuxNs3232 val (S - T) := by
  rcases hT with rfl | hT
  · simpa using hS
  have aux_sym_4786 : T ≠ 0 := by
    rintro rfl
    simp at hT
  by_contra hST
  unfold AuxNs3232 at hST
  push Not at hST
  obtain ⟨h_step_6527, h_step_43043⟩ := hST
  rcases hS with rfl | hS
  · rw [zero_sub, Affine.Point.xRep_neg] at h_step_43043
    exact hT.not_ge h_step_43043
  · have e : T + (S - T) = S := by abel
    have h := aux_le_lem_9243 hW            aux_sym_4786 h_step_6527 hT h_step_43043
    rw [e] at h
    exact hS.not_ge h

end AuxNs3019
