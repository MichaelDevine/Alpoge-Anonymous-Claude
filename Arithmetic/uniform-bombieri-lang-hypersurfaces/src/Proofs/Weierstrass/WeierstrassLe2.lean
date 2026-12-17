module

public import Proofs.Weierstrass.WeierstrassNumberFieldAlgHom

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma aux_le_lem_2911 (aux_sym_6589 : IsNonarchimedean v) {x y : K} {c : ℝ} (hx : v x ≤ c)
    (hy : v y ≤ c) : v (x + y) ≤ c :=
  (aux_sym_6589 x y).trans (max_le hx hy)

private lemma aux_le_lem_9140 (aux_sym_6589 : IsNonarchimedean v) {x y : K} {c : ℝ} (hx : v x ≤ c)
    (hy : v y ≤ c) : v (x - y) ≤ c := by
  rw [sub_eq_add_neg]
  exact aux_le_lem_2911 aux_sym_6589 hx (by rwa [v.map_neg])

private lemma aux_eq_lem_3858 (aux_sym_6589 : IsNonarchimedean v) {x y : K} (h : v y < v x) :
    v (x - y) = v x := by
  rw [sub_eq_add_neg]
  exact IsNonarchimedean.add_eq_left_of_lt (f_neg := fun z ↦ v.map_neg z)
    (h_lt := by rwa [v.map_neg]) (hna := aux_sym_6589)

theorem aux_lem_3842 : auxDef_10323 := by
  classical
  intro h_step_25701 K _ v W aux_sym_6589 ⟨hb₂, h_step_11590, h_step_44475, h_step_54017, h_step_51235⟩ P Q hP hQ
  set β := v W.b₈
  set r := √β with h_step_19755
  have hβ : 0 < β := v.pos h_step_51235
  have hr : 0 < r := Real.sqrt_pos.2 hβ
  have hr1 : r < 1 := by rw [h_step_19755, Real.sqrt_lt' one_pos, one_pow]; exact h_step_54017
  have h_step_12771 : r ^ 2 = β := Real.sq_sqrt hβ.le
  have h_step_44835 : β ≤ r := by nlinarith
  have hpos : ∀ R, aux_sym_9238 v W R = max (min (v (R.xRep 0)) 1) r := fun _ ↦ rfl
  set q := max (v (Q.xRep 0)) r
  have hrq : r ≤ q := le_max_right _ _
  have aux_sym_1386 : q < 1 := max_lt hQ hr1
  have hq : 0 < q := hr.trans_le hrq
  have h_step_35045 : aux_sym_9238 v W Q = q := by rw [hpos, min_eq_left hQ.le]
  suffices h : aux_sym_9238 v W (P + Q) = q ∧ aux_sym_9238 v W (P - Q) = q by
    have h_step_43369 : aux_sym_9238 v W P = 1 := by rw [hpos, min_eq_right hP, max_eq_left hr1.le]
    have h_step_6006 : β / q ≤ q := by
      rw [div_le_iff₀ hq]
      nlinarith [mul_le_mul hrq hrq hr.le hq.le]
    rw [weierstrassMultisetDef_3, h.1, h.2, h_step_43369, h_step_35045, min_eq_right aux_sym_1386.le, max_eq_left aux_sym_1386.le, div_one,
      one_mul, max_eq_left h_step_6006]
  rcases eq_or_ne P 0 with rfl | hP0
  · rw [zero_add, zero_sub, hpos (-Q), Affine.Point.xRep_neg, ← hpos]
    exact ⟨h_step_35045, h_step_35045⟩
  have h_step_17208 : Q ≠ 0 := by
    rintro rfl
    simp [Affine.Point.xRep_zero] at hQ
  obtain ⟨hi, hii, -, -, -⟩ := h_step_25701 K v W aux_sym_6589 P Q hP0 h_step_17208 _ _ _ _ _ rfl rfl rfl rfl rfl
  set x := P.xRep 0
  set y := Q.xRep 0
  set a := v x
  set b := v y
  have hb : 0 ≤ b := v.nonneg y
  have hba : b < a := hQ.trans_le hP
  have ha : 0 < a := hb.trans_lt hba
  have aux_sym_2090 : a ≤ a ^ 2 := by nlinarith
  have h_step_50652 : 1 ≤ a ^ 2 := by nlinarith
  have hab : a * b ≤ a ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hba.le ha.le]
  have hxy : v (x * y) = a * b := v.map_mul x y
  have hsum : v (x + y) ≤ a := aux_le_lem_2911 aux_sym_6589 le_rfl hba.le
  have hu : v (x - y) ^ 2 = a ^ 2 := by rw [aux_eq_lem_3858 aux_sym_6589 hba]
  have hu0 : 0 < v (x - y) ^ 2 := by rw [hu]; positivity
  have h_step_1963 : v (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) ≤ β * a ^ 2 := by
    refine aux_le_lem_2911 aux_sym_6589 (aux_le_lem_2911 aux_sym_6589 ?_ ?_) (le_mul_of_one_le_right hβ.le h_step_50652)
    · rw [v.map_mul, hxy]
      exact (mul_le_mul_of_nonneg_right h_step_11590 (mul_nonneg ha.le hb)).trans
        (mul_le_mul_of_nonneg_left hab hβ.le)
    · rw [v.map_mul]
      exact (mul_le_mul h_step_44475 hsum (v.nonneg _) hβ.le).trans (mul_le_mul_of_nonneg_left aux_sym_2090 hβ.le)
  have aux_sym_8200 : weierstrassDef_33 W x y = (x * y) ^ 2 - (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) := by
    unfold weierstrassDef_33
    ring
  have htwo : v 2 ≤ 1 := by
    rw [← one_add_one_eq_two]
    exact aux_le_lem_2911 aux_sym_6589 v.map_one.le v.map_one.le
  have ht : v (weierstrassDef_32 W x y) ≤ q * v (x - y) ^ 2 := by
    have hbq : b ≤ q := le_max_left _ _
    have h_step_199 : a ^ 2 * b ≤ a ^ 2 * q := mul_le_mul_of_nonneg_left hbq (sq_nonneg a)
    rw [hu]
    unfold weierstrassDef_32
    refine aux_le_lem_2911 aux_sym_6589 (aux_le_lem_2911 aux_sym_6589 (aux_le_lem_2911 aux_sym_6589 ?_ ?_) ?_) ?_
    · rw [v.map_mul, v.map_mul, hxy]
      have := mul_le_mul_of_nonneg_right (mul_le_mul htwo hsum (v.nonneg _) zero_le_one)
        (mul_nonneg ha.le hb)
      linarith
    · rw [v.map_mul, hxy, hb₂, one_mul]
      linarith [mul_le_mul_of_nonneg_left hbq ha.le, mul_le_mul_of_nonneg_right aux_sym_2090 hq.le]
    · rw [v.map_mul]
      linarith [mul_le_mul h_step_11590 hsum (v.nonneg _) hβ.le, mul_le_mul h_step_44835 aux_sym_2090 ha.le hr.le,
        mul_le_mul_of_nonneg_right hrq (sq_nonneg a)]
    · linarith [le_mul_of_one_le_right hq.le h_step_50652]
  rcases lt_or_ge r b with aux_sym_9763 | h_step_42392
  · have hqb : q = b := max_eq_left aux_sym_9763.le
    have h_step_27026 : β < b ^ 2 := by nlinarith [mul_lt_mul'' aux_sym_9763 aux_sym_9763 hr.le hr.le]
    have hs : v (weierstrassDef_33 W x y) = q ^ 2 * v (x - y) ^ 2 := by
      rw [aux_sym_8200, aux_eq_lem_3858 aux_sym_6589, map_pow, hxy, hu, hqb]
      · ring
      · rw [map_pow, hxy]
        linarith [mul_lt_mul_of_pos_left h_step_27026 (pow_pos ha 2)]
    obtain ⟨hA, hB⟩ := hi q hq hu0 hs ht
    rw [hpos, hpos, hA, hB, min_eq_left aux_sym_1386.le, max_eq_left hrq]
    exact ⟨rfl, rfl⟩
  · have hqr : q = r := max_eq_right h_step_42392
    have hs : v (weierstrassDef_33 W x y) ≤ q ^ 2 * v (x - y) ^ 2 := by
      rw [aux_sym_8200, hu, hqr, h_step_12771]
      refine aux_le_lem_9140 aux_sym_6589 ?_ (by linarith)
      have hb2 : b ^ 2 ≤ β := by nlinarith [mul_le_mul h_step_42392 h_step_42392 hb hr.le]
      rw [map_pow, hxy]
      linarith [mul_le_mul_of_nonneg_left hb2 (sq_nonneg a)]
    obtain ⟨hA, hB⟩ := hii q hq hu0 hs ht
    have h_step_46366 : ∀ R : W.toAffine.Point, v (R.xRep 0) ≤ q → aux_sym_9238 v W R = q := by
      intro R hR
      rw [hpos, max_eq_right ((min_le_left _ _).trans (hR.trans hqr.le)), hqr]
    exact ⟨h_step_46366 _ hA, h_step_46366 _ hB⟩

end AuxNs3019
