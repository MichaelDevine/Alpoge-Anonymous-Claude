module

public import Proofs.Weierstrass.WeierstrassNumberFieldAlgHom

public section

namespace AuxNs3019

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma aux_le_lem_8303 (aux_sym_6589 : IsNonarchimedean v) (x y : K) :
    v (x - y) ≤ max (v x) (v y) := by
  simpa [sub_eq_add_neg] using aux_sym_6589 x (-y)

private lemma le_of_weierstrass_lem_9 (aux_sym_6589 : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hW : weierstrassDef_52 v W) {x y : K} (hx : v x < 1) (hy : v y ≤ √(v W.b₈)) :
    v (weierstrassDef_33 W x y) = v W.b₈ ∧ v (weierstrassDef_32 W x y) ≤ max (v x * v y) (v W.b₈) := by
  obtain ⟨hb₂, h_step_11590, h_step_44475, h_step_29858, h_step_54017⟩ := hW
  have hβ : 0 < v W.b₈ := v.pos h_step_54017
  have hr0 : 0 < √(v W.b₈) := Real.sqrt_pos.2 hβ
  have hr : √(v W.b₈) ^ 2 = v W.b₈ := Real.sq_sqrt hβ.le
  have hr1 : √(v W.b₈) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h_step_29858
  have ha := v.nonneg x
  have hb := v.nonneg y
  have hs1 : v (x + y) < 1 := (aux_sym_6589 x y).trans_lt (max_lt hx (hy.trans_lt hr1))
  have hs0 := v.nonneg (x + y)
  have h2 : v 2 ≤ 1 := by simpa [one_add_one_eq_two] using aux_sym_6589 1 1
  have hab : v x * v y < √(v W.b₈) := by nlinarith
  have h_step_6154 := mul_nonneg ha hb
  have h_step_45814 : v x * v y < 1 := hab.trans hr1
  have h_step_12352 : v ((x * y) ^ 2 - W.b₄ * (x * y) - W.b₆ * (x + y)) < v (-W.b₈) := by
    rw [v.map_neg]
    refine (aux_le_lem_8303 aux_sym_6589 _ _).trans_lt
      (max_lt ((aux_le_lem_8303 aux_sym_6589 _ _).trans_lt (max_lt ?_ ?_)) ?_)
    · simp only [map_pow, map_mul]
      nlinarith [mul_self_lt_mul_self h_step_6154 hab]
    · simp only [map_mul]
      nlinarith [v.nonneg W.b₄]
    · simp only [map_mul]
      nlinarith [v.nonneg W.b₆]
  refine ⟨?_, ?_⟩
  · have h := aux_sym_6589.add_eq_right_of_lt (fun z ↦ v.map_neg z) h_step_12352
    rwa [v.map_neg, ← sub_eq_add_neg] at h
  · rw [weierstrassDef_32]
    refine (aux_sym_6589 _ _).trans (max_le ((aux_sym_6589 _ _).trans (max_le ((aux_sym_6589 _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · simp only [map_mul]
      have h2s := mul_le_mul h2 hs1.le hs0 zero_le_one
      exact le_max_of_le_left (by nlinarith [v.nonneg (2 : K)])
    · simp only [map_mul, hb₂, one_mul]
      exact le_max_left _ _
    · simp only [map_mul]
      exact le_max_of_le_right (by nlinarith [v.nonneg W.b₄])
    · exact le_max_of_le_right h_step_44475

theorem aux_lem_20313 : auxDef_3297 := by
  unfold auxDef_3297 weierstrassDef_19
  intro h_step_25701 K _ v W aux_sym_6589 hW P Q hP hQ
  obtain ⟨hs, ht⟩ := le_of_weierstrass_lem_9 aux_sym_6589 hW hP hQ
  have hβ : 0 < v W.b₈ := v.pos hW.2.2.2.2
  have h_step_10953 : v W.b₈ < 1 := hW.2.2.2.1
  set r := √(v W.b₈) with h_step_7004
  have hr0 : 0 < r := Real.sqrt_pos.2 hβ
  have hr : r ^ 2 = v W.b₈ := Real.sq_sqrt hβ.le
  have hr1 : r < 1 := by rw [h_step_7004, Real.sqrt_lt' one_pos]; simpa using h_step_10953
  have aux_sym_8036 (R : W.toAffine.Point) (hR : v (R.xRep 0) < 1) : R ≠ 0 := by
    rintro rfl
    simp [Affine.Point.xRep_zero] at hR
  obtain ⟨h_eq, -, -, -, h_one⟩ :=
    h_step_25701 K v W aux_sym_6589 P Q (aux_sym_8036 P hP) (aux_sym_8036 Q (hQ.trans_lt hr1)) _ _ _ _ _ rfl rfl rfl rfl rfl
  have h_step_35045 : aux_sym_9238 v W Q = r := by
    rw [aux_sym_9238, min_eq_left (hQ.trans hr1.le)]
    exact max_eq_right hQ
  set a := v (P.xRep 0)
  have hb := v.nonneg (Q.xRep 0)
  rw [weierstrassMultisetDef_3, h_step_35045]
  rcases le_or_gt a r with aux_sym_9696 | aux_sym_9696
  · have hu : v (P.xRep 0 - Q.xRep 0) ^ 2 ≤ v W.b₈ := by
      rw [← hr]
      exact pow_le_pow_left₀ (v.nonneg _) ((aux_le_lem_8303 aux_sym_6589 _ _).trans (max_le aux_sym_9696 hQ)) 2
    have hab : a * v (Q.xRep 0) ≤ v W.b₈ := by nlinarith [v.nonneg (P.xRep 0)]
    obtain ⟨h1, h2⟩ := h_one (by rw [hs]; exact hβ) (by rw [hs]; exact ht.trans (max_le hab le_rfl))
      (by rw [hs]; exact hu)
    have hpos (R : W.toAffine.Point) (hR : 1 ≤ v (R.xRep 0)) : aux_sym_9238 v W R = 1 := by
      rw [aux_sym_9238, min_eq_right hR]
      exact max_eq_left hr1.le
    have h_step_43369 : aux_sym_9238 v W P = r := by
      rw [aux_sym_9238, min_eq_left hP.le]
      exact max_eq_right aux_sym_9696
    have h_step_12771 : r * r = v W.b₈ := by rw [← sq, hr]
    rw [h_step_43369, hpos _ h1, hpos _ h2, min_self, max_self, div_self hr0.ne', h_step_12771,
      div_self hβ.ne', max_eq_right h_step_10953.le]
  · have ha0 : 0 < a := hr0.trans aux_sym_9696
    have hdiff : v (P.xRep 0 - Q.xRep 0) = a := by
      rw [sub_eq_add_neg]
      exact aux_sym_6589.add_eq_left_of_lt (fun z ↦ v.map_neg z) (by rw [v.map_neg]; exact hQ.trans_lt aux_sym_9696)
    have hra : r / a < 1 := (div_lt_one ha0).2 aux_sym_9696
    have hle : a * r ≤ r / a := by
      rw [le_div_iff₀ ha0]
      have aux_sym_9233 : a * a < 1 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_right aux_sym_9233 hr0]
    have hsum : v (weierstrassDef_32 W (P.xRep 0) (Q.xRep 0)) ≤ a * r :=
      ht.trans (max_le (by nlinarith) (by nlinarith))
    have h_step_24470 : r / a * a ^ 2 = a * r := by
      rw [div_mul_eq_mul_div, div_eq_iff ha0.ne']
      ring
    obtain ⟨h1, h2⟩ := h_eq (r / a) (div_pos hr0 ha0) (by rw [hdiff]; positivity)
      (by rw [hs, hdiff, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 ha0.ne'), hr])
      (by rw [hdiff, h_step_24470]; exact hsum)
    have hpos (R : W.toAffine.Point) (hR : v (R.xRep 0) = r / a) : aux_sym_9238 v W R = r / a := by
      rw [aux_sym_9238, hR, min_eq_left hra.le]
      exact max_eq_left (le_div_self hr0.le ha0 hP.le)
    have h_step_43369 : aux_sym_9238 v W P = a := by
      rw [aux_sym_9238, min_eq_left hP.le]
      exact max_eq_left aux_sym_9696.le
    have h_step_27309 : v W.b₈ / (a * r) = r / a := by
      rw [← hr, div_eq_div_iff (by positivity) ha0.ne']
      ring
    rw [h_step_43369, hpos _ h1, hpos _ h2, min_eq_right aux_sym_9696.le, max_eq_left aux_sym_9696.le, h_step_27309,
      max_eq_right hle]

end AuxNs3019
