module

public import Proofs.Weierstrass.WeierstrassNumberFieldAlgHom

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma aux_lt_lem_215 (aux_sym_6589 : IsNonarchimedean v) {x y : K} {c : ℝ} (hx : v x < c)
    (hy : v y < c) : v (x + y) < c :=
  (aux_sym_6589 x y).trans_lt (max_lt hx hy)

private lemma aux_eq_lem_169 (aux_sym_6589 : IsNonarchimedean v) {x y : K} (h : v y < v x) :
    v (x + y) = v x :=
  aux_sym_6589.add_eq_left_of_lt (fun z ↦ v.map_neg z) h

private lemma aux_le_lem_8858 (aux_sym_6589 : IsNonarchimedean v) (x y : K) : v (x - y) ≤ max (v x) (v y) := by
  simpa [sub_eq_add_neg] using aux_sym_6589 x (-y)

private lemma aux_eq_lem_3134 (aux_sym_6589 : IsNonarchimedean v) {x y : K} (h : v x ≠ v y) :
    v (x - y) = max (v x) (v y) := by
  rw [sub_eq_add_neg, aux_sym_6589.add_eq_max_of_ne (fun z ↦ v.map_neg z) (by rwa [v.map_neg]),
    v.map_neg]

theorem aux_lem_30399 : auxDef_7331 := by
  classical
  intro h_step_25701 K _ v W aux_sym_6589 ⟨hb₂, h_step_11590, h_step_44475, h_step_54017, h_step_51235⟩ P Q aux_sym_9763 hba aux_sym_4153
  have aux_sym_8036 (R : W.toAffine.Point) (hR : v (R.xRep 0) < 1) : R ≠ 0 := by
    rintro rfl
    simp [Affine.Point.xRep_zero] at hR
  obtain ⟨-, -, hroots, aux_sym_6647, -⟩ :=
    h_step_25701 K v W aux_sym_6589 P Q (aux_sym_8036 P aux_sym_4153) (aux_sym_8036 Q (hba.trans_lt aux_sym_4153)) _ _ _ _ _ rfl rfl rfl rfl rfl
  set A := v ((P + Q).xRep 0)
  set B := v ((P - Q).xRep 0)
  set β := v W.b₈
  set r := √β with h_step_19755
  set x := P.xRep 0
  set y := Q.xRep 0
  set a := v x
  set b := v y
  set s := v (weierstrassDef_33 W x y)
  set t := v (weierstrassDef_32 W x y)
  set u := v (x - y) ^ 2 with h_step_37092
  set c : ℝ → ℝ := fun z ↦ max (min z 1) r with hc
  have hpos (R : W.toAffine.Point) : aux_sym_9238 v W R = c (v (R.xRep 0)) := rfl
  have hβ : 0 < β := v.pos h_step_51235
  have hr : 0 < r := Real.sqrt_pos.2 hβ
  have hr1 : r < 1 := by rw [h_step_19755, Real.sqrt_lt' one_pos, one_pow]; exact h_step_54017
  have h_step_12771 : r ^ 2 = β := Real.sq_sqrt hβ.le
  have aux_sym_989 : 0 < b := hr.trans aux_sym_9763
  have ha0 : 0 < a := aux_sym_989.trans_le hba
  have h_step_6154 : 0 < a * b := mul_pos ha0 aux_sym_989
  have h_step_13048 : β < b := by nlinarith
  have h_step_27026 : β < b ^ 2 := by nlinarith
  have h_step_33488 : β < a * b := h_step_27026.trans_le (by nlinarith)
  have h_step_45814 : a * b < 1 := by nlinarith
  have hxy : v (x * y) = a * b := v.map_mul x y
  have hsum : v (x + y) ≤ a := (aux_sym_6589 x y).trans (max_le le_rfl hba)
  have htwo : v 2 ≤ 1 := by simpa [one_add_one_eq_two] using aux_sym_6589 1 1
  have ht : t = a * b := by
    have h : weierstrassDef_32 W x y =
        W.b₂ * (x * y) + (2 * (x + y) * (x * y) + W.b₄ * (x + y) + W.b₆) := by
      unfold weierstrassDef_32
      ring
    have hlead : v (W.b₂ * (x * y)) = a * b := by rw [v.map_mul, hb₂, one_mul, hxy]
    change v (weierstrassDef_32 W x y) = a * b
    rw [h, aux_eq_lem_169 aux_sym_6589, hlead]
    rw [hlead]
    refine aux_lt_lem_215 aux_sym_6589 (aux_lt_lem_215 aux_sym_6589 ?_ ?_) (h_step_44475.trans_lt h_step_33488)
    · have h2 := mul_le_mul htwo hsum (v.nonneg _) zero_le_one
      rw [v.map_mul, v.map_mul, hxy]
      nlinarith
    · rw [v.map_mul]
      nlinarith [mul_le_mul h_step_11590 hsum (v.nonneg _) hβ.le]
  have h_step_1963 : v (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) = β := by
    rw [add_comm, aux_eq_lem_169 aux_sym_6589]
    refine aux_lt_lem_215 aux_sym_6589 ?_ ?_
    · rw [v.map_mul, hxy]
      nlinarith [mul_le_mul_of_nonneg_right h_step_11590 h_step_6154.le]
    · rw [v.map_mul]
      nlinarith [mul_le_mul h_step_44475 hsum (v.nonneg _) hβ.le]
  have aux_sym_8200 : weierstrassDef_33 W x y = (x * y) ^ 2 - (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) := by
    unfold weierstrassDef_33
    ring
  have hsq : v ((x * y) ^ 2) = (a * b) ^ 2 := by rw [map_pow, hxy]
  have hsle : s ≤ max ((a * b) ^ 2) β := by
    have h := aux_le_lem_8858 aux_sym_6589 ((x * y) ^ 2) (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈)
    rwa [hsq, h_step_1963, ← aux_sym_8200] at h
  have hs0 : 0 ≤ s := v.nonneg _
  set M := max (a * b) (β / (a * b)) with hM
  have hrM : r ≤ M := by
    rcases le_or_gt r (a * b) with h | h
    · exact le_max_of_le_left h
    · refine le_max_of_le_right ?_
      rw [le_div_iff₀ h_step_6154]
      nlinarith
  have hM1 : M < 1 := max_lt h_step_45814 ((div_lt_one h_step_6154).2 h_step_33488)
  have hst : c (s / t) = M := by
    rw [ht]
    by_cases aux_sym_8036 : (a * b) ^ 2 = β
    · have h_step_16196 : a * b = r := (pow_left_inj₀ h_step_6154.le hr.le two_ne_zero).1 (aux_sym_8036.trans h_step_12771.symm)
      have hMr : M = r := by rw [hM, ← aux_sym_8036, h_step_16196, sq, mul_div_cancel_right₀ _ hr.ne', max_self]
      have hsr : s / (a * b) ≤ r := by
        rw [div_le_iff₀ h_step_6154, h_step_16196, ← sq, h_step_12771]
        simpa [← aux_sym_8036] using hsle
      rw [hMr, hc]
      exact max_eq_right ((min_le_left _ _).trans hsr)
    · have hseq : s = max ((a * b) ^ 2) β := by
        simp only [s, aux_sym_8200]
        rw [aux_eq_lem_3134 aux_sym_6589 (by rwa [hsq, h_step_1963]), hsq, h_step_1963]
      rw [hseq, ← max_div_div_right h_step_6154.le, sq, mul_self_div_self, hc]
      simp only
      rw [min_eq_left hM1.le, max_eq_left hrM]
  have h_step_4318 : ∃ X, c X = b / a ∧
      ({A, B} : Multiset ℝ) = {X, s / t} := by
    rcases hba.lt_or_eq with hlt | heq
    · have hu : u = a ^ 2 := by
        rw [h_step_37092, sub_eq_add_neg, aux_eq_lem_169 aux_sym_6589 (by rwa [v.map_neg])]
      have aux_sym_8090 : s < b ^ 2 := hsle.trans_lt (max_lt (by
        rw [mul_pow]
        exact mul_lt_of_lt_one_left (pow_pos aux_sym_989 2) (pow_lt_one₀ ha0.le aux_sym_4153 two_ne_zero)) h_step_27026)
      refine ⟨t / u, ?_, hroots (by rw [hu]; positivity) ?_⟩
      · have h_step_37254 : b / a < 1 := (div_lt_one ha0).2 hlt
        have h_step_26421 : t / u = b / a := by
          rw [ht, hu, sq, mul_div_mul_left _ _ ha0.ne']
        rw [h_step_26421, hc]
        simp only
        rw [min_eq_left h_step_37254.le, max_eq_left (aux_sym_9763.le.trans (le_div_self aux_sym_989.le ha0 aux_sym_4153.le))]
      · rw [hu, ht]
        exact (mul_lt_mul_of_pos_right aux_sym_8090 (pow_pos ha0 2)).trans_eq (by ring)
    · have hab : b / a = 1 := by rw [heq, div_self ha0.ne']
      have hc1 (X : ℝ) (hX : 1 ≤ X) : c X = b / a := by
        rw [hab, hc]
        simp only
        rw [min_eq_right hX, max_eq_left hr1.le]
      have hua : u ≤ a ^ 2 := by
        rw [h_step_37092]
        exact pow_le_pow_left₀ (v.nonneg _) ((aux_le_lem_8858 aux_sym_6589 x y).trans (max_le le_rfl hba)) 2
      rcases (sq_nonneg (v (x - y))).lt_or_eq with hu0 | hu0
      · have hsa : s < a ^ 2 := hsle.trans_lt (max_lt (by
          rw [mul_pow]
          exact mul_lt_of_lt_one_right (pow_pos ha0 2) (pow_lt_one₀ aux_sym_989.le (hba.trans_lt aux_sym_4153)
            two_ne_zero)) (heq ▸ h_step_27026))
        refine ⟨t / u, hc1 _ ?_, hroots hu0 ?_⟩
        · rw [one_le_div hu0, ht, heq, ← sq]
          exact hua
        · calc s * u ≤ s * a ^ 2 := mul_le_mul_of_nonneg_left hua hs0
            _ < a ^ 2 * a ^ 2 := mul_lt_mul_of_pos_right hsa (pow_pos ha0 2)
            _ = t ^ 2 := by rw [ht, heq]; ring
      · exact ⟨1, hc1 1 le_rfl, aux_sym_6647 hu0.symm (ht ▸ h_step_6154)⟩
  obtain ⟨X, hX, hAB⟩ := h_step_4318
  have h_step_43369 : aux_sym_9238 v W P = a := by
    rw [hpos, hc]
    simp only
    rw [min_eq_left aux_sym_4153.le, max_eq_left (aux_sym_9763.trans_le hba).le]
  have h_step_35045 : aux_sym_9238 v W Q = b := by
    rw [hpos, hc]
    simp only
    rw [min_eq_left (hba.trans_lt aux_sym_4153).le, max_eq_left aux_sym_9763.le]
  rw [weierstrassMultisetDef_3, h_step_43369, h_step_35045, min_eq_right hba, max_eq_left hba, hpos (P + Q), hpos (P - Q)]
  simpa [hX, hst] using congrArg (Multiset.map c) hAB

end AuxNs3019
