module

public import Proofs.AbelianHeights.CorollariesAbelianHeights466

@[expose] public section

namespace Corollaries

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : WeierstrassCurve K}

open Classical in
private lemma abelian_heights_eq_lem_1612 (P : W.toAffine.Point) :
    abelianHeightsDef_714 v W (-P) = abelianHeightsDef_714 v W P := by
  simp only [abelianHeightsDef_714, Affine.Point.xRep_neg]

private lemma abelian_heights_eq_lem_750 (hW : IsAbelianHeightsNeZeroPred68 v W) {P : W.toAffine.Point}
    (hP : 1 ≤ v (P.xRep 0)) : abelianHeightsDef_714 v W P = 1 := by
  have hr : √(v W.b₈) ≤ 1 := Real.sqrt_le_one.mpr hW.2.2.2.1.le
  rw [abelianHeightsDef_714, min_eq_right hP, max_eq_left hr]

open Classical in
private lemma abelian_heights_prop_lem_718 {P Q : W.toAffine.Point} (h : IsAbelianHeightsPropPred34 v W P Q) :
    IsAbelianHeightsPropPred34 v W Q P := by
  unfold IsAbelianHeightsPropPred34 at h ⊢
  rw [add_comm, ← neg_sub, abelian_heights_eq_lem_1612, min_comm, max_comm (abelianHeightsDef_714 v W Q), mul_comm]
  exact h

open Classical in
private lemma abelian_heights_le_lem_1050 (h_eq_hyp_2870 : AbelianHeightsStruct140) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v)
    (hW : IsAbelianHeightsNeZeroPred68 v W) {Q R : W.toAffine.Point} (hQ : 1 ≤ v (Q.xRep 0))
    (hR : abelianHeightsDef_714 v W (Q + R) = 1 ∨ abelianHeightsDef_714 v W (Q - R) = 1) : 1 ≤ v (R.xRep 0) := by
  by_contra! hlt
  have h_step_hyp_28838 := h_eq_hyp_2870 K v W core_arithmetic_eq_lem_15176 hW Q R hQ hlt
  have h_step_hyp_9322 := abelian_heights_eq_lem_750 hW hQ
  obtain ⟨-, -, -, h_eq_hyp_9462, h_step_hyp_57896⟩ := hW
  have hβ : 0 < v W.b₈ := v.pos h_step_hyp_57896
  have hr0 : 0 < √(v W.b₈) := Real.sqrt_pos.2 hβ
  have hr1 : √(v W.b₈) < 1 := (Real.sqrt_lt' one_pos).2 (by rwa [one_pow])
  have h_eq_hyp_2206 : √(v W.b₈) ^ 2 = v W.b₈ := Real.sq_sqrt hβ.le
  have hτ1 : abelianHeightsDef_714 v W R < 1 := max_lt ((min_le_left _ _).trans_lt hlt) hr1
  have h_eq_hyp_590 : √(v W.b₈) ≤ abelianHeightsDef_714 v W R := le_max_right _ _
  have h_le_hyp_8702 : 0 < abelianHeightsDef_714 v W R := hr0.trans_le h_eq_hyp_590
  unfold IsAbelianHeightsPropPred34 at h_step_hyp_28838
  rw [h_step_hyp_9322, one_mul, min_eq_right hτ1.le, max_eq_left hτ1.le, div_one] at h_step_hyp_28838
  have hmax : max (abelianHeightsDef_714 v W R) (v W.b₈ / abelianHeightsDef_714 v W R) < 1 :=
    max_lt hτ1 (by rw [div_lt_one h_le_hyp_8702]; nlinarith)
  have key : ∀ z ∈ ({abelianHeightsDef_714 v W (Q + R), abelianHeightsDef_714 v W (Q - R)} : Multiset ℝ),
      z < 1 := by
    rw [h_step_hyp_28838]
    intro z hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  rcases hR with h | h
  · exact (key _ (by simp)).ne h
  · exact (key _ (by simp)).ne h

theorem abs_le_lem_1846 : IsAbelianHeightsEqPred616 := by
  classical
  intro h_eq_hyp_2870 h_step_hyp_57572 hinner K _ v W core_arithmetic_eq_lem_15176 hW P Q s t hs ht
  subst hs ht
  change IsAbelianHeightsPropPred34 v W P Q
  rcases le_or_gt 1 (v (P.xRep 0)) with hP | hP <;>
    rcases le_or_gt 1 (v (Q.xRep 0)) with hQ | hQ
  · have hsum : 1 ≤ v ((P + Q).xRep 0) := by
      refine abelian_heights_le_lem_1050 h_eq_hyp_2870 core_arithmetic_eq_lem_15176 hW hQ (.inr ?_)
      rw [show Q - (P + Q) = -P by abel, abelian_heights_eq_lem_1612, abelian_heights_eq_lem_750 hW hP]
    have hdiff : 1 ≤ v ((P - Q).xRep 0) := by
      refine abelian_heights_le_lem_1050 h_eq_hyp_2870 core_arithmetic_eq_lem_15176 hW hQ (.inl ?_)
      rw [show Q + (P - Q) = P by abel, abelian_heights_eq_lem_750 hW hP]
    unfold IsAbelianHeightsPropPred34
    rw [abelian_heights_eq_lem_750 hW hP, abelian_heights_eq_lem_750 hW hQ, abelian_heights_eq_lem_750 hW hsum,
      abelian_heights_eq_lem_750 hW hdiff]
    simp [hW.2.2.2.1.le]
  · exact h_eq_hyp_2870 K v W core_arithmetic_eq_lem_15176 hW P Q hP hQ
  · exact abelian_heights_prop_lem_718 (h_eq_hyp_2870 K v W core_arithmetic_eq_lem_15176 hW Q P hQ hP)
  · rcases le_or_gt (v (Q.xRep 0)) √(v W.b₈) with h_eq_hyp_6570 | h_eq_hyp_6570
    · exact h_step_hyp_57572 K v W core_arithmetic_eq_lem_15176 hW P Q hP h_eq_hyp_6570
    rcases le_or_gt (v (P.xRep 0)) √(v W.b₈) with h_prod_le_hyp_18 | h_prod_le_hyp_18
    · exact abelian_heights_prop_lem_718 (h_step_hyp_57572 K v W core_arithmetic_eq_lem_15176 hW Q P hQ h_prod_le_hyp_18)
    rcases le_total (v (Q.xRep 0)) (v (P.xRep 0)) with h | h
    · exact hinner K v W core_arithmetic_eq_lem_15176 hW P Q h_eq_hyp_6570 h hP
    · exact abelian_heights_prop_lem_718 (hinner K v W core_arithmetic_eq_lem_15176 hW Q P h_prod_le_hyp_18 h hQ)

end Corollaries
