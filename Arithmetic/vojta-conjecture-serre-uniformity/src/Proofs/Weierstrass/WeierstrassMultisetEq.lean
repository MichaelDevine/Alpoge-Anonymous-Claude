module

public import Proofs.Weierstrass.WeierstrassNumberFieldAlgHom

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : WeierstrassCurve K}

open Classical in
private lemma aux_eq_lem_8187 (P : W.toAffine.Point) :
    aux_sym_9238 v W (-P) = aux_sym_9238 v W P := by
  simp only [aux_sym_9238, Affine.Point.xRep_neg]

private lemma aux_eq_lem_3914 (hW : weierstrassDef_52 v W) {P : W.toAffine.Point}
    (hP : 1 ≤ v (P.xRep 0)) : aux_sym_9238 v W P = 1 := by
  have hr : √(v W.b₈) ≤ 1 := Real.sqrt_le_one.mpr hW.2.2.2.1.le
  rw [aux_sym_9238, min_eq_right hP, max_eq_left hr]

open Classical in
private lemma aux_lem_32382 {P Q : W.toAffine.Point} (h : weierstrassMultisetDef_3 v W P Q) :
    weierstrassMultisetDef_3 v W Q P := by
  unfold weierstrassMultisetDef_3 at h ⊢
  rw [add_comm, ← neg_sub, aux_eq_lem_8187, min_comm, max_comm (aux_sym_9238 v W Q), mul_comm]
  exact h

open Classical in
private lemma aux_le_lem_9460 (h_step_16529 : weierstrassDef_30) (aux_sym_6589 : IsNonarchimedean v)
    (hW : weierstrassDef_52 v W) {Q R : W.toAffine.Point} (hQ : 1 ≤ v (Q.xRep 0))
    (hR : aux_sym_9238 v W (Q + R) = 1 ∨ aux_sym_9238 v W (Q - R) = 1) : 1 ≤ v (R.xRep 0) := by
  by_contra! hlt
  have h_step_25479 := h_step_16529 K v W aux_sym_6589 hW Q R hQ hlt
  have h_step_8187 := aux_eq_lem_3914 hW hQ
  obtain ⟨-, -, -, h_step_54017, h_step_51235⟩ := hW
  have hβ : 0 < v W.b₈ := v.pos h_step_51235
  have hr0 : 0 < √(v W.b₈) := Real.sqrt_pos.2 hβ
  have hr1 : √(v W.b₈) < 1 := (Real.sqrt_lt' one_pos).2 (by rwa [one_pow])
  have h_step_12771 : √(v W.b₈) ^ 2 = v W.b₈ := Real.sq_sqrt hβ.le
  have hτ1 : aux_sym_9238 v W R < 1 := max_lt ((min_le_left _ _).trans_lt hlt) hr1
  have h_step_3618 : √(v W.b₈) ≤ aux_sym_9238 v W R := le_max_right _ _
  have h_step_31128 : 0 < aux_sym_9238 v W R := hr0.trans_le h_step_3618
  unfold weierstrassMultisetDef_3 at h_step_25479
  rw [h_step_8187, one_mul, min_eq_right hτ1.le, max_eq_left hτ1.le, div_one] at h_step_25479
  have hmax : max (aux_sym_9238 v W R) (v W.b₈ / aux_sym_9238 v W R) < 1 :=
    max_lt hτ1 (by rw [div_lt_one h_step_31128]; nlinarith)
  have key : ∀ z ∈ ({aux_sym_9238 v W (Q + R), aux_sym_9238 v W (Q - R)} : Multiset ℝ),
      z < 1 := by
    rw [h_step_25479]
    intro z hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  rcases hR with h | h
  · exact (key _ (by simp)).ne h
  · exact (key _ (by simp)).ne h

theorem aux_lem_25263 : auxDef_7245 := by
  classical
  intro h_step_16529 h_step_50948 hinner K _ v W aux_sym_6589 hW P Q s t hs ht
  subst hs ht
  change weierstrassMultisetDef_3 v W P Q
  rcases le_or_gt 1 (v (P.xRep 0)) with hP | hP <;>
    rcases le_or_gt 1 (v (Q.xRep 0)) with hQ | hQ
  · have hsum : 1 ≤ v ((P + Q).xRep 0) := by
      refine aux_le_lem_9460 h_step_16529 aux_sym_6589 hW hQ (.inr ?_)
      rw [show Q - (P + Q) = -P by abel, aux_eq_lem_8187, aux_eq_lem_3914 hW hP]
    have hdiff : 1 ≤ v ((P - Q).xRep 0) := by
      refine aux_le_lem_9460 h_step_16529 aux_sym_6589 hW hQ (.inl ?_)
      rw [show Q + (P - Q) = P by abel, aux_eq_lem_3914 hW hP]
    unfold weierstrassMultisetDef_3
    rw [aux_eq_lem_3914 hW hP, aux_eq_lem_3914 hW hQ, aux_eq_lem_3914 hW hsum,
      aux_eq_lem_3914 hW hdiff]
    simp [hW.2.2.2.1.le]
  · exact h_step_16529 K v W aux_sym_6589 hW P Q hP hQ
  · exact aux_lem_32382 (h_step_16529 K v W aux_sym_6589 hW Q P hQ hP)
  · rcases le_or_gt (v (Q.xRep 0)) √(v W.b₈) with h_step_37700 | h_step_37700
    · exact h_step_50948 K v W aux_sym_6589 hW P Q hP h_step_37700
    rcases le_or_gt (v (P.xRep 0)) √(v W.b₈) with h_step_50477 | h_step_50477
    · exact aux_lem_32382 (h_step_50948 K v W aux_sym_6589 hW Q P hQ h_step_50477)
    rcases le_total (v (Q.xRep 0)) (v (P.xRep 0)) with h | h
    · exact hinner K v W aux_sym_6589 hW P Q h_step_37700 h hP
    · exact aux_lem_32382 (hinner K v W aux_sym_6589 hW Q P h_step_50477 h hQ)

end AuxNs3019
