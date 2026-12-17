module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace51

public section

namespace aux_sym_5167.aux_sym_3096.AuxNs3460

open NumberField Module

namespace AuxNs4416

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module K E]

private lemma aux_eq_zero_lem_6 (N : AuxNs4416 K E) (w : InfinitePlace K) : N.toFun w 0 = 0 := by
  simpa using N.smul w 0 0

private lemma aux_eq_lem_158 (N : AuxNs4416 K E) (w : InfinitePlace K) (s : E) :
    N.toFun w (-s) = N.toFun w s := by
  rw [← neg_one_smul K s, N.smul, InfinitePlace.coe_apply, AbsoluteValue.map_neg,
    AbsoluteValue.map_one, one_mul]

private lemma aux_sym_9725 (N : AuxNs4416 K E) (w : InfinitePlace K) (s : E) :
    0 ≤ N.toFun w s := by
  have h := N.add_le w s (-s)
  rw [add_neg_cancel, aux_eq_zero_lem_6, aux_eq_lem_158] at h
  linarith

private lemma sum_le_of_place_finset_lem_12 (N : AuxNs4416 K E) (w : InfinitePlace K) {α : Type*}
    (t : Finset α) (f : α → E) : N.toFun w (∑ i ∈ t, f i) ≤ ∑ i ∈ t, N.toFun w (f i) :=
  Finset.le_sum_of_subadditive (N.toFun w) (N.aux_eq_zero_lem_6 w).le (N.add_le w) t f

end AuxNs4416

theorem aux_lem_22889 : numberFieldSubmoduleCardDef := by
  intro K _ _ E _ _ N ι _ b N' b' h_step_53604 lam δ C' C'' hN' hb' h_step_4369 aux_sym_6910 hC' hC'' h_step_35907 hδ hsize
    w s
  have hq : (Submodule.span K {b none}).mkQ s = ∑ a, b.repr s (some a) • b' a := by
    conv_lhs => rw [← b.sum_repr s]
    rw [map_sum, Fintype.sum_option, map_smul, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _), smul_zero,
      zero_add]
    simp only [map_smul, hb']
  have h_step_40667 : ∀ a, w (b.repr s (some a)) ≤ C' * N.toFun w s / h_step_53604 a := by
    intro a
    have h := b'.repr_sum_self (fun a => b.repr s (some a))
    rw [← hq] at h
    rw [← congrFun h a]
    exact (h_step_35907 a w _).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hN' w s) hC') (h_step_4369 a).le)
  refine ⟨?_, h_step_40667⟩
  have hc : b.repr s none • b none = s - ∑ a, b.repr s (some a) • b (some a) := by
    rw [eq_sub_iff_add_eq, ← Fintype.sum_option (fun o => b.repr s o • b o), b.sum_repr]
  have h_step_12338 : ∀ a, N.toFun w (b.repr s (some a) • b (some a)) ≤ C' * C'' * N.toFun w s := by
    intro a
    rw [N.smul]
    calc w (b.repr s (some a)) * N.toFun w (b (some a))
        ≤ C' * N.toFun w s / h_step_53604 a * (C'' * h_step_53604 a) :=
          mul_le_mul (h_step_40667 a) (hsize a w) (N.aux_sym_9725 w _)
            (div_nonneg (mul_nonneg hC' (N.aux_sym_9725 w s)) (h_step_4369 a).le)
      _ = C' * C'' * N.toFun w s := by field_simp [(h_step_4369 a).ne']
  have h_step_2030 : w (b.repr s none) * N.toFun w (b none) ≤
      (1 + Fintype.card ι * C' * C'') * N.toFun w s := by
    rw [← N.smul, hc, sub_eq_add_neg]
    calc N.toFun w (s + -∑ a, b.repr s (some a) • b (some a))
        ≤ N.toFun w s + ∑ a, N.toFun w (b.repr s (some a) • b (some a)) := by
          refine (N.add_le w _ _).trans ?_
          gcongr
          rw [N.aux_eq_lem_158]
          exact N.sum_le_of_place_finset_lem_12 w _ _
      _ ≤ N.toFun w s + ∑ _a : ι, C' * C'' * N.toFun w s := by
          gcongr with a
          exact h_step_12338 a
      _ = (1 + Fintype.card ι * C' * C'') * N.toFun w s := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have aux_sym_989 := N.aux_sym_9725 w (b none)
  have h_step_4630 : 0 < δ := by
    by_contra h
    have : δ * N.toFun w (b none) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) aux_sym_989
    linarith [hδ w]
  rw [le_div_iff₀ aux_sym_6910]
  calc w (b.repr s none) * lam ≤ w (b.repr s none) * (δ * N.toFun w (b none)) :=
        mul_le_mul_of_nonneg_left (hδ w) (by positivity)
    _ = δ * (w (b.repr s none) * N.toFun w (b none)) := by ring
    _ ≤ δ * ((1 + Fintype.card ι * C' * C'') * N.toFun w s) :=
        mul_le_mul_of_nonneg_left h_step_2030 h_step_4630.le
    _ = δ * (1 + Fintype.card ι * C' * C'') * N.toFun w s := by ring

end aux_sym_5167.aux_sym_3096.AuxNs3460
