module
public import Proofs.ArtinGalois.MatrixLinearNs1396DiscrFinrankStruct

public section

namespace Arithmetic2.CurveReduction.MatrixLinearNs1396

open NumberField Module

namespace WittSubspaceNs750

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module K E]

private lemma witt_subspace_eq_zero_lem_2 (N : WittSubspaceNs750 K E) (w : InfinitePlace K) : N.toFun w 0 = 0 := by
  simpa using N.smul w 0 0

private lemma witt_subspace_eq_lem_28 (N : WittSubspaceNs750 K E) (w : InfinitePlace K) (s : E) :
    N.toFun w (-s) = N.toFun w s := by
  rw [← neg_one_smul K s, N.smul, InfinitePlace.coe_apply, AbsoluteValue.map_neg,
    AbsoluteValue.map_one, one_mul]

private lemma witt_subspace_le_lem_1188 (N : WittSubspaceNs750 K E) (w : InfinitePlace K) (s : E) :
    0 ≤ N.toFun w s := by
  have h := N.add_le w s (-s)
  rw [add_neg_cancel, witt_subspace_eq_zero_lem_2, witt_subspace_eq_lem_28] at h
  linarith

private lemma sum_le_of_inf_place_lem_8 (N : WittSubspaceNs750 K E) (w : InfinitePlace K) {α : Type*}
    (t : Finset α) (f : α → E) : N.toFun w (∑ i ∈ t, f i) ≤ ∑ i ∈ t, N.toFun w (f i) :=
  Finset.le_sum_of_subadditive (N.toFun w) (N.witt_subspace_eq_zero_lem_2 w).le (N.add_le w) t f

end WittSubspaceNs750

theorem submodule_sum_eq_lem_8 : SubmoduleStruct12 := by
  intro K _ _ E _ _ N ι _ b N' b' h_step_hyp_60558 lam δ C' C'' hN' hb' h_norm_lt_hyp_6 val_fld_4140 hC' hC'' h_sum_hyp_218 hδ hsize
    w s
  have hq : (Submodule.span K {b none}).mkQ s = ∑ a, b.repr s (some a) • b' a := by
    conv_lhs => rw [← b.sum_repr s]
    rw [map_sum, Fintype.sum_option, map_smul, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _), smul_zero,
      zero_add]
    simp only [map_smul, hb']
  have h_step_hyp_46074 : ∀ a, w (b.repr s (some a)) ≤ C' * N.toFun w s / h_step_hyp_60558 a := by
    intro a
    have h := b'.repr_sum_self (fun a => b.repr s (some a))
    rw [← hq] at h
    rw [← congrFun h a]
    exact (h_sum_hyp_218 a w _).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hN' w s) hC') (h_norm_lt_hyp_6 a).le)
  refine ⟨?_, h_step_hyp_46074⟩
  have hc : b.repr s none • b none = s - ∑ a, b.repr s (some a) • b (some a) := by
    rw [eq_sub_iff_add_eq, ← Fintype.sum_option (fun o => b.repr s o • b o), b.sum_repr]
  have h_abs_hyp_36 : ∀ a, N.toFun w (b.repr s (some a) • b (some a)) ≤ C' * C'' * N.toFun w s := by
    intro a
    rw [N.smul]
    calc w (b.repr s (some a)) * N.toFun w (b (some a))
        ≤ C' * N.toFun w s / h_step_hyp_60558 a * (C'' * h_step_hyp_60558 a) :=
          mul_le_mul (h_step_hyp_46074 a) (hsize a w) (N.witt_subspace_le_lem_1188 w _)
            (div_nonneg (mul_nonneg hC' (N.witt_subspace_le_lem_1188 w s)) (h_norm_lt_hyp_6 a).le)
      _ = C' * C'' * N.toFun w s := by field_simp [(h_norm_lt_hyp_6 a).ne']
  have h_eq_hyp_322 : w (b.repr s none) * N.toFun w (b none) ≤
      (1 + Fintype.card ι * C' * C'') * N.toFun w s := by
    rw [← N.smul, hc, sub_eq_add_neg]
    calc N.toFun w (s + -∑ a, b.repr s (some a) • b (some a))
        ≤ N.toFun w s + ∑ a, N.toFun w (b.repr s (some a) • b (some a)) := by
          refine (N.add_le w _ _).trans ?_
          gcongr
          rw [N.witt_subspace_eq_lem_28]
          exact N.sum_le_of_inf_place_lem_8 w _ _
      _ ≤ N.toFun w s + ∑ _a : ι, C' * C'' * N.toFun w s := by
          gcongr with a
          exact h_abs_hyp_36 a
      _ = (1 + Fintype.card ι * C' * C'') * N.toFun w s := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have polynomial_rings_eq_lem_496 := N.witt_subspace_le_lem_1188 w (b none)
  have h_lt_hyp_178 : 0 < δ := by
    by_contra h
    have : δ * N.toFun w (b none) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) polynomial_rings_eq_lem_496
    linarith [hδ w]
  rw [le_div_iff₀ val_fld_4140]
  calc w (b.repr s none) * lam ≤ w (b.repr s none) * (δ * N.toFun w (b none)) :=
        mul_le_mul_of_nonneg_left (hδ w) (by positivity)
    _ = δ * (w (b.repr s none) * N.toFun w (b none)) := by ring
    _ ≤ δ * ((1 + Fintype.card ι * C' * C'') * N.toFun w s) :=
        mul_le_mul_of_nonneg_left h_eq_hyp_322 h_lt_hyp_178.le
    _ = δ * (1 + Fintype.card ι * C' * C'') * N.toFun w s := by ring

end Arithmetic2.CurveReduction.MatrixLinearNs1396
