module
public import Proofs.MatrixLinear.MatrixLinearNs2836MatrixLinearNs2320
public import Proofs.MatrixLinear.MatrixLinearNs2320SumLt104

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open Matrix Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs2320

public theorem matrix_linear_eq_lem_12018 : MatrixLinearNs2320 := by
  intro F τ _ _ _ k B hB det_exists_lem_30
  classical
  haveI : Fintype τ := Fintype.ofFinite τ
  letI : LinearOrder τ := LinearOrder.lift' (Finite.equivFin τ) (Finite.equivFin τ).injective
  haveI : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  haveI : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  obtain ⟨A, h_step_hyp_146, h_step_hyp_4738⟩ : ∃ A ∈ Submodule.span F (Set.range B),
      ∀ A' ∈ Submodule.span F (Set.range B), A'.rank ≤ A.rank := by
    obtain ⟨A, hA, hr⟩ := Nat.findGreatest_spec (P := fun r => ∃ A ∈ Submodule.span F (Set.range B),
      A.rank = r) (Nat.zero_le k) ⟨0, zero_mem _, Matrix.rank_zero⟩
    refine ⟨A, hA, fun A' hA' => ?_⟩
    rw [hr]
    exact Nat.le_findGreatest (A'.rank_le_width) ⟨A', hA', rfl⟩
  obtain ⟨P, Q, hPQ, a, h_step_hyp_15192⟩ := matrix_linear_eq_of_matrix_lem_716 (matrix_linear_prop_of_submodule_matrix_lem_18 hB h_step_hyp_146)
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  have h_step_hyp_30878 : Qᵀ * Pᵀ = 1 := by rw [← transpose_mul, hPQ, transpose_one]
  let B' : τ → Matrix (Fin k) (Fin k) F := fun t => Pᵀ * B t * P
  have hB' : ∀ t, (B' t).IsSymm := fun t => by
    unfold Matrix.IsSymm
    simp only [B', transpose_mul, transpose_transpose, (hB t).eq, Matrix.mul_assoc]
  have h_step_hyp_48420 : ∀ x, (∀ t, B' t *ᵥ x = 0) → x = 0 := by
    intro x hx
    have h1 : P *ᵥ x = 0 := det_exists_lem_30 _ fun t => by
      have := congrArg (Qᵀ *ᵥ ·) (hx t)
      simpa [B', mulVec_mulVec, ← Matrix.mul_assoc, h_step_hyp_30878] using this
    rw [show x = Q *ᵥ (P *ᵥ x) by rw [mulVec_mulVec, hQP, one_mulVec], h1, mulVec_zero]
  have hdiag : diagonal a ∈ Submodule.span F (Set.range B') := by
    rw [← h_step_hyp_15192]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h_step_hyp_146
    rw [← hc]
    refine (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨c, ?_⟩
    simp only [B', Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  have h_step_hyp_58096 : IsUnit P.det := by
    have := congrArg det hPQ
    rw [det_mul, det_one] at this
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one this)
  have h_det_hyp_60 : IsUnit Pᵀ.det := by rwa [det_transpose]
  have hr : ∀ X : Matrix (Fin k) (Fin k) F, (Pᵀ * X * P).rank = X.rank := fun X => by
    rw [rank_mul_eq_left_of_isUnit_det P _ h_step_hyp_58096, rank_mul_eq_right_of_isUnit_det Pᵀ X h_det_hyp_60]
  have hrank : ∀ t (s : F), (diagonal a + s • B' t).rank ≤ (diagonal a).rank := by
    intro t s
    have e : diagonal a + s • B' t = Pᵀ * (A + s • B t) * P := by
      rw [← h_step_hyp_15192]
      simp only [B', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [e, ← h_step_hyp_15192, hr, hr]
    exact h_step_hyp_4738 _ (add_mem h_step_hyp_146 (Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)))
  have IsConvexMeasureExistsPred82 : ∀ t i i', a i = 0 → a i' = 0 → B' t i i' = 0 := fun t i i' hi hi' =>
    matrix_linear_eq_zero_of_matrix_lem_74 a (B' t) (hrank t) hi hi'
  obtain ⟨N, hN, diff_det_eq_of_matrix_lem_6⟩ := det_exists_of_submodule_matrix_lem B' a hB' h_step_hyp_48420 hdiag IsConvexMeasureExistsPred82
  refine ⟨Qᵀ * N * Q, matrix_linear_mem_of_matrix_lem_8 B hPQ hN, ?_⟩
  have h_det_ne_zero_hyp_14 : Q.det ≠ 0 := by
    intro h
    have := congrArg det hPQ
    rw [det_mul, det_one, h, mul_zero] at this
    exact zero_ne_one this
  rw [det_mul, det_mul, det_transpose]
  exact mul_ne_zero (mul_ne_zero h_det_ne_zero_hyp_14 diff_det_eq_of_matrix_lem_6) h_det_ne_zero_hyp_14

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
