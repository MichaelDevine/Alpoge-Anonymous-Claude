module
public import Proofs.NumberField.NumberFieldDerivationMvpoly18
public import Proofs.Matrix.MatrixDetSubmoduleLt2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open Matrix aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5607

public theorem aux_lem_28507 : AuxNs5607 := by
  intro F τ _ _ _ k B hB aux_sym_5181
  classical
  haveI : Fintype τ := Fintype.ofFinite τ
  letI : LinearOrder τ := LinearOrder.lift' (Finite.equivFin τ) (Finite.equivFin τ).injective
  haveI : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  haveI : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  obtain ⟨A, h_step_109, h_step_4156⟩ : ∃ A ∈ Submodule.span F (Set.range B),
      ∀ A' ∈ Submodule.span F (Set.range B), A'.rank ≤ A.rank := by
    obtain ⟨A, hA, hr⟩ := Nat.findGreatest_spec (P := fun r => ∃ A ∈ Submodule.span F (Set.range B),
      A.rank = r) (Nat.zero_le k) ⟨0, zero_mem _, Matrix.rank_zero⟩
    refine ⟨A, hA, fun A' hA' => ?_⟩
    rw [hr]
    exact Nat.le_findGreatest (A'.rank_le_width) ⟨A', hA', rfl⟩
  obtain ⟨P, Q, hPQ, a, h_step_13420⟩ := matrix_eq_lem_171 (of_matrix_submodule_lem_11 hB h_step_109)
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  have h_step_27255 : Qᵀ * Pᵀ = 1 := by rw [← transpose_mul, hPQ, transpose_one]
  let B' : τ → Matrix (Fin k) (Fin k) F := fun t => Pᵀ * B t * P
  have hB' : ∀ t, (B' t).IsSymm := fun t => by
    unfold Matrix.IsSymm
    simp only [B', transpose_mul, transpose_transpose, (hB t).eq, Matrix.mul_assoc]
  have h_step_42838 : ∀ x, (∀ t, B' t *ᵥ x = 0) → x = 0 := by
    intro x hx
    have h1 : P *ᵥ x = 0 := aux_sym_5181 _ fun t => by
      have := congrArg (Qᵀ *ᵥ ·) (hx t)
      simpa [B', mulVec_mulVec, ← Matrix.mul_assoc, h_step_27255] using this
    rw [show x = Q *ᵥ (P *ᵥ x) by rw [mulVec_mulVec, hQP, one_mulVec], h1, mulVec_zero]
  have hdiag : diagonal a ∈ Submodule.span F (Set.range B') := by
    rw [← h_step_13420]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h_step_109
    rw [← hc]
    refine (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨c, ?_⟩
    simp only [B', Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  have h_step_51398 : IsUnit P.det := by
    have := congrArg det hPQ
    rw [det_mul, det_one] at this
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one this)
  have h_step_31386 : IsUnit Pᵀ.det := by rwa [det_transpose]
  have hr : ∀ X : Matrix (Fin k) (Fin k) F, (Pᵀ * X * P).rank = X.rank := fun X => by
    rw [rank_mul_eq_left_of_isUnit_det P _ h_step_51398, rank_mul_eq_right_of_isUnit_det Pᵀ X h_step_31386]
  have hrank : ∀ t (s : F), (diagonal a + s • B' t).rank ≤ (diagonal a).rank := by
    intro t s
    have e : diagonal a + s • B' t = Pᵀ * (A + s • B t) * P := by
      rw [← h_step_13420]
      simp only [B', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [e, ← h_step_13420, hr, hr]
    exact h_step_4156 _ (add_mem h_step_109 (Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)))
  have aux_sym_5944 : ∀ t i i', a i = 0 → a i' = 0 → B' t i i' = 0 := fun t i i' hi hi' =>
    eq_zero_of_matrix_lem_37 a (B' t) (hrank t) hi hi'
  obtain ⟨N, hN, aux_sym_6395⟩ := det_ne_zero_of_matrix_submodule_lem_2 B' a hB' h_step_42838 hdiag aux_sym_5944
  refine ⟨Qᵀ * N * Q, mem_of_matrix_lem_6 B hPQ hN, ?_⟩
  have h_step_12521 : Q.det ≠ 0 := by
    intro h
    have := congrArg det hPQ
    rw [det_mul, det_one, h, mul_zero] at this
    exact zero_ne_one this
  rw [det_mul, det_mul, det_transpose]
  exact mul_ne_zero (mul_ne_zero h_step_12521 aux_sym_6395) h_step_12521

end aux_sym_5167.aux_sym_6953.AuxNs6656
