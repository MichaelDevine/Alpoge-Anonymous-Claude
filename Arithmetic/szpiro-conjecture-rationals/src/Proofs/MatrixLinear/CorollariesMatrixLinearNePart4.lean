module
public import Proofs.AbelianHeights.CorollariesMatrixDet74

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace MatrixLinearNs178

theorem matrix_linear_ne_zero_lem_436 (σ : SL(2, ℤ)) (τ : ℍ) :
    ((σ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((σ 1 1 : ℤ) : ℂ) ≠ 0 := by
  intro h
  have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, coe_im,
    coe_re, zero_mul, add_zero] at core_arithmetic_eq_of_has_deriv_lem
  have hc : σ 1 0 = 0 := by
    have := mul_eq_zero.mp core_arithmetic_eq_of_has_deriv_lem
    rcases this with hc | hc
    · exact_mod_cast hc
    · exact absurd hc τ.im_pos.ne'
  have hd : σ 1 1 = 0 := by
    rw [hc] at h
    simpa using h
  have diff_det_eq_of_matrix_lem_6 := Matrix.SpecialLinearGroup.det_coe σ
  rw [Matrix.det_fin_two, hc, hd] at diff_det_eq_of_matrix_lem_6
  simp at diff_det_eq_of_matrix_lem_6

end MatrixLinearNs178

open MatrixLinearNs178 in
theorem abs_sum_ne_zero_lem_8 : MatrixLinearNs178 := by
  intro w m k γ P hP hinj hrel
  have hN : (⋃ j, (fun τ : ℍ => γ j • τ) ⁻¹' {τ : ℍ | ∑ i, P i τ * w τ ^ (i : ℕ) ≠ 0}).Countable :=
    Set.countable_iUnion fun j => hrel.preimage (MulAction.injective (γ j))
  have hsub : {τ : ℍ | Function.Injective fun i => w (γ i • τ)} \
      (⋃ j, (fun τ : ℍ => γ j • τ) ⁻¹' {τ : ℍ | ∑ i, P i τ * w τ ^ (i : ℕ) ≠ 0}) ⊆
      {τ : ℍ | ∀ i, P i τ = 0} := by
    rintro τ ⟨h_step_hyp_21340, h_le_hyp_11726⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at h_le_hyp_11726
    have core_arithmetic_eq_lem_15176 : (fun i => P i τ) = 0 := by
      refine Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero h_step_hyp_21340 fun j => ?_
      have h0 := h_le_hyp_11726 j
      simp only [hP _ (γ j) τ, mul_assoc, ← Finset.mul_sum] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (matrix_linear_ne_zero_lem_436 _ _))
    exact fun i => congrFun core_arithmetic_eq_lem_15176 i
  intro IsConvexMeasureExistsPred82
  exact hinj (((IsConvexMeasureExistsPred82.mono hsub).union hN).mono (Set.subset_sdiff_union _ _))

end Corollaries
