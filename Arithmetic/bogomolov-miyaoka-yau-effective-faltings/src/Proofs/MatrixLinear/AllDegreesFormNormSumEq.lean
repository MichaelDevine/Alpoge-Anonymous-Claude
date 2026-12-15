import Proofs.MatrixLinear.AllDegreesFormMatrixDetExists
import Proofs.MatrixLinear.AllDegreesFormNormEq464

namespace Arithmetic2.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
private theorem norm_sum_eq_of_lin_indep_lem {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) {x : E} (hx : x ∈ span ℝ (Set.range b)) :
    ‖x‖ ^ 2 = ∑ i, ⟪gramSchmidtNormed ℝ b i, x⟫_ℝ ^ 2 := by
  have he := gramSchmidtNormed_orthonormal hb
  rw [← span_gramSchmidt ℝ b, ← span_gramSchmidtNormed_range] at hx
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).1 hx
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [real_inner_smul_left, he.inner_right_fintype, pow_two]

theorem matrix_linear_eq_lem_11780 : LinIndepSubmoduleNormStruct := by
  intro E _ _ d b hd hb
  set e := gramSchmidtNormed ℝ b
  set v : Fin d → Fin d → ℝ := fun j i => ⟪e i, b j⟫_ℝ with h_step_hyp_56988
  set P := ∏ i, ‖gramSchmidt ℝ b i‖
  have diff_det_eq_of_matrix_lem_6 : |(Matrix.of v).det| = P := matrix_det_norm_eq_lem b
  have hpos : 0 < P := Finset.prod_pos fun i _ => norm_pos_iff.2 (gramSchmidt_ne_zero i hb)
  have h_matrix_det_ne_zero_hyp_6 : (Matrix.of v).det ≠ 0 := by
    intro h
    rw [h, abs_zero] at diff_det_eq_of_matrix_lem_6
    exact hpos.ne' diff_det_eq_of_matrix_lem_6.symm
  have h_lin_indep_hyp_134 : LinearIndependent ℝ v := Matrix.linearIndependent_rows_of_det_ne_zero h_matrix_det_ne_zero_hyp_6
  obtain ⟨y, hy, hy0, h_step_hyp_37882⟩ := matrix_det_exists_of_lin_indep_lem d hd v h_lin_indep_hyp_134
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hy
  set x := ∑ j, c j • b j with h_step_hyp_23350
  have h_step_hyp_46074 : ∀ i, ⟪e i, x⟫_ℝ = (∑ j, c j • v j) i := by
    intro i
    simp only [h_step_hyp_23350, h_step_hyp_56988, inner_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right]
  have hxR : x ∈ span ℝ (Set.range b) := sum_mem fun j _ => zsmul_mem (subset_span (Set.mem_range_self j)) _
  refine ⟨x, sum_mem fun j _ => zsmul_mem (subset_span (Set.mem_range_self j)) _, ?_, ?_⟩
  · intro h0
    apply hy0
    funext i
    rw [← h_step_hyp_46074 i, h0, inner_zero_right, Pi.zero_apply]
  set y := ∑ j, c j • v j with h_step_hyp_61354
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |y i|)
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hd⟩⟩)
  have hsq : ‖x‖ ^ 2 ≤ (√d * |y i₀|) ^ 2 := by
    rw [norm_sum_eq_of_lin_indep_lem b hb hxR, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i, ⟪gramSchmidtNormed ℝ b i, x⟫_ℝ ^ 2 = ∑ i, |y i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq_abs, ← h_step_hyp_46074 i]
      _ ≤ ∑ _i : Fin d, |y i₀| ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ _)) 2
      _ = d * |y i₀| ^ 2 := by simp
  have hle : ‖x‖ ≤ √d * |y i₀| :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  calc ‖x‖ ^ d ≤ (√d * |y i₀|) ^ d := pow_le_pow_left₀ (norm_nonneg _) hle d
    _ = √d ^ d * |y i₀| ^ d := mul_pow _ _ _
    _ ≤ √d ^ d * P := by
        rw [← diff_det_eq_of_matrix_lem_6]
        exact mul_le_mul_of_nonneg_left (h_step_hyp_37882 i₀) (by positivity)

end Arithmetic2.AllDegreesForm
