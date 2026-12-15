import Proofs.WittSubspace.FixedDegreeDefsFinPlace6

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Matrix

theorem witt_subspace_eq_lem_232 : IsWittSubspaceEqPred334 := by
  intro h_eq_hyp_2986 h_step_hyp_23044 F ι _ _ _ _ n M Φ G w o hG hinj diff_det_eq_of_matrix_lem_6 hint hbound
  obtain ⟨τ, hτ, -, h_closed_hyp_32⟩ := h_eq_hyp_2986 F ι n M Φ w hinj diff_det_eq_of_matrix_lem_6 hint
  have h_inj_hyp_66 := h_step_hyp_23044 F n ((Φ w * M).submatrix τ id) w G (hG.trans h_closed_hyp_32) hτ
    (fun i k => hint (τ i) k)
  have hpos : 0 < w ((Φ w * M).submatrix τ id).det := FinitePlace.pos_iff.mpr hτ
  calc Real.exp (-o) = (Real.exp o)⁻¹ := Real.exp_neg o
    _ ≤ (w ((Φ w * M).submatrix τ id).det)⁻¹ := inv_anti₀ hpos (hbound τ)
    _ ≤ _ := h_inj_hyp_66

end Arithmetic2.FixedDegree
