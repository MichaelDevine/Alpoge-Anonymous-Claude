import Proofs.WittSubspace.FixedDegreeDefsCoreArithmetic724

noncomputable section
namespace Arithmetic2.FixedDegree

theorem matrix_linear_eq_lem_3358 : FinPlaceMatrixMonoStruct := by
  intro F ι _ _ _ _ s V Φ C hC k k' hkk'
  obtain ⟨diff_det_eq_of_matrix_lem_6, artin_galois_exists_of_submodule_matrix_lem⟩ := hC
  have hind : LinearIndependent F fun k i => C i k :=
    Matrix.linearIndependent_cols_of_det_ne_zero diff_det_eq_of_matrix_lem_6
  have hout : k' ∉ {k'' : Fin s | k'' < k} := fun h => absurd hkk' (not_le.mpr h)
  exact (artin_galois_exists_of_submodule_matrix_lem k).2 _ (artin_galois_exists_of_submodule_matrix_lem k').1 (hind.notMem_span_image hout)

end Arithmetic2.FixedDegree
