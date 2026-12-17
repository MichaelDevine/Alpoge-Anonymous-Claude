import Proofs.NumberField.NumberFieldPlaceMatrix15

noncomputable section
namespace aux_sym_5167.AuxNs1036

theorem aux_lem_7947 : numberFieldPlaceMatrixDef_35 := by
  intro F ι _ _ _ _ s V Φ C hC k k' hkk'
  obtain ⟨aux_sym_6395, aux_sym_2099⟩ := hC
  have hind : LinearIndependent F fun k i => C i k :=
    Matrix.linearIndependent_cols_of_det_ne_zero aux_sym_6395
  have hout : k' ∉ {k'' : Fin s | k'' < k} := fun h => absurd hkk' (not_le.mpr h)
  exact (aux_sym_2099 k).2 _ (aux_sym_2099 k').1 (hind.notMem_span_image hout)

end aux_sym_5167.AuxNs1036
