import Proofs.NumberField.NumberFieldFinrankNorm2

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

theorem aux_sym_7760 : auxDef_13837 := by
  intro A ℓ U U'
  have h := A.B.aux_sym_4424 ℓ (1 : Matrix Unit Unit ℤ) U U'
  have hc : aux_sym_9362 A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [AuxStruct26.Sub.aux_lem_27450] using h

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
