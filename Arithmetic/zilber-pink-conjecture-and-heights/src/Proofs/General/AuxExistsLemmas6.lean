module

public import Proofs.General.AuxLemmas1561
public import Proofs.NumberField.NumberFieldMatrixFinrank49
import Proofs.Measure.MeasureMatrixAlgHomEq4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833
open aux_sym_4249

theorem aux_exists_lem_348 : ∃ A : aux_sym_279, auxDef_3585 A ∧ Field.matrixDef_145 A := by
  obtain ⟨m⟩ := aux_lem_19472
  obtain ⟨m'⟩ := m.prodDef_67.aux_lem_12075
  obtain ⟨P⟩ := m'.aux_nonempty_lem_51
  obtain ⟨Z⟩ := P.aux_nonempty_lem_100
  obtain ⟨A, h1, h2⟩ := Z.matrix_eq_lem_281
  exact ⟨A, h1, fun P _ _ _ _ t S => h2 P t S⟩

end aux_sym_9833
