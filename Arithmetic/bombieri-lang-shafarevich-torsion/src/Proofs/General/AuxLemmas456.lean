import Proofs.NumberField.NumberFieldMvpolyMatrixDefs5
import Proofs.NumberField.NumberFieldMatrixDetEq6
set_option autoImplicit false

theorem aux_sym_3085.P.aux_sym_8675 : aux_sym_3085.aux_sym_4394 := by
  intro K _ A e ε g Ω j hε t
  obtain ⟨M, i, X, π, h1, h2, h3⟩ := aux_sym_4240.aux_sym_7528.number_field_eq_of_matrix_complex_lem_2 t hε
  exact ⟨M, i, X, π, h2, h1, h3⟩
