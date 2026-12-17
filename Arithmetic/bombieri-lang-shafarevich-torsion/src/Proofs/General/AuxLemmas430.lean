import Proofs.NumberField.NumberFieldMatrixFinrankEq13
import Proofs.NumberField.NumberFieldMatrixFinrank23

namespace aux_sym_5167.aux_sym_10058

theorem aux_lem_15339 : numberFieldFinrankDef_60 := fun _ _ _ _ _ _ h =>
  ⟨fun ℓ _ _ _ _ t X Y => h.le_of_matrix_lem_98 ℓ t X Y, fun ℓ _ _ _ t t' S n h_step_36891 hn => h.eq_of_matrix_lem_174 ℓ t t' S n h_step_36891 hn,
    fun ℓ y hy => h.aux_lem_22702 ℓ y hy⟩

end aux_sym_5167.aux_sym_10058
