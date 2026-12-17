import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix13
import Proofs.NumberField.NumberFieldMatrixSumMem

namespace AuxNs2426

open AuxNs4304.AuxNs2639

theorem aux_lem_6675 {e C} (h : AuxNs2565.AuxNs2475 e C) : auxDef_269 fun T δ b => .some (finsetDef_173 T e C δ b) :=
  of_number_field_lem_17 fun K _ n β T t δ b o i => ⟨_, Part.mem_some _, aux_lem_7377 e C h K n β T t δ b o i⟩

end AuxNs2426
