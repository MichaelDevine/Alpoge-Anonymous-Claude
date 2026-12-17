module
public import Proofs.NumberField.NumberFieldMvpolyPoly96

@[expose] public section

namespace AuxNs3019

open AuxNs5658

theorem aux_lem_14880 : numberFieldDef_174 := by
  intro F _ _ x _
  have hx : ![x 0, x 1] = x := by
    ext i
    fin_cases i <;> rfl
  rw [aux_sym_4157.ht, finrankDef_38, aux_sym_172, Height.logHeight₁_div_eq_logHeight, hx]

end AuxNs3019
