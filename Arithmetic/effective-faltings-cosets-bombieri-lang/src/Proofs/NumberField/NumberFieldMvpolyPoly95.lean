module
public import Proofs.NumberField.NumberFieldMvpolyPoly76

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial NumberField

theorem aux_lem_22937 : polyDef_169 := by
  intro g a b
  simp only [aux_sym_5167.AuxNs477.auxDef_426, auxDef_618, AuxNs3019.aux_decl_911, MvPolynomial.eval_mul,
    MvPolynomial.eval_X, map_sum, MvPolynomial.eval_C, map_pow, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  push_cast
  rfl

end aux_sym_5167.AuxNs6011
