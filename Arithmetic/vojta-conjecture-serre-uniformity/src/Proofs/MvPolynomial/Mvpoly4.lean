import Proofs.NumberField.NumberFieldMvpolyPoly25

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781
open MvPolynomial

theorem aux_lem_20208 : mvpolyRingHomDef_8 := by
  intro R S _ _ f r K G s₀ n₀ M i
  fin_cases i <;>
    simp [mvpolyDef_215, map_sub, map_mul, map_add, map_pow, map_prod, map_C, map_X, map_rename]

end aux_sym_5167.aux_sym_10058.AuxNs781
