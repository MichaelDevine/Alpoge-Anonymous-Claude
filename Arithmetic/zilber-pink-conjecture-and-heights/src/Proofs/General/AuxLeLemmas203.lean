import Proofs.IntermediateField.IntermediateFieldPolyMatrix28
import Proofs.Measure.MeasureMatrixSubmodule15
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix20

set_option autoImplicit false
namespace aux_sym_4729.aux_sym_10314
variable {F : ℕ → ℕ} (g : AuxStruct114 F)
theorem aux_lem_17542 {h i n R : ℕ} {P : ℕ → Prop} (x : @aux_sym_2678 (aux_sym_43 g) _ ((aux_sym_10453 n).aux_decl_400 .top) (aux_sym_326 h) aux_sym_10453 P) (l : n ≤ R) (e : 7 * h ≤ i) :
    ∃ c ≤ aux_sym_8270^[i] F R, P c := (@aux_sym_2678.aux_sym_249 (aux_sym_43 g) _ _ R _ _ _ x ⟨l, trivial⟩).imp fun _ a => ⟨le_trans a.1 (aux_le_lem_1290 g e R), a.2⟩
theorem aux_sym_6458 (h : @aux_sym_6671.aux_sym_10278.AuxNs2397 (aux_sym_43 g)) : X.auxDef_11313 (aux_sym_8270^[784] F) := fun n _ _ l => aux_lem_17542 g (h n) l (by decide)
theorem aux_sym_373 (h : @aux_sym_6671.aux_sym_10278.AuxNs3008 (aux_sym_43 g)) : X.AuxNs1720 (aux_sym_8270^[784] F) := fun n _ _ l => aux_lem_17542 g (h n) l (by decide)
theorem aux_decl_195 (h : @aux_sym_6671.aux_sym_10278.AuxNs6884 (aux_sym_43 g)) : X.auxDef_7120 (aux_sym_8270^[784] F) := fun n _ _ l => aux_lem_17542 g (h n) l (by decide)
end aux_sym_4729.aux_sym_10314
