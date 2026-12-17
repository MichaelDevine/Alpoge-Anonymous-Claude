import Proofs.General.Det9
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
namespace aux_sym_6671.aux_sym_6529
open W (auxDef_194 aux_sym_8415)
def AuxNs3950 : Prop := ∀ n, aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n) (aux_sym_4729.aux_sym_10314.aux_sym_326 16) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => ∀ (D D' : AuxStruct54) p (N : ℕ), D.n ≤ n → auxDef_194 D → auxDef_194 D' → aux_sym_8415 D' D p N N → |(aux_sym_9261 D'.L ℤ).det| ≤ N →
  ∃ q, 0 < q ∧ q ≤ (N + 2) ^ c ∧ ∀ M, ∀ γ' ∈ D'.aux_sym_5807 (M * q), ∃ γ ∈ D.aux_sym_5807 (3 * M), aux_sym_10278.aux_sym_3395 γ * p = p * aux_sym_10278.aux_sym_3395 γ'
theorem AuxNs3950.aux_sym_6542 : AuxNs3950  → detDef_14  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs3950.coe : Coe (AuxNs3950 ) (detDef_14 ) := ⟨AuxNs3950.aux_sym_6542⟩
end aux_sym_6671.aux_sym_6529
