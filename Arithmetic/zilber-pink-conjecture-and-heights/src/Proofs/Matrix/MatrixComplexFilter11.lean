import Proofs.Matrix.MatrixDetSubmodule46
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.W
open Matrix Complex Filter Topology
open aux_sym_6671.aux_sym_10665 (aux_sym_4497 aux_decl_156)
variable (D : AuxStruct54)
def AuxNs5355 : Prop := ∀ n, aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n) (aux_sym_4729.aux_sym_10314.aux_sym_326 16) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => ∀ D : AuxStruct54, D.n ≤ n → ∀ t k f (r : ℝ), aux_sym_4497 D t → t * t = 1 → D.aux_sym_8435 f → 0 < k → 0 ≤ r →
  (∀ y ∈ aux_sym_4831 D t, aux_sym_2804 D k f y ≤ 1) → ∀ x ∈ aux_sym_4831 D t, ∀ y ∈ aux_sym_4831 D t, aux_sym_995 D r x y → |aux_sym_2804 D k f x - aux_sym_2804 D k f y| ≤ c * k * r
theorem AuxNs5355.aux_sym_6542 : AuxNs5355  → auxDef_11092  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs5355.coe : Coe (AuxNs5355 ) (auxDef_11092 ) := ⟨AuxNs5355.aux_sym_6542⟩
end aux_sym_6671.W
