import Proofs.Valuation.ValuationMatrixDet10
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.IntermediateField.IntermediateFieldPolyMatrix23
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5964
open Matrix Finset AuxStruct54 aux_sym_6671.L Complex
open AuxNs6498 (Frame AuxStruct121 Over aux_sym_10430 aux_sym_79 aux_decl_38)
open aux_sym_4504 (aux_sym_6649 AuxNs3051 aux_sym_6522 aux_sym_7528 aux_sym_1456 AuxNs462 AuxNs6441 auxDef_3608 derivationRingHomSumDef)
variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ}
section
variable {s : AuxNs6498.AuxNs38} {E : Matrix (Fin s.N) (Fin D.n) ℂ}
variable (F : Frame s y E)
include F
variable (hy : y ∈ D.X)
include hy
end
variable {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] (e : aux_sym_6649 D C p) {R : Type} [CommRing R]
theorem aux_lem_14680 (aux_sym_9957 : aux_sym_4504.auxDef_8135) (aux_sym_7314 : aux_sym_4504.auxDef_6781) : matrixDetRingHomDef_12 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ e _ _ _ a _ => ring_hom_eq_of_det_lem e aux_sym_9957 aux_sym_7314 a⟩
end aux_sym_6671.AuxNs5964
