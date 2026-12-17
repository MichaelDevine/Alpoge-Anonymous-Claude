import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly44
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly70

set_option autoImplicit false
namespace aux_sym_9017.aux_sym_7871
open IntermediateField

theorem aux_lem_541 : aux_sym_9017.auxDef_4855 := by
  classical
  intro aux_sym_7649 sub down wp ad k Ω R _ _ _ _ _ _ _ _
  have h : IntermediateFieldAlgHomStruct2 fun k K _ _ _ => GT.auxDef_13048 k K := ⟨fun _ _ _ _ _ a => a.1, sub, down⟩
  refine aux_sym_1216 h (fun F _ _ fg => ?_) k Ω R
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure ℚ) F).injective
  refine aux_sym_2577 h F fun Ω R _ _ _ _ _ _ aux_sym_3431 a b => ?_
  obtain ⟨h_step_24963, n, t, -, -, -, tb, -⟩ := id a
  obtain ⟨aux_sym_10732, n', y, D, -, -, h_step_55982, du, -⟩ := id b
  exact ad F (wp F fg) Ω R (Fin n) (Fin n') t y D h_step_24963 tb
    ⟨aux_sym_10732, h_step_55982, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ aux_sym_3431 b a

end aux_sym_9017.aux_sym_7871
