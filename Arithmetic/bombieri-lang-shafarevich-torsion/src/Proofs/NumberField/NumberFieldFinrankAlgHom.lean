import Proofs.NumberField.NumberFieldMatrixDet2
import Proofs.NumberField.NumberFieldPlaceValuation4
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe16
import Proofs.NumberField.NumberFieldPlaceFinrank14
set_option autoImplicit false

open Module
theorem aux_sym_3085.P.val (he : aux_sym_3085.auxDef_260) : aux_sym_3085.auxDef_663 := by
  intro F D fd hD
  have : NumberField F := ⟨⟩
  have hI : aux_sym_3085.P.NumberFieldPlaceNs24.AuxNs1704 F := fun _ n _ h => aux_sym_3085.P.AuxNs5604.aux_sym_3266 n h
  have hL : aux_sym_3085.P.NumberFieldPlaceNs24.aux_sym_4240 F := fun _ _ h => aux_sym_10583.place_log_lem_3 h
  refine ⟨fun p v h => ?_, fun z m z0 P v aux_sym_6589 => ?_⟩
  · obtain ⟨a, π, h_step_47251, h_step_31248, b⟩ := aux_sym_3085.P.NumberFieldPlaceNs24.val (algebraMap F aux_sym_3085.Q) hI hL hD h
    exact ⟨fun z m => a ⟨z, m⟩, π, π.2, fun e => h_step_47251 (Subtype.ext e), h_step_31248, fun z m z0 => b ⟨z, m⟩ fun e => z0 (congrArg Subtype.val e)⟩
  · have k := aux_sym_3085.P.NumberFieldPlaceNs24.aux_sym_6215 (algebraMap F aux_sym_3085.Q) hI hL (z := ⟨z, m⟩) (fun e => z0 (congrArg Subtype.val e)) P v aux_sym_6589
    have n0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
    have e : ![1, z] = algebraMap F aux_sym_3085.Q ∘ ![1, ⟨z, m⟩] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    refine k.trans ?_
    rw [e, he (Fin 2) F _ _, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact (mul_div_cancel₀ _ n0.ne').ge.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hD) (div_nonneg (Height.logHeight_nonneg _) n0.le))
