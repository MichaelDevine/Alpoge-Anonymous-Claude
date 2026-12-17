import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly109
import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem8
set_option autoImplicit false
namespace AuxNs2186.AuxNs1831.Y
open MvPolynomial Set IntermediateField GT aux_sym_9017
theorem aux_sym_4173 (aux_sym_3308 : aux_sym_9017.auxDef_9282) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (sub : aux_sym_9017.auxDef_6731) (aux_sym_9054 : aux_sym_9017.AuxNs5791) (aux_sym_4565 : aux_sym_9017.ringHomAlgHomDef_62) : AuxNs2186.Y.mvpolyOptionAevalDef_11 := by
  intro k F L _ _ _ _ _ _ _ _ F' L' π σ _ _ _ _ _ _ R η p w w' h_step_42600 h_step_36260 le h_step_13104 h_step_52770 aux_sym_5436 h_step_42882 aux_sym_8374 h_step_40571 aux_sym_1009 hd gt
  letI : Algebra k L' := ((algebraMap F' L').comp (algebraMap k F')).toAlgebra
  haveI : IsScalarTower k F' L' := .of_algebraMap_eq fun _ => rfl
  have h0 : ∀ P : MvPolynomial π k, aeval η P = 0 → aeval p P = 0 := fun P e => RingHom.mem_ker.1 (le (RingHom.mem_ker.2 e))
  obtain ⟨Y, hY⟩ := AuxStruct38.aux_decl_33 p h_step_36260
  by_cases e : ∀ P : MvPolynomial π k, aeval p P = 0 → aeval η P = 0
  · exact aux_sym_6323 sub aux_sym_9054 h_step_36260 h0 h_step_13104 h_step_52770 aux_sym_5436 h_step_42882 aux_sym_8374 h_step_40571 aux_sym_1009 hd gt hY e
  · push_neg at e
    exact aux_sym_2452 aux_sym_3308 aux_sym_1466 sub aux_sym_9054 aux_sym_4565 h_step_42600 h_step_36260 h0 h_step_13104 h_step_52770 aux_sym_5436 h_step_42882 aux_sym_8374 h_step_40571 aux_sym_1009 hd gt hY e
end AuxNs2186.AuxNs1831.Y
