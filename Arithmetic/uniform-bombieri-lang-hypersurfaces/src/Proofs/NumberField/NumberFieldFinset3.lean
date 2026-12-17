import Mathlib
import Proofs.NumberField.NumberFieldPlacePoly5
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe9
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq13

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs604

open NumberField

theorem P.aux_lem_13358 : AuxStruct23.aux_sym_918 := fun _ _ _ w _ hp hwp =>
  ⟨fun _ h1 hn => P.aux_eq_lem_152 w hp hwp h1 hn,
    fun _ _ aux_sym_8921 hwu => P.le_of_place_poly_lem w hp hwp aux_sym_8921 hwu⟩

theorem P.aux_lem_24437 : AuxStruct23.aux_sym_3199 := fun _ _ _ w _ hp hwp _ _ a b hcard => by
  obtain ⟨c, -, -, hc⟩ := aux_sym_3199 w hp hwp Finset.univ (by simpa using hcard) a b
  exact ⟨c, fun i => hc i (Finset.mem_univ i)⟩

theorem P.aux_lem_16903 : AuxStruct23.aux_sym_7320 := fun _ _ _ w a b c =>
  ⟨by rw [P.aux_eq_lem_15070, max_comm 1 (w a), max_comm 1 (w b)], P.le_of_place_lem_18 w _ _, P.eq_of_place_lem_57 w _ _,
    P.le_of_place_lem_60 w _ _ _ (P.aux_ne_zero_lem_515 b), fun ha => P.iff_of_place_lem_24 w ha⟩

theorem P.aux_lem_7460 : AuxStruct23.place_ring_hom_aux := fun _ _ _ _ _ _ _ _ D Λ a b c => by
  convert place_ring_hom_aux D Λ a b c using 0

theorem P.aux_lem_2559 : AuxStruct23.aux_decl_683 := fun _ _ _ _ _ _ _ _ Λ => aux_decl_683 Λ

theorem P.aux_lem_21988 : AuxStruct23.aux_decl_800 := fun _ _ _ _ _ _ S τ x => aux_decl_800 S τ x

end AuxNs604
