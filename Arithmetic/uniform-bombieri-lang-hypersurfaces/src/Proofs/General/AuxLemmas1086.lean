import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly109
import Proofs.MvPolynomial.MvpolyIdealFinsetEq8
import Proofs.MvPolynomial.MvpolyPolySubmodule34
set_option autoImplicit false

namespace AuxNs2186.AuxNs6571.Y
open AuxNs2186.W AuxNs2186.AuxNs5879.W

theorem aux_lem_33184 (s : ℕ) : aux_sym_5701 7 300 s (aux_sym_6713 s) := by
  have u : aux_sym_5701 7 189 s (AuxNs5378.U 9 s) := aux_sym_9453 9 s
  have d : aux_sym_5701 7 190 s (AuxNs5378.U 9 s * AuxNs5378.U 9 s) := .mul u u
  have a : aux_sym_5701 7 193 s (2 * (AuxNs5378.U 9 s * AuxNs5378.U 9 s + 1) ^ s) := .mul .aux_sym_373 (.pow (.aux_decl_289 d) .aux_decl_256)
  have b : aux_sym_5701 7 193 s (s * (AuxNs5378.U 9 s * AuxNs5378.U 9 s)) := (aux_sym_5701.mul .aux_decl_256 d).mono
  have c : aux_sym_5701 7 194 s (2 * s) := .mul .aux_sym_373 .aux_decl_256
  exact (aux_sym_5701.aux_sym_387 (aux_sym_9453 1 _) (.aux_decl_289 (.add (.add a b) c))).mono
theorem aux_le_lem_7860 (s : ℕ) : aux_decl_137 s ≤ aux_sym_2532 7 (100 ^ 3) s := by
  have a : aux_sym_5701 7 900 s (AuxNs5378.U 10 (aux_sym_6713 s)) := (aux_sym_5701.aux_sym_387 (aux_sym_9453 10 _) (aux_lem_33184 s)).mono
  have b : aux_sym_5701 7 900 s (AuxNs5378.U 9 (aux_sym_6713 s)) := (aux_sym_5701.aux_sym_387 (aux_sym_9453 9 _) (aux_lem_33184 s)).mono
  have c : aux_sym_5701 7 901 s (AuxNs5378.U 27 (aux_sym_6713 s)) := (aux_sym_5701.aux_sym_387 (aux_sym_9453 27 _) (aux_lem_33184 s)).mono
  exact (aux_sym_5701.aux_sym_387 (aux_sym_9453 1 _) (.aux_decl_289 (.add c (.mul a b)))).mono

theorem aux_sym_5325 (aux_sym_5331 : AuxNs5378.auxDef_4762) (aux_sym_3597 : AuxNs5378.aux_sym_1728) (h_step_15251 : AuxNs5378.submoduleIdealAlgHomDef_2) : AuxNs2186.Y.auxDef_9884 :=
  ⟨aux_decl_137, aux_le_lem_7860, fun _ _ _ _ _ _ _ _ _ _ S κ c h _ hq => aux_decl_21 aux_sym_5331 aux_sym_3597 h_step_15251 S κ c h hq⟩
end AuxNs2186.AuxNs6571.Y
