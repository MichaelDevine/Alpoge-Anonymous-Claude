import Proofs.WittVector.WittNumberFieldPoly
import Proofs.WittVector.WittNumberFieldPoly2

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module Polynomial

theorem aux_lem_12615 : numberFieldRingHomCoeffDef := fun _ _ _ P =>
  ⟨fun τ => ring_hom_lem_9 P τ, fun τ τ' h => eq_of_ring_hom_coeff_lem P τ τ' h⟩

end aux_sym_5167.aux_sym_10058
