import Proofs.NumberField.NumberFieldPolyIdealNeZero
import Proofs.NumberField.NumberFieldPolyFinrankEq2
import Proofs.WittVector.WittNumberFieldPolyEqZero2
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq3
import Proofs.WittVector.WittIntermediateFieldNumberField2
import Proofs.NumberField.NumberFieldPolyIdealEq

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module Polynomial

theorem aux_lem_23403 : numberFieldRingHomDef_15 := by
  intro 𝔽 _ _ P ψ hP
  obtain ⟨J, θ, aux_sym_5952, h_step_29337, hθ, h_step_36832, hgen⟩ := aux_lem_24918 P ψ hP
  obtain ⟨hr, hd⟩ := linear_map_eval_ne_zero_of_poly_lem P ψ J θ aux_sym_5952 h_step_29337 hθ h_step_36832 hgen
  obtain ⟨β, hβ, h_step_45916⟩ := coeff_aeval_eq_zero_of_poly_lem_3 P _ (LinearMap.charpoly_monic _) (ψ θ) hr hd
  obtain ⟨τ, hτ⟩ := ring_hom_eq_of_poly_finrank_lem P θ (poly_finrank_eq_lem_2 P θ (ψ θ) hr hd) β hβ
  refine ⟨τ, eq_of_poly_ideal_lem_3 P _ ψ J θ aux_sym_5952 hθ h_step_36832 hgen ?_⟩
  change (τ θ).coeff 0 = ψ θ
  rw [hτ, h_step_45916]

end aux_sym_5167.aux_sym_10058
