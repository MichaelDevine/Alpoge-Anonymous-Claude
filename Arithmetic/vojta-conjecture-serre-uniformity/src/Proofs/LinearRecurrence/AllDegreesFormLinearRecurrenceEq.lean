import Proofs.CoreArithmetic.AllDegreesFormCoreArithmeticEqPart12
import Proofs.LinearRecurrence.AllDegreesFormIdealEq90
import Proofs.WittSubspace.AllDegreesFormCoeffEqZero
import Proofs.ArtinGalois.AllDegreesFormMatrixProdEq
import Proofs.ArtinGalois.AllDegreesFormWittInjEq
import Proofs.CoreArithmetic.AllDegreesFormCoreArithmeticEqPart14

noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module Polynomial

theorem linear_recurrence_eq_lem_710 : PrimeStruct120 := by
  intro 𝔽 _ _ P ψ hP
  obtain ⟨J, θ, matrix_eq_zero_lem_168, h_le_hyp_8178, hθ, h_ne_zero_hyp_1322, hgen⟩ := core_arithmetic_eq_of_ideal_prime_lem_2 P ψ hP
  obtain ⟨hr, hd⟩ := deriv_ne_zero_of_ideal_prime_lem P ψ J θ matrix_eq_zero_lem_168 h_le_hyp_8178 hθ h_ne_zero_hyp_1322 hgen
  obtain ⟨β, hβ, h_ne_zero_hyp_1696⟩ := coeff_eq_zero_of_deriv_prime_lem_2 P _ (LinearMap.charpoly_monic _) (ψ θ) hr hd
  obtain ⟨τ, hτ⟩ := artin_galois_eq_of_finrank_prime_lem P θ (finrank_nat_deg_eq_of_deriv_prime_lem P θ (ψ θ) hr hd) β hβ
  refine ⟨τ, core_arithmetic_eq_of_ideal_prime_lem P _ ψ J θ matrix_eq_zero_lem_168 hθ h_ne_zero_hyp_1322 hgen ?_⟩
  change (τ θ).coeff 0 = ψ θ
  rw [hτ, h_ne_zero_hyp_1696]

end Arithmetic2.AllDegreesForm
