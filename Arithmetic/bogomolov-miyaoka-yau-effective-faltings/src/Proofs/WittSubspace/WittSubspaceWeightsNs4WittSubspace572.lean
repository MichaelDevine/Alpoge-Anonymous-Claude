import Proofs.WittSubspace.WittSubspaceWeightsNs4CoreArithmeticEchelon

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.WittSubspaceWeightsNs4

private theorem witt_subspace_prop_lem_572 {F : Type} [Field F] [NumberField F] {m : ℕ} {A : Subalgebra F F⸨X⸩} {h h' : ℝ}
    (hh : FormsLe m A h) (hle : h ≤ h') : FormsLe m A h' :=
  fun η θ hη hθ hfin => (hh η θ hη hθ hfin).trans hle

theorem witt_subspace_eq_lem_3058 : IsWittSubspaceEqPred1256 := by
  intro h_exists_hyp_322 h_eq_hyp_862 g r ε B hg h_step_hyp_44320 F E _ _ _ _ _ hr A S hA hS m hm
  obtain ⟨h_step_hyp_51174, h_le_hyp_3772⟩ := h_exists_hyp_322 F E g A
    ((1 + ε) * (primeSum (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B) ⟨hA.2.1, hA.2.2⟩
  refine witt_subspace_prop_lem_572 (h_eq_hyp_862 E g m (extend_2 A E) _ hg hm h_step_hyp_51174 (h_le_hyp_3772 (h_step_hyp_44320 F hr A S hA hS))) ?_
  have hr' : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have h_finrank_hyp_4 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h0 : 0 ≤ (m : ℝ) * finrank F E := by positivity
  rw [h_finrank_hyp_4]
  nlinarith [mul_le_mul_of_nonneg_left hr' h0]

end Arithmetic2.MilnorWood.WittSubspaceWeightsNs4
