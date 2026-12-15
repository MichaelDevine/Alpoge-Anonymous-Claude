import Proofs.WittSubspace.MatrixLinearDefsNsWittSubspaceStruct270

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.MatrixLinearDefsNs

private theorem core_arithmetic_prop_lem_640 {F : Type} [Field F] [NumberField F] {n m : ℕ} {A : Subalgebra F F⸨X⸩}
    {χ : Fin n → A →ₐ[F] F} {h h' : ℝ} (hh : PolarFormsLe m χ h) (hle : h ≤ h') : PolarFormsLe m χ h' :=
  fun η θ hη hθ hfin => (hh η θ hη hθ hfin).trans hle

theorem core_arithmetic_eq_lem_4850 : IsWittSubspaceEqPred84 := by
  intro h_exists_hyp_322 h_step_hyp_15884 g n r ε B hg h_step_hyp_44320 F E _ _ _ _ _ hr A χ S hA hχ hS
  obtain ⟨h_step_hyp_51174, χ', h_step_hyp_50286, h_le_hyp_3772⟩ := h_exists_hyp_322 F E g n A χ ⟨hA.2.1, hA.2.2⟩
  refine ⟨χ', h_step_hyp_50286, fun m hm => ?_⟩
  refine core_arithmetic_prop_lem_640 (h_step_hyp_15884 E g n m (extend_2 A E) χ' _ hg hm h_step_hyp_51174 (h_le_hyp_3772 _ (h_step_hyp_44320 F hr A χ S hA hχ hS))) ?_
  have hr' : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have h_finrank_hyp_4 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h0 : 0 ≤ (m : ℝ) * finrank F E := by positivity
  rw [h_finrank_hyp_4]
  nlinarith [mul_le_mul_of_nonneg_left hr' h0]

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.MatrixLinearDefsNs
