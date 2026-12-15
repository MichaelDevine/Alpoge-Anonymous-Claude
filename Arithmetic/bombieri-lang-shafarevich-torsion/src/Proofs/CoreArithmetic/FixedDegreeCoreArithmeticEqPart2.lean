import Proofs.WittSubspace.FixedDegreeHypFinPlaceMatrix

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Arithmetic2.RelativeForm
open AbcStatement (ht)

theorem core_arithmetic_eq_lem_22154 : IsFinrankLePred72 := by
  intro IsTensorLiouvillePropPred10 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_le_hyp_8720, -, -, -, -, hK, -, -, ht₀⟩ := hP
  have h_step_hyp_22504 : ∀ κ, κ.IsLinearRecurrenceEqZeroPred d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ :=
    fun κ hκ τ => (hC.2.1 κ hκ τ).1
  have hsum := IsTensorLiouvillePropPred10 F (Fin s ⊕ Fin r) φ d.K d.D d.W d.x d.J d.u d.inf_place_fld_8 d.κ₁ S ch.shape
    (d.finPlaceInfPlaceDef ch) (d.finPlaceDef_4 ch) ch.l₁ e d.t h_le_hyp_8720.ne_zero hK
    (fun w => h_step_hyp_22504 _ (hK.2.1 w).1 _) (fun w => h_step_hyp_22504 _ (hK.2.2.1 w).1 _)
  have matrix_eq_zero_lem_168 : d.J ≤ (d.t : ℝ) * ht (d.x ch.l₁) := by
    rw [ht₀]; exact hC.2.2.2
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  calc finrank ℚ F * d.J ≤ finrank ℚ F * ((d.t : ℝ) * ht (d.x ch.l₁)) :=
        mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 hd
    _ = finrank ℚ F * d.t * ht (d.x ch.l₁) := by ring
    _ ≤ _ := hsum

end Arithmetic2.FixedDegree
