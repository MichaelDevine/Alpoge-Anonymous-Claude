import Proofs.NumberField.NumberFieldPlaceMvpoly9

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module aux_sym_5167.AuxNs108
open aux_sym_4157 (ht)

theorem aux_lem_28596 : finrankDef_67 := by
  intro aux_sym_9899 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_step_31185, -, -, -, -, hK, -, -, ht₀⟩ := hP
  have h_step_19888 : ∀ κ, κ.auxDef_3529 d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ :=
    fun κ hκ τ => (hC.2.1 κ hκ τ).1
  have hsum := aux_sym_9899 F (Fin s ⊕ Fin r) φ d.K d.D d.W d.x d.J d.u d.aux_sym_6518 d.κ₁ S ch.shape
    (d.placeDef_23 ch) (d.placeDef_4 ch) ch.l₁ e d.t h_step_31185.ne_zero hK
    (fun w => h_step_19888 _ (hK.2.1 w).1 _) (fun w => h_step_19888 _ (hK.2.2.1 w).1 _)
  have aux_sym_5952 : d.J ≤ (d.t : ℝ) * ht (d.x ch.l₁) := by
    rw [ht₀]; exact hC.2.2.2
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  calc finrank ℚ F * d.J ≤ finrank ℚ F * ((d.t : ℝ) * ht (d.x ch.l₁)) :=
        mul_le_mul_of_nonneg_left aux_sym_5952 hd
    _ = finrank ℚ F * d.t * ht (d.x ch.l₁) := by ring
    _ ≤ _ := hsum

end aux_sym_5167.AuxNs1036
