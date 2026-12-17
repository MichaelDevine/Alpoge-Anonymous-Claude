import Proofs.Matrix.MatrixZmodPrime11

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238

theorem aux_lem_3380 (h₁ : AuxNs6172) (h₂ : zmodPrimeNnrealDef) : matrixZmodPrimeDef_10 := by
  intro p _ _ W n ζ ξ κ σ l ι A A' _ _ _ _ _ _ dep Z w Z' w' x hc aux_sym_5944 hw hZ' hw'
  obtain ⟨E, hE, e₁⟩ := h₁ p W n ζ ξ κ l dep Z w σ x hc aux_sym_5944 hw
  obtain ⟨E', h_step_42058, e₂⟩ := h₁ p W n ζ ξ κ l dep Z' w' σ x hc hZ' hw'
  rw [e₁, e₂]
  exact h₂ p W n ζ ξ κ l dep E E' σ x hc hE h_step_42058

end aux_sym_5167.aux_sym_10058.aux_sym_8238
