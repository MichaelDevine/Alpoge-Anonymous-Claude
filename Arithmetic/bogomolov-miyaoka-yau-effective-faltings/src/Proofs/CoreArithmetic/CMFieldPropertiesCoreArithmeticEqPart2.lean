import Proofs.CoreArithmetic.CMFieldPropertiesMatrix616

noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties

theorem core_arithmetic_eq_lem_2494 (h₁ : CoreArithmeticNs3604) (h₂ : IsPrimeZmodEqPred) : IsMatrixPrimeZmodEqPred2 := by
  intro p _ _ W n ζ ξ κ σ l ι A A' _ _ _ _ _ _ dep Z w Z' w' x hc IsConvexMeasureExistsPred82 hw hZ' hw'
  obtain ⟨E, hE, e₁⟩ := h₁ p W n ζ ξ κ l dep Z w σ x hc IsConvexMeasureExistsPred82 hw
  obtain ⟨E', h_exp_le_hyp_114, e₂⟩ := h₁ p W n ζ ξ κ l dep Z' w' σ x hc hZ' hw'
  rw [e₁, e₂]
  exact h₂ p W n ζ ξ κ l dep E E' σ x hc hE h_exp_le_hyp_114

end Arithmetic2.AllDegreesForm.CMFieldProperties
