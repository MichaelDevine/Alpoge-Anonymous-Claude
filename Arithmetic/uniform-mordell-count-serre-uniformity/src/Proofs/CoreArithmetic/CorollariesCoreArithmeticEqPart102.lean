module
public import Proofs.AbelianHeights.CorollariesAbelianHeights486

@[expose] public section

namespace Corollaries

open PowerSeries

theorem core_arithmetic_eq_lem_25200 : IsAbelianHeightsEqPred716 := by
  intro h_step_hyp_32700 h_step_hyp_21262 h_step_hyp_42214 K _ _ p j₀ a b l θ T x₁ h_step_hyp_49506 hp prop_fld_1748 hπ hT h₁ hₗ h_step_hyp_53306
  obtain ⟨φ, hφ⟩ := h_step_hyp_32700 K p j₀ a b l θ T x₁ h_step_hyp_49506 hp prop_fld_1748 hπ hT h₁ hₗ h_step_hyp_53306
  exact ⟨coeff 1 φ, φ, h_step_hyp_21262 K p j₀ a b l θ T x₁ h_step_hyp_49506 φ hp prop_fld_1748 hπ hT h₁ hₗ h_step_hyp_53306 hφ,
    h_step_hyp_42214 K p j₀ a b l θ T x₁ h_step_hyp_49506 φ hp prop_fld_1748 hπ hT h₁ hₗ h_step_hyp_53306 hφ, hφ.2⟩

end Corollaries
