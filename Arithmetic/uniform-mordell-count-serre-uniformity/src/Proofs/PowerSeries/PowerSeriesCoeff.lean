module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries

@[expose] public section

namespace AuxNs3019

open PowerSeries

theorem aux_lem_32652 : auxDef_8434 := by
  intro h_step_28819 h_step_18801 h_step_37233 K _ _ p j₀ a b l θ T x₁ h_step_43829 hp aux_sym_8215 hπ hT h₁ hₗ h_step_47203
  obtain ⟨φ, hφ⟩ := h_step_28819 K p j₀ a b l θ T x₁ h_step_43829 hp aux_sym_8215 hπ hT h₁ hₗ h_step_47203
  exact ⟨coeff 1 φ, φ, h_step_18801 K p j₀ a b l θ T x₁ h_step_43829 φ hp aux_sym_8215 hπ hT h₁ hₗ h_step_47203 hφ,
    h_step_37233 K p j₀ a b l θ T x₁ h_step_43829 φ hp aux_sym_8215 hπ hT h₁ hₗ h_step_47203 hφ, hφ.2⟩

end AuxNs3019
