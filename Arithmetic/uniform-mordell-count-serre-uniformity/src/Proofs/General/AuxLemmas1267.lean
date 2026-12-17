module
public import Proofs.Derivation.DerivationPowerSeriesRingHom
public import Proofs.MvPolynomial.MvpolyPowerSeriesMatrixEq
public import Proofs.MvPolynomial.MvpolyPolyPowerSeries13
public import Proofs.PowerSeries.PowerSeriesComplexAnalyticEqZero
public import Proofs.Polynomial.PolyPowerSeriesMatrix5

namespace AuxNs3019

public theorem aux_lem_3252 : powerSeriesComplexDef_2 :=
  fun _ hj _ _ _ hu h₁ h₂ ↦ aux_sym_7580 hj hu h₁ h₂

public theorem aux_lem_10814 : complexAnalyticDerivDef_3 :=
  fun _ _ _ hψ h0 h1 h_step_51180 ↦ aux_sym_2385 hψ h0 h1 h_step_51180

public theorem aux_lem_20792 : mvpolyComplexAnalyticDef_6 :=
  fun _ _ _ hψ h ↦ aux_sym_4201 hψ h

public theorem aux_lem_12089 : mvpolyPrimeComplexDef :=
  fun _ _ _ _ _ _ _ hp aux_sym_6395 hA h_step_13602 h ↦ aux_sym_2865 hp aux_sym_6395 hA h_step_13602 h

public theorem aux_lem_17127 : complexAnalyticDerivDef_9 :=
  fun _ _ _ _ _ _ he hζ hg hg0 hg1 hR h_step_12408 hM aux_sym_7333 h_step_52882 h_step_14193 ↦
    complex_analytic_eq_zero_lem_4 he hζ hg hg0 hg1 hR h_step_12408 hM aux_sym_7333 h_step_52882 h_step_14193

public theorem aux_lem_29648 : primeComplexAnalyticDef :=
  fun _ _ _ hp hu ↦ aux_sym_8478 hp hu

end AuxNs3019
