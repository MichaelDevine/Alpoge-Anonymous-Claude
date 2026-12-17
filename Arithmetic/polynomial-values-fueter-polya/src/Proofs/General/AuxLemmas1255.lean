module
public import Proofs.General.AuxLemmas1246
public import Proofs.Measure.MeasureIntegralComplex15

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs4048
open aux_sym_5167.AuxNs6785.aux_sym_5642

theorem aux_lem_20926 (hQ : complexDef_111) (hD : AuxNs252) (hC : auxDef_67) (hS : AuxNs3123) (hT : complexDef_420)
    (hU : complexDef_545) (hN : AuxNs5776) (hL : AuxNs5768) (C : ℝ → ℝ) (hP : auxDef_4977 C) :
    integralComplexNormDef_4 (fun ε => 3 + 3 * C ε * 4 ^ ε) := by
  have hE := aux_lem_16727 hQ hD hC hS hT hU C hP
  exact hL _ (hN _ hE) hE

end aux_sym_5167.AuxNs6785.AuxNs4048
