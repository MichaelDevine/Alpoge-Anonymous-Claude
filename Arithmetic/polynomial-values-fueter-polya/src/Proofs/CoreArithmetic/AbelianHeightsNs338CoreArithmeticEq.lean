module
public import Proofs.CoreArithmetic.CoreArithmeticNs2110CoreArithmeticEq
public import Proofs.TorusFourier.AbelianHeightsNs338MultiTorusFourier

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.AbelianHeightsNs338
open Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110

theorem core_arithmetic_eq_lem_16156 (hQ : IsCoreArithmeticLePred70) (hD : CoreArithmeticNs126) (hC : IsConvexMeasureExistsPred) (hS : CoreArithmeticNs1814) (hT : IsCoreArithmeticLePred322)
    (hU : IsCoreArithmeticLePred432) (hN : CoreArithmeticNs3396) (hL : TorusFourierNs24) (C : ℝ → ℝ) (hP : IsNcardAbsNeZeroPred C) :
    IsNormIntegralLePred2 (fun ε => 3 + 3 * C ε * 4 ^ ε) := by
  have hE := core_arithmetic_eq_lem_12906 hQ hD hC hS hT hU C hP
  exact hL _ (hN _ hE) hE

end Arithmetic2.TorusFourierNs28.AbelianHeightsNs338
