module
public import Proofs.CoreArithmetic.AbelianHeightsNs338CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs406CardAbsExists

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs406
open Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110

theorem core_arithmetic_eq_lem_24504 (hQ : IsCoreArithmeticLePred70) (hD : CoreArithmeticNs126) (hC : IsConvexMeasureExistsPred) (hS : CoreArithmeticNs1814)
    (hT : IsCoreArithmeticLePred322) (hU : IsCoreArithmeticLePred432) (hP : CombinatoricsGraphNs550) (hM : CoreArithmeticNs664) (K : ℕ → ℕ)
    (hK : IsCardAbsExistsPred14 K) :
    IsNormSumLePred fun n => ⌈3 + 3 * (K ⌈1 / (1 / ((n : ℝ) + 1))⌉₊ : ℝ) * 4 ^ (1 / ((n : ℝ) + 1))⌉₊ :=
  hM _ (core_arithmetic_eq_lem_12906 hQ hD hC hS hT hU _ (hP K hK))

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs406
