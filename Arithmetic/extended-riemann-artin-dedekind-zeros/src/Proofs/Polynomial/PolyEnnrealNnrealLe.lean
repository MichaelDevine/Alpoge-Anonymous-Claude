module
public import Proofs.Polynomial.PolyMatrixEnnreal2
public import Proofs.Polynomial.PolyMatrixEnnrealLe4
public import Proofs.Measure.MeasureIntegralPolyEq4

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs1905
open aux_sym_4249 aux_sym_4249.aux_sym_10033 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {F G : K[X]} {𝔟 : AuxNs4727 M}

theorem nnreal_le_lem_5 (hFG : IsCoprime F G) (hδ : 1 ≤ aux_sym_6382 F G) (h_step_1602 : 𝔟.AuxNs586) (s : OnePoint K) (z : M.F) :
    (aux_sym_7900 s (aux_sym_6382 F G) (aux_sym_5435 (polyCoeffEvalDef_11 F G s) F G) : ℝ) * 𝔟.aux_sym_281 (aux_sym_439 (polyCoeffEvalDef_11 F G s)) z ≤
      (polyDef_86 F G (aux_sym_6382 F G) 𝔟).aux_sym_281 (aux_sym_439 s)
        ((aux_sym_7900 s (aux_sym_6382 F G) (aux_sym_5435 (polyCoeffEvalDef_11 F G s) F G) : ℝ≥0) • z) := by
  exact PolyMatrixNs30.nnreal_le_of_poly_lem
    (fun _ _ _ hFG hδ h_step_1602 hψ z => MeasureIntegralNs39.nnreal_le_lem_14 hFG hδ h_step_1602 hψ z) hFG hδ h_step_1602 s z

end aux_sym_10207.AuxNs1905
