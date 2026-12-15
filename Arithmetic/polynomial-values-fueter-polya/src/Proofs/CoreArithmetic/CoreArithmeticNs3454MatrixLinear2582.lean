module
public import Proofs.MatrixLinear.CoreArithmeticNs3454CoreArithmeticNs3598
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454

namespace CoreArithmeticNs3598

theorem matrix_linear_prop_lem_2582 {k K : Type} [Field k] [Field K] [Algebra k K] {x : K}
    (hx : ∀ O : ValuationSubring K, IsArtinGaloisMemPred28 k K O → x ∈ O) : IsIntegral k x := by
  by_contra hxR
  have hx' : x ∉ (integralClosure k K).toSubring := hxR
  obtain ⟨V, h_subset_hyp_124, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx'
  exact hxV (hx V fun c => h_subset_hyp_124 (isIntegral_algebraMap (x := c)))

end CoreArithmeticNs3598

theorem core_arithmetic_eq_lem_2534 : CoreArithmeticNs3598 := by
  intro k K _ _ _ hK x hx
  exact hK.closed x (CoreArithmeticNs3598.matrix_linear_prop_lem_2582 hx).isAlgebraic

end Arithmetic2.CoreArithmeticNs3454
