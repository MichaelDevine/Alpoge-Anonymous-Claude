import Mathlib
import Proofs.MatrixLinear.IMatrixLinear730

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.I.CoreArithmeticNs2620

open Metric

def IsDiffOnDiffNormExistsPred8 : Prop :=
  ∀ (f : ℂ → ℂ) (K : ℝ), DifferentiableOn ℂ f MatrixLinearNs4 → (∀ u ∈ MatrixLinearNs4, f (u + 1) = f u) →
    (∀ u ∈ MatrixLinearNs4, |u.re| ≤ 1 → ‖f u‖ ≤ K) →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ ∀ u ∈ MatrixLinearNs4, g (complexAnalyticDef_42 u) = f u

end PolynomialRingsNs360.I.CoreArithmeticNs2620
