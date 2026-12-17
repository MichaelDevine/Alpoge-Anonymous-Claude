import Mathlib
import Proofs.Derivation.DerivationMvpolyPoly28

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.I.AuxNs4471

open Metric

def complexDerivDistDef_11 : Prop :=
  ∀ (f : ℂ → ℂ) (K : ℝ), DifferentiableOn ℂ f AuxNs14 → (∀ u ∈ AuxNs14, f (u + 1) = f u) →
    (∀ u ∈ AuxNs14, |u.re| ≤ 1 → ‖f u‖ ≤ K) →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ ∀ u ∈ AuxNs14, g (aux_sym_2758 u) = f u

end aux_sym_1422.I.AuxNs4471
