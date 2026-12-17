import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3

namespace AuxNs288
namespace Core

open Complex

def complexNormExpDef_14 (F : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))

noncomputable def complex_sum_aux (F : ℂ → ℂ) (g : ℂ → ℂ) : ℂ :=
  ∑' ρ : {ρ : ℂ // F ρ = 0}, (analyticOrderNatAt F (ρ : ℂ) : ℂ) * g ρ

noncomputable def complexSumDef_42 (F : ℂ → ℂ) (g : ℂ → ℝ) : ℝ :=
  ∑' ρ : {ρ : ℂ // F ρ = 0}, (analyticOrderNatAt F (ρ : ℂ) : ℝ) * g ρ

noncomputable def auxDef_2695 (x t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else if t ≤ 2 then (x - 2) * (t - 1) else if t ≤ x then x - t else 0

noncomputable def integralComplexDef_3 (x : ℝ) (s : ℂ) : ℂ :=
  ∫ t in (1 : ℝ)..x, ((auxDef_2695 x t : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)

end Core
end AuxNs288
