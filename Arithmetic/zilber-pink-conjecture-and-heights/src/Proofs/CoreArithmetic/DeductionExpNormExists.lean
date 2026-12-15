import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928

namespace Deduction
namespace Core

open Complex

def IsExpNormExistsPred18 (F : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))

noncomputable def analyticOrderSumDef (F : ℂ → ℂ) (g : ℂ → ℂ) : ℂ :=
  ∑' ρ : {ρ : ℂ // F ρ = 0}, (analyticOrderNatAt F (ρ : ℂ) : ℂ) * g ρ

noncomputable def analyticOrderSumDef_2 (F : ℂ → ℂ) (g : ℂ → ℝ) : ℝ :=
  ∑' ρ : {ρ : ℂ // F ρ = 0}, (analyticOrderNatAt F (ρ : ℂ) : ℝ) * g ρ

noncomputable def IsCoreArithmeticLePred88 (x t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else if t ≤ 2 then (x - 2) * (t - 1) else if t ≤ x then x - t else 0

noncomputable def integralDef_8 (x : ℝ) (s : ℂ) : ℂ :=
  ∫ t in (1 : ℝ)..x, ((IsCoreArithmeticLePred88 x t : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)

end Core
end Deduction
