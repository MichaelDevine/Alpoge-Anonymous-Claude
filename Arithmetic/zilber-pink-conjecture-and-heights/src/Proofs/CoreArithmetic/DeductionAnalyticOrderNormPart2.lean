import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.CoreArithmetic.DeductionExpNormExists
import Proofs.CoreArithmetic.DeductionAnalyticOrderNorm
import Proofs.CoreArithmetic.DeductionNormEqSum
import Proofs.CoreArithmetic.DeductionCardDvd

namespace Deduction
namespace Core

open Complex

theorem analytic_order_norm_eq_zero_of_diff_lem_6 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : IsExpNormExistsPred18 F) (s₀ : ℂ)
    (h₀ : F s₀ ≠ 0) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
  obtain ⟨K, hK⟩ := CoreArithmeticNs140.analytic_order_norm_eq_zero_of_diff_lem_4 F hF hG s₀ h₀
  refine CoreArithmeticNs140.norm_eq_of_sum_lem_4 (fun ρ : {ρ : ℂ // F ρ = 0} => (ρ : ℂ))
    (fun ρ => (analyticOrderNatAt F (ρ : ℂ) : ℝ)) (fun _ => Nat.cast_nonneg _) K ?_
  intro R hR T hT
  have h := hK R hR (T.map ⟨Subtype.val, Subtype.val_injective⟩) (by
    intro ρ hρ
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hρ
    obtain ⟨x, hx, rfl⟩ := hρ
    exact ⟨x.2, hT x hx⟩)
  simpa [Finset.sum_map] using h

theorem analytic_order_eq_zero_of_diff_norm_lem (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : IsExpNormExistsPred18 F) (s₀ : ℂ)
    (h₀ : F s₀ ≠ 0) (g : ℂ → ℂ) (K : ℝ)
    (hg : ∀ ρ : ℂ, F ρ = 0 → ‖g ρ‖ ≤ K * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ))) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} => (analyticOrderNatAt F (ρ : ℂ) : ℂ) * g ρ) := by
  have hs := analytic_order_norm_eq_zero_of_diff_lem_6 F hF hG s₀ h₀
  refine Summable.of_norm_bounded (hs.mul_left K) (fun ρ => ?_)
  rw [norm_mul, Complex.norm_natCast]
  calc (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖g ρ‖
      ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (K * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hg ρ ρ.2) (Nat.cast_nonneg _)
    _ = K * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by ring

theorem core_arithmetic_eq_of_diff_lem (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : IsExpNormExistsPred18 F)
    (s s₀ : ℂ) (hs : F s ≠ 0) (hs₀ : F s₀ ≠ 0) :
    logDeriv F s - logDeriv F s₀ = analyticOrderSumDef F (fun ρ => 1 / (s - ρ) - 1 / (s₀ - ρ)) := by
  exact CoreArithmeticNs140.core_arithmetic_eq_of_diff_lem_4 F hF hG s s₀ hs hs₀

end Core
end Deduction
