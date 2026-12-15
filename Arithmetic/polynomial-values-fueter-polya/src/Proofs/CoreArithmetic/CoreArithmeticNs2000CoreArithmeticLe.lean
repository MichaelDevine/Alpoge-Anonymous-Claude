module
public import Proofs.CoreArithmetic.CoreArithmeticNs2000CoreArithmeticNs336

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000

namespace CoreArithmeticNs3978

theorem core_arithmetic_le_lem_1786 {Ω Ω' e Δ Δ' : ℝ} (h : Ω + e ≤ Δ) (h' : Ω' + e ≤ Δ') (hΔ : 0 ≤ Δ) (h_step_hyp_55418 : 0 ≤ Δ') :
    max 0 (Ω - Ω') ≤ Δ + Δ' - Ω' - e :=
  max_le (by linarith) (by linarith)

end CoreArithmeticNs3978

theorem sum_le_lem_62 : CoreArithmeticNs3978 := by
  intro W _ wt Ω Ω' e Δ Δ' A hwt _ h_step_hyp_31450 h h' hΔ h_step_hyp_55418 hA
  have hle : ∑ w, wt w * max 0 (Ω w - Ω' w) ≤ ∑ w, wt w * (Δ w + Δ' w - Ω' w - e w) :=
    Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (CoreArithmeticNs3978.core_arithmetic_le_lem_1786 (h w) (h' w) (hΔ w) (h_step_hyp_55418 w)) (hwt w)
  have hsplit : ∑ w, wt w * (Δ w + Δ' w - Ω' w - e w) =
      ∑ w, wt w * Δ w + ∑ w, wt w * Δ' w - ∑ w, wt w * Ω' w - ∑ w, wt w * e w := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

end Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000
