import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_8370 : PolynomialRingsNs1688 := by
  intro hP hM hN hS hG hL L Ω F _ _ _ _ _ _ t ht hg C hg' hV p hp h_eq_hyp_8302
  obtain ⟨hka, hde, h_deg_eq_hyp_4, -⟩ := hN L Ω F t ht hg C
  obtain ⟨-, -, IsPolyCoeffNatDegLePred6⟩ := hM L Ω F t ht hg C
  obtain ⟨-, θ, -, -, hs, -⟩ := hP Ω F C.X
  obtain ⟨j, hj, c, hc, hF⟩ := hS Ω F C.X (hs hV) (10 ^ 6) (by omega)
  suffices h : integrable_integral_eq_of_tendsto_lem p ≤ (1 + 1 / 1000) * C.matrixLinearDef_800 by linarith [div_nonneg hde (by norm_num : (0 : ℝ) ≤ 1000)]
  refine hL (integrable_integral_eq_of_tendsto_lem p) C.matrixLinearDef_800 C.la (4 * genus Ω F ^ 2) j c hka hj fun ε hε => ?_
  obtain ⟨c', hc'⟩ := h_deg_eq_hyp_4 ε hε
  refine ⟨2 * |c'|, fun n => ?_⟩
  refine (hG L Ω F t ht hg C p hp h_eq_hyp_8302 (12 * n + c) (12 * n + 24) (n * j) _ _ (by omega) (by omega) (hF n)
    (hc' _ (by push_cast; omega)) (hc' _ (by push_cast; omega))).trans (add_le_add (le_of_eq ?_) ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [IsPolyCoeffNatDegLePred6 _ (by push_cast; omega)]
    push_cast
    ring
  · push_cast
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (by positivity)
    · have : (0 : ℝ) ≤ ε * (24 * n + c + 24) := by positivity
      nlinarith [neg_abs_le c']
    · nlinarith [le_abs_self c']

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
