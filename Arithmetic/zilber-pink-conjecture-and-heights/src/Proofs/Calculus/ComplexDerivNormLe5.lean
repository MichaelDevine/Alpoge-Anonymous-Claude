import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Integration.IntegralComplexNorm2
import Proofs.Calculus.ComplexDerivNormEqZero
import Proofs.Norm.ComplexNormLogEq

namespace AuxNs288
namespace Core
namespace ComplexDerivNs2

open Complex

theorem norm_le_of_complex_lem_67 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : complexNormExpDef_14 F) (s₀ : ℂ)
    (h₀ : F s₀ ≠ 0) (f : ℂ → ℂ) (K : ℝ)
    (hf : ∀ ρ : ℂ, F ρ = 0 → ‖f ρ‖ ≤ K * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ))) :
    ‖complex_sum_aux F f‖ ≤ complexSumDef_42 F (fun ρ => ‖f ρ‖) := by
  have hsum := complex_norm_eq_zero_of_deriv_lem_5 F hF hG s₀ h₀
  have hn : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      ‖(analyticOrderNatAt F (ρ : ℂ) : ℂ) * f ρ‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ρ => ?_)
      (hsum.mul_left (max K 0))
    rw [norm_mul, Complex.norm_natCast]
    have h1 := hf ρ ρ.2
    have hp : (0 : ℝ) ≤ (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ)) := by positivity
    have h2 : K * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ)) ≤
        max K 0 * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hp
    calc (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖f ρ‖
        ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (max K 0 * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg _)
      _ = max K 0 * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
          ring
  unfold complex_sum_aux complexSumDef_42
  refine (norm_tsum_le_tsum_norm hn).trans (le_of_eq ?_)
  congr 1
  ext ρ
  rw [norm_mul, Complex.norm_natCast]

theorem eq_of_complex_deriv_lem_22 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : complexNormExpDef_14 F) (s₀ : ℂ)
    (h₀ : F s₀ ≠ 0) (f g : ℂ → ℂ) (K : ℝ) (r : ℂ)
    (hf : ∀ ρ : ℂ, F ρ = 0 → ‖f ρ‖ ≤ K * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)))
    (hg : ∀ ρ : ℂ, F ρ = 0 → ‖g ρ‖ ≤ K * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ))) :
    (complex_sum_aux F f - complex_sum_aux F g) / r = complex_sum_aux F (fun ρ => (f ρ - g ρ) / r) := by
  unfold complex_sum_aux
  have h1 := complex_eq_zero_of_deriv_norm_lem F hF hG s₀ h₀ f K hf
  have h2 := complex_eq_zero_of_deriv_norm_lem F hF hG s₀ h₀ g K hg
  rw [← h1.tsum_sub h2, ← tsum_div_const]
  congr 1
  ext ρ
  ring

theorem norm_le_of_complex_lem_91 (y : ℝ) (hy : 2 ≤ y) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ‖integralComplexDef_3 y ρ‖ ≤ 9 * (y ^ (3 / 2 : ℝ) + 4 * y) * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) := by
  have hb := norm_le_of_complex_lem_172 y hy ρ hρ
  have aux_sym_1930 : (1 / 2 : ℝ) ≤ ‖ρ‖ := by rw [← hρ]; exact Complex.re_le_norm ρ
  have hsq : ‖ρ‖ ^ 2 ≤ ‖ρ + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
    rw [hρ]
    nlinarith
  have hm : ‖ρ‖ ≤ ‖ρ + 1‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
  have hA : 0 ≤ y ^ (3 / 2 : ℝ) + 4 * y := by
    have : 0 ≤ y ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  have hpos : 0 < (1 + ‖ρ‖) ^ 2 / 9 := by positivity
  have hden : (1 + ‖ρ‖) ^ 2 / 9 ≤ ‖ρ * (ρ + 1)‖ := by
    rw [norm_mul]
    nlinarith [norm_nonneg ρ]
  have h1 : (y ^ (3 / 2 : ℝ) + 4 * y) / ‖ρ * (ρ + 1)‖ ≤
      (y ^ (3 / 2 : ℝ) + 4 * y) / ((1 + ‖ρ‖) ^ 2 / 9) :=
    div_le_div_of_nonneg_left hA hpos hden
  have hbase : (1 : ℝ) ≤ 1 + ‖ρ‖ := by linarith [norm_nonneg ρ]
  have h2 : (1 + ‖ρ‖) ^ (-(2 : ℝ)) ≤ (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by norm_num)
  have h3 : (1 + ‖ρ‖) ^ (-(2 : ℝ)) = ((1 + ‖ρ‖) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by linarith), Real.rpow_two]
  have h4 : (y ^ (3 / 2 : ℝ) + 4 * y) / ((1 + ‖ρ‖) ^ 2 / 9) =
      9 * (y ^ (3 / 2 : ℝ) + 4 * y) * (1 + ‖ρ‖) ^ (-(2 : ℝ)) := by
    rw [h3]
    field_simp
  calc ‖integralComplexDef_3 y ρ‖ ≤ _ := hb
    _ ≤ _ := h1
    _ = _ := h4
    _ ≤ 9 * (y ^ (3 / 2 : ℝ) + 4 * y) * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)

end ComplexDerivNs2
end Core
end AuxNs288
