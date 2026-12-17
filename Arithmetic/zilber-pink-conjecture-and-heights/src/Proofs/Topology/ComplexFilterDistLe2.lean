import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Calculus.ComplexDerivNorm8
import Proofs.Integration.IntegralComplexNorm2
import Proofs.Calculus.ComplexDerivNormEqZero
import Proofs.Complex.ComplexLog2
import Proofs.Norm.ComplexNormExpLe5
import Proofs.Calculus.ComplexDerivFilterMem

namespace AuxNs288
namespace Core
namespace AuxNs4514

open Complex Filter Topology Metric

private lemma aux_sym_4068 (u : ℝ) :
    1 / (1 + u ^ 2) ≤ 3 / 2 * (((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + u ^ 2)) := by
  have hu : 0 ≤ u ^ 2 := sq_nonneg u
  have e : ((2 : ℝ) - 1 / 2) = 3 / 2 := by norm_num
  rw [e, div_le_iff₀ (by positivity)]
  rw [show (3 : ℝ) / 2 * (3 / 2 / ((3 / 2) ^ 2 + u ^ 2)) * (1 + u ^ 2)
      = (9 / 4) * (1 + u ^ 2) / ((3 / 2) ^ 2 + u ^ 2) by ring]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private lemma aux_le_lem_6147 (u : ℝ) :
    ((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + u ^ 2) ≤ 3 / 2 * (1 / (1 + u ^ 2)) := by
  have hu : 0 ≤ u ^ 2 := sq_nonneg u
  have e : ((2 : ℝ) - 1 / 2) = 3 / 2 := by norm_num
  rw [e, div_le_iff₀ (by positivity)]
  rw [show (3 : ℝ) / 2 * (1 / (1 + u ^ 2)) * ((3 / 2) ^ 2 + u ^ 2)
      = (3 / 2) * ((3 / 2) ^ 2 + u ^ 2) / (1 + u ^ 2) by ring]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private lemma aux_le_lem_2847 (u : ℝ) :
    0 ≤ ((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + u ^ 2) := by
  have e : ((2 : ℝ) - 1 / 2) = 3 / 2 := by norm_num
  rw [e]; positivity

private lemma le_of_complex_lem_80 (F : ℂ → ℂ) (t : ℝ) :
    complexSumDef_42 F (fun ρ => 1 / (1 + (ρ.im - t) ^ 2)) ≤
      3 / 2 * complexSumDef_42 F (fun ρ => ((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + (ρ.im - t) ^ 2)) := by
  unfold complexSumDef_42
  by_cases hs : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (1 + ((ρ : ℂ).im - t) ^ 2)))
  · have aux_sym_4074 : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
        (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
          (((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + ((ρ : ℂ).im - t) ^ 2))) := by
      refine (hs.mul_left (3 / 2)).of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_)
      · exact mul_nonneg (Nat.cast_nonneg _) (aux_le_lem_2847 _)
      · have h := aux_le_lem_6147 ((ρ : ℂ).im - t)
        have hn : (0 : ℝ) ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
        calc (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
              (((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + ((ρ : ℂ).im - t) ^ 2))
            ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (3 / 2 * (1 / (1 + ((ρ : ℂ).im - t) ^ 2))) :=
              mul_le_mul_of_nonneg_left h hn
          _ = 3 / 2 * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (1 + ((ρ : ℂ).im - t) ^ 2))) := by
              ring
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun ρ => ?_) hs (aux_sym_4074.mul_left _)
    have h := aux_sym_4068 ((ρ : ℂ).im - t)
    have hn : (0 : ℝ) ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
    calc (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (1 + ((ρ : ℂ).im - t) ^ 2))
        ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
            (3 / 2 * (((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + ((ρ : ℂ).im - t) ^ 2))) :=
          mul_le_mul_of_nonneg_left h hn
      _ = 3 / 2 * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) *
            (((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + ((ρ : ℂ).im - t) ^ 2))) := by ring
  · rw [tsum_eq_zero_of_not_summable hs]
    refine mul_nonneg (by norm_num) (tsum_nonneg fun ρ => ?_)
    exact mul_nonneg (Nat.cast_nonneg _) (aux_le_lem_2847 _)

private lemma aux_sym_5917 (c : ℕ → ℂ) (m a b : ℕ) (Q t : ℝ) (hQ : 1 ≤ Q)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ ((a + b : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt n) :
    3 / 2 * (complexLogDef_8 m a b Q (((2 : ℝ) : ℂ) + (t : ℂ) * I) -
        LSeries c (((2 : ℝ) : ℂ) + (t : ℂ) * I)).re ≤
      Real.log Q + 3 * ((a + b + m : ℕ) : ℝ) * (1 + Real.log (|t| + 2)) := by
  set s : ℂ := ((2 : ℝ) : ℂ) + (t : ℂ) * I with h_step_18713
  have hsre : s.re = 2 := by simp [s]
  have h_step_46083 : s.im = t := by simp [s]
  have h1 : (1 / s).re ≤ 1 / 2 := by
    have hn : Complex.normSq s = 4 + t ^ 2 := by
      rw [Complex.normSq_apply, hsre, h_step_46083]; ring
    rw [one_div, Complex.inv_re, hn, hsre, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg t]
  have h2 : (1 / (s - 1)).re ≤ 1 := by
    have aux_sym_8919 : (s - 1).re = 1 := by simp [s]; norm_num
    have aux_sym_6739 : (s - 1).im = t := by simp [s]
    have hn : Complex.normSq (s - 1) = 1 + t ^ 2 := by
      rw [Complex.normSq_apply, aux_sym_8919, aux_sym_6739]; ring
    rw [one_div, Complex.inv_re, hn, aux_sym_8919, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg t]
  have hg1 : (logDeriv Gammaℝ s).re ≤ Real.log (|t| + 2) / 2 :=
    complex_log_le_lem_2 2 t le_rfl (by norm_num)
  have hg2 : (logDeriv Gammaℝ (s + 1)).re ≤ Real.log (|t| + 2) / 2 := by
    have e : s + 1 = ((3 : ℝ) : ℂ) + (t : ℂ) * I := by
      rw [h_step_18713]; push_cast; ring
    rw [e]
    exact complex_log_le_lem_2 3 t (by norm_num) le_rfl
  have hL : ‖LSeries c s‖ ≤ 1.1 * ((a + b : ℕ) : ℝ) :=
    norm_le_of_complex_lem_69 c _ hc s (by rw [hsre])
  have h_step_25106 : -(LSeries c s).re ≤ ‖LSeries c s‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have hG : (complexLogDef_8 m a b Q s).re =
      (m : ℝ) * ((1 / s).re + (1 / (s - 1)).re) + Real.log Q / 2 +
        (a : ℝ) * (logDeriv Gammaℝ s).re + (b : ℝ) * (logDeriv Gammaℝ (s + 1)).re := by
    simp only [complexLogDef_8, Complex.add_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero, Complex.div_ofNat_re, Complex.ofReal_re]
  have h_step_6634 : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have h_step_15171 : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hm' : (m : ℝ) * ((1 / s).re + (1 / (s - 1)).re) ≤ (m : ℝ) * (3 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hm
  have ha' : (a : ℝ) * (logDeriv Gammaℝ s).re ≤ (a : ℝ) * (Real.log (|t| + 2) / 2) :=
    mul_le_mul_of_nonneg_left hg1 ha
  have hb' : (b : ℝ) * (logDeriv Gammaℝ (s + 1)).re ≤ (b : ℝ) * (Real.log (|t| + 2) / 2) :=
    mul_le_mul_of_nonneg_left hg2 hb
  rw [Complex.sub_re, hG]
  push_cast at hL ⊢
  nlinarith [mul_nonneg hm h_step_15171, mul_nonneg ha h_step_15171, mul_nonneg hb h_step_15171]

theorem log_sum_le_of_complex_lem_2 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, complexDerivNormDef_18 (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : auxDef_214 (fun s => ∏ j ∈ S, F j s)) (t : ℝ) :
    ∑ j ∈ S, complexSumDef_42 (F j) (fun ρ => 1 / (1 + (ρ.im - t) ^ 2)) ≤
      ∑ j ∈ S, (Real.log (Q j) + 3 * ((a j + b j + m j : ℕ) : ℝ) * (1 + Real.log (|t| + 2))) := by
  have aux_sym_8526 := complex_sum_mem_of_finset_lem_2 S F c m a b Q hF hsym 2 t one_lt_two
  calc ∑ j ∈ S, complexSumDef_42 (F j) (fun ρ => 1 / (1 + (ρ.im - t) ^ 2))
      ≤ ∑ j ∈ S, 3 / 2 * complexSumDef_42 (F j)
          (fun ρ => ((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + (ρ.im - t) ^ 2)) :=
        Finset.sum_le_sum fun j _ => le_of_complex_lem_80 (F j) t
    _ = 3 / 2 * ∑ j ∈ S, complexSumDef_42 (F j)
          (fun ρ => ((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + (ρ.im - t) ^ 2)) := by
        rw [Finset.mul_sum]
    _ = 3 / 2 * ∑ j ∈ S, (complexLogDef_8 (m j) (a j) (b j) (Q j) (((2 : ℝ) : ℂ) + (t : ℂ) * I) -
          LSeries (c j) (((2 : ℝ) : ℂ) + (t : ℂ) * I)).re := by
        rw [aux_sym_8526]
    _ = ∑ j ∈ S, 3 / 2 * (complexLogDef_8 (m j) (a j) (b j) (Q j) (((2 : ℝ) : ℂ) + (t : ℂ) * I) -
          LSeries (c j) (((2 : ℝ) : ℂ) + (t : ℂ) * I)).re := by
        rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun j hj =>
        aux_sym_5917 (c j) (m j) (a j) (b j) (Q j) t (hF j hj).2.2.2.1 (hF j hj).2.2.2.2.1

end AuxNs4514
end Core
end AuxNs288
