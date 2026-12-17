import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Calculus.ComplexDerivNorm8
import Proofs.Integration.IntegralComplexNorm2
import Proofs.Calculus.ComplexDerivNormEqZero
import Proofs.Calculus.ComplexDerivFilterEqZero4
import Proofs.Calculus.ComplexDerivFilterEqZero5
import Proofs.Topology.ComplexFilterDistLe
import Proofs.Calculus.ComplexDerivFilterEq3
import Proofs.Norm.ComplexNormExpLe5

namespace AuxNs288
namespace Core
namespace AuxNs4514

open Complex Filter Topology Metric

theorem complex_sum_mem_of_finset_lem_2 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, complexDerivNormDef_18 (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : auxDef_214 (fun s => ∏ j ∈ S, F j s)) (σ t : ℝ) (hσ : 1 < σ) :
    ∑ j ∈ S, complexSumDef_42 (F j) (fun ρ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (ρ.im - t) ^ 2)) =
      ∑ j ∈ S, (complexLogDef_8 (m j) (a j) (b j) (Q j) ((σ : ℂ) + (t : ℂ) * I) -
        LSeries (c j) ((σ : ℂ) + (t : ℂ) * I)).re := by
  classical
  set P : ℂ → ℂ := fun z => ∏ j ∈ S, F j z with h_step_45036
  have hd : ∀ j ∈ S, Differentiable ℂ (F j) := fun j hj => (hF j hj).1
  have hG : ∀ j ∈ S, complexNormExpDef_14 (F j) := fun j hj => (hF j hj).2.1
  have hz : ∀ j ∈ S, ∀ w : ℂ, F j w = 0 → w.re = 1 / 2 := fun j hj => (hF j hj).2.2.1
  have aux_sym_5417 : ∀ j ∈ S, ∀ w : ℂ, 1 < w.re →
      logDeriv (F j) w = complexLogDef_8 (m j) (a j) (b j) (Q j) w - LSeries (c j) w :=
    fun j hj => (hF j hj).2.2.2.2.2
  have h_step_28935 : Differentiable ℂ P := by
    intro w
    exact DifferentiableAt.fun_finsetProd (fun j hj => hd j hj w)
  have hPG : complexNormExpDef_14 P := prod_mem_of_complex_finset_lem_5 S F hG
  have hPz : ∀ w : ℂ, P w = 0 → w.re = 1 / 2 := by
    intro w hw
    obtain ⟨j, hj, h⟩ := Finset.prod_eq_zero_iff.mp hw
    exact hz j hj w h
  have aux_sym_8036 : ∀ w : ℂ, w.re ≠ 1 / 2 → P w ≠ 0 := fun w hw h => hw (hPz w h)
  obtain ⟨κ, hκ⟩ := complex_norm_ne_zero_of_deriv_lem P h_step_28935 hPG hPz
  have hP2 : P 2 ≠ 0 := aux_sym_8036 2 (by norm_num)
  have h_step_40890 : {τ : ℝ | P ((1 / 2 : ℂ) + (τ : ℂ) * I) = 0}.Countable := by
    have hinj : Function.Injective (fun τ : ℝ => (1 / 2 : ℂ) + (τ : ℂ) * I) := by
      intro x y hxy
      have := congrArg Complex.im hxy
      simpa using this
    exact (AuxNs282.eq_zero_of_complex_deriv_lem_18 P h_step_28935 2 hP2).preimage hinj
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : ℝ, P ((1 / 2 : ℂ) + (t₁ : ℂ) * I) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply Cardinal.not_countable_real
    refine h_step_40890.mono ?_
    intro τ _
    exact hcon τ
  have h_step_18868 : κ = 0 := by
    have h1 := hκ _ ht₁
    rw [complex_eq_zero_of_deriv_lem_3 P h_step_28935 hsym t₁ ht₁] at h1
    have h2 : complexSumDef_42 P (fun ρ => (((1 / 2 : ℂ) + (t₁ : ℂ) * I).re - 1 / 2) /
        ‖((1 / 2 : ℂ) + (t₁ : ℂ) * I) - ρ‖ ^ 2) = 0 := by
      unfold complexSumDef_42
      simp
    linarith
  set z : ℂ := (σ : ℂ) + (t : ℂ) * I with h_step_4499
  have h_step_1090 : z.re = σ := by simp [h_step_4499]
  have h_step_9177 : ∀ j ∈ S, F j z ≠ 0 := fun j hj h => by
    have := hz j hj z h
    rw [h_step_1090] at this
    linarith
  have h_step_858 : P z ≠ 0 := aux_sym_8036 z (by rw [h_step_1090]; linarith)
  have h_step_7688 := hκ z h_step_858
  rw [h_step_18868, zero_add] at h_step_7688
  have h_step_660 : logDeriv P z = ∑ j ∈ S, logDeriv (F j) z :=
    logDeriv_fun_prod h_step_9177 (fun j hj => hd j hj z)
  have h_step_54194 : ∀ j ∈ S,
      complexSumDef_42 (F j) (fun ρ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (ρ.im - t) ^ 2)) =
        complexSumDef_42 (F j) (fun ρ => (z.re - 1 / 2) / ‖z - ρ‖ ^ 2) := by
    intro j hj
    unfold complexSumDef_42
    refine tsum_congr (fun ρ => ?_)
    have hρ : (ρ : ℂ).re = 1 / 2 := hz j hj ρ ρ.2
    have hn : ‖z - (ρ : ℂ)‖ ^ 2 = (σ - 1 / 2) ^ 2 + ((ρ : ℂ).im - t) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, h_step_1090, hρ]
      have h_step_54447 : z.im = t := by simp [h_step_4499]
      rw [h_step_54447]
      ring
    show _ * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + ((ρ : ℂ).im - t) ^ 2)) =
      _ * ((z.re - 1 / 2) / ‖z - (ρ : ℂ)‖ ^ 2)
    rw [hn, h_step_1090]
  have hsum : ∀ j ∈ S, Summable (fun ρ : {ρ : ℂ // F j ρ = 0} =>
      (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) * (fun ρ => (z.re - 1 / 2) / ‖z - ρ‖ ^ 2) ρ) := by
    intro j hj
    have hδ : 0 < σ - 1 / 2 := by linarith
    set A : ℝ := (1 + ‖z‖) / (σ - 1 / 2) + 1 with hA
    have h_step_37854 : 0 < A := by positivity
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_)
      ((complex_norm_eq_zero_of_deriv_lem_5 (F j) (hd j hj) (hG j hj) z (h_step_9177 j hj)).mul_left ((σ - 1 / 2) * A ^ 2))
    · show 0 ≤ _ * ((z.re - 1 / 2) / ‖z - (ρ : ℂ)‖ ^ 2)
      rw [h_step_1090]
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hδ.le (by positivity))
    · have hρ : (ρ : ℂ).re = 1 / 2 := hz j hj ρ ρ.2
      have h_step_24059 : σ - 1 / 2 ≤ ‖z - (ρ : ℂ)‖ := by
        have h1 := Complex.abs_re_le_norm (z - (ρ : ℂ))
        rw [Complex.sub_re, h_step_1090, hρ, abs_of_pos hδ] at h1
        exact h1
      have h_step_54782 : ‖(ρ : ℂ)‖ ≤ ‖z‖ + ‖z - (ρ : ℂ)‖ := by
        have : (ρ : ℂ) = z - (z - (ρ : ℂ)) := by ring
        calc ‖(ρ : ℂ)‖ = ‖z - (z - (ρ : ℂ))‖ := by rw [← this]
          _ ≤ ‖z‖ + ‖z - (ρ : ℂ)‖ := norm_sub_le _ _
      have hnz : 0 ≤ ‖(ρ : ℂ)‖ := norm_nonneg _
      have hx1 : 1 ≤ 1 + ‖(ρ : ℂ)‖ := by linarith
      have hx0 : 0 < 1 + ‖(ρ : ℂ)‖ := by linarith
      have h_step_41600 : 1 + ‖(ρ : ℂ)‖ ≤ A * ‖z - (ρ : ℂ)‖ := by
        have h1 : 1 + ‖z‖ ≤ (1 + ‖z‖) / (σ - 1 / 2) * ‖z - (ρ : ℂ)‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
          exact mul_le_mul_of_nonneg_left h_step_24059 (by positivity)
        rw [hA, add_mul, one_mul]
        linarith
      have hrp : ((1 + ‖(ρ : ℂ)‖) ^ 2)⁻¹ ≤ (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ)) := by
        have := Real.rpow_le_rpow_of_exponent_le hx1 (show (-(2 : ℝ)) ≤ -(7 / 4 : ℝ) by norm_num)
        rwa [Real.rpow_neg hx0.le, Real.rpow_two] at this
      have hD0 : 0 < ‖z - (ρ : ℂ)‖ := lt_of_lt_of_le hδ h_step_24059
      have hg : (z.re - 1 / 2) / ‖z - (ρ : ℂ)‖ ^ 2 ≤
          (σ - 1 / 2) * A ^ 2 * ((1 + ‖(ρ : ℂ)‖) ^ 2)⁻¹ := by
        rw [h_step_1090, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        have h2 : (1 + ‖(ρ : ℂ)‖) ^ 2 ≤ (A * ‖z - (ρ : ℂ)‖) ^ 2 := pow_le_pow_left₀ hx0.le h_step_41600 2
        have h3 := mul_le_mul_of_nonneg_left h2 hδ.le
        have h4 : (σ - 1 / 2) * (A * ‖z - (ρ : ℂ)‖) ^ 2 =
            (σ - 1 / 2) * A ^ 2 * ‖z - (ρ : ℂ)‖ ^ 2 := by ring
        linarith
      have hN : (0 : ℝ) ≤ (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
      have hK0 : 0 ≤ (σ - 1 / 2) * A ^ 2 := by positivity
      show (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) * ((z.re - 1 / 2) / ‖z - (ρ : ℂ)‖ ^ 2) ≤
        (σ - 1 / 2) * A ^ 2 *
          ((analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ)))
      calc _ ≤ (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) *
            ((σ - 1 / 2) * A ^ 2 * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left hrp hK0)) hN
        _ = _ := by ring
  calc ∑ j ∈ S, complexSumDef_42 (F j) (fun ρ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (ρ.im - t) ^ 2))
      = ∑ j ∈ S, complexSumDef_42 (F j) (fun ρ => (z.re - 1 / 2) / ‖z - ρ‖ ^ 2) :=
        Finset.sum_congr rfl h_step_54194
    _ = complexSumDef_42 P (fun ρ => (z.re - 1 / 2) / ‖z - ρ‖ ^ 2) :=
        by
          have aux_sym_8200 := sum_prod_eq_of_complex_lem_12 S F hd z h_step_9177 (fun ρ => (z.re - 1 / 2) / ‖z - ρ‖ ^ 2) hsum
          rw [← h_step_45036] at aux_sym_8200
          exact aux_sym_8200.symm
    _ = (logDeriv P z).re := h_step_7688.symm
    _ = (∑ j ∈ S, logDeriv (F j) z).re := by rw [h_step_660]
    _ = ∑ j ∈ S, (logDeriv (F j) z).re := Complex.re_sum _ _
    _ = ∑ j ∈ S, (complexLogDef_8 (m j) (a j) (b j) (Q j) z - LSeries (c j) z).re :=
        Finset.sum_congr rfl (fun j hj => by rw [aux_sym_5417 j hj z (by rw [h_step_1090]; exact hσ)])

end AuxNs4514
end Core
end AuxNs288
