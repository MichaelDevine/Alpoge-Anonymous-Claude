import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.CoreArithmetic.DeductionExpNormExists
import Proofs.ComplexAnalytic.DeductionAnalyticOrderNe

namespace Deduction
namespace Core
namespace ZetaLSeriesNs40

open Complex Filter Topology Metric

private lemma analytic_order_sum_mem_of_diff_lem {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ j ∈ S, Differentiable ℂ (F j)) (s₀ : ℂ) (h₀ : ∀ j ∈ S, F j s₀ ≠ 0) (z : ℂ) :
    analyticOrderNatAt (fun s => ∏ j ∈ S, F j s) z = ∑ j ∈ S, analyticOrderNatAt (F j) z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h1 : analyticOrderAt (fun _ : ℂ => (1 : ℂ)) z = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr one_ne_zero)
    simp [analyticOrderNatAt, h1]
  | insert a S ha ih =>
    have hFa : Differentiable ℂ (F a) := hF a (Finset.mem_insert_self a S)
    have h_mem_hyp_3848 : ∀ j ∈ S, Differentiable ℂ (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have h_ne_zero_hyp_1128 : F a s₀ ≠ 0 := h₀ a (Finset.mem_insert_self a S)
    have h_ne_zero_hyp_1898 : ∀ j ∈ S, F j s₀ ≠ 0 := fun j hj => h₀ j (Finset.mem_insert_of_mem hj)
    have h_eq_hyp_4996 : Differentiable ℂ (fun s => ∏ j ∈ S, F j s) := by
      intro s
      exact DifferentiableAt.fun_finsetProd (fun j hj => h_mem_hyp_3848 j hj s)
    have hP0 : (fun s => ∏ j ∈ S, F j s) s₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr h_ne_zero_hyp_1898
    have h_eq_hyp_9734 : (fun s => ∏ j ∈ insert a S, F j s) = F a * (fun s => ∏ j ∈ S, F j s) := by
      funext s
      simp [Finset.prod_insert ha]
    rw [h_eq_hyp_9734, analyticOrderNatAt_mul (hFa.analyticAt z) (h_eq_hyp_4996.analyticAt z)
      (Deduction.Core.CoreArithmeticNs140.analytic_order_ne_lem (F a) hFa s₀ h_ne_zero_hyp_1128 z)
      (Deduction.Core.CoreArithmeticNs140.analytic_order_ne_lem _ h_eq_hyp_4996 s₀ hP0 z), ih h_mem_hyp_3848 h_ne_zero_hyp_1898, Finset.sum_insert ha]

private lemma analytic_order_supp_abs_eq_zero_lem (F : ℂ → ℂ) (g : ℂ → ℝ) :
    Function.support (fun ρ : ℂ => (analyticOrderNatAt F ρ : ℝ) * g ρ) ⊆ {ρ | F ρ = 0} := by
  intro ρ hρ
  by_contra h
  apply hρ
  have h0 : analyticOrderAt F ρ = 0 := analyticOrderAt_eq_zero.mpr (Or.inr h)
  simp [analyticOrderNatAt, h0]

theorem sum_prod_mem_of_analytic_order_diff_lem {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ j ∈ S, Differentiable ℂ (F j)) (s₀ : ℂ) (h₀ : ∀ j ∈ S, F j s₀ ≠ 0) (g : ℂ → ℝ)
    (hg : ∀ j ∈ S, Summable (fun ρ : {ρ : ℂ // F j ρ = 0} =>
      (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) * g ρ)) :
    analyticOrderSumDef_2 (fun s => ∏ j ∈ S, F j s) g = ∑ j ∈ S, analyticOrderSumDef_2 (F j) g := by
  classical
  have hsum : ∀ j ∈ S, Summable (fun ρ : ℂ => (analyticOrderNatAt (F j) ρ : ℝ) * g ρ) := by
    intro j hj
    have h1 := (summable_subtype_iff_indicator (s := {ρ | F j ρ = 0})
      (f := fun ρ : ℂ => (analyticOrderNatAt (F j) ρ : ℝ) * g ρ)).mp (by exact hg j hj)
    rwa [Set.indicator_eq_self.mpr (analytic_order_supp_abs_eq_zero_lem (F j) g)] at h1
  have matrix_linear_eq_lem_4026 : ∀ j ∈ S, analyticOrderSumDef_2 (F j) g = ∑' ρ : ℂ, (analyticOrderNatAt (F j) ρ : ℝ) * g ρ := by
    intro j _
    unfold analyticOrderSumDef_2
    exact tsum_subtype_eq_of_support_subset (s := {ρ | F j ρ = 0})
      (analytic_order_supp_abs_eq_zero_lem (F j) g)
  have hP : analyticOrderSumDef_2 (fun s => ∏ j ∈ S, F j s) g = ∑' ρ : ℂ,
      (analyticOrderNatAt (fun s => ∏ j ∈ S, F j s) ρ : ℝ) * g ρ := by
    unfold analyticOrderSumDef_2
    exact tsum_subtype_eq_of_support_subset (s := {ρ | (fun s => ∏ j ∈ S, F j s) ρ = 0})
      (analytic_order_supp_abs_eq_zero_lem _ g)
  rw [hP]
  have h_integral_hyp_50 : (fun ρ : ℂ => (analyticOrderNatAt (fun s => ∏ j ∈ S, F j s) ρ : ℝ) * g ρ) =
      fun ρ => ∑ j ∈ S, (analyticOrderNatAt (F j) ρ : ℝ) * g ρ := by
    funext ρ
    rw [analytic_order_sum_mem_of_diff_lem S F hF s₀ h₀ ρ, Nat.cast_sum, Finset.sum_mul]
  rw [h_integral_hyp_50, Summable.tsum_finsetSum hsum]
  exact Finset.sum_congr rfl (fun j hj => (matrix_linear_eq_lem_4026 j hj).symm)

end ZetaLSeriesNs40
end Core
end Deduction
