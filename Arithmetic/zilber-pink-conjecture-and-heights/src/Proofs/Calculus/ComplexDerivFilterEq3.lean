import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Integration.IntegralComplexNorm2
import Proofs.Calculus.ComplexDerivFilterNe

namespace AuxNs288
namespace Core
namespace AuxNs4514

open Complex Filter Topology Metric

private lemma sum_prod_eq_of_complex_lem_9 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ)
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
    have h_step_49295 : ∀ j ∈ S, Differentiable ℂ (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have h_step_30920 : F a s₀ ≠ 0 := h₀ a (Finset.mem_insert_self a S)
    have h_step_50716 : ∀ j ∈ S, F j s₀ ≠ 0 := fun j hj => h₀ j (Finset.mem_insert_of_mem hj)
    have h_step_28935 : Differentiable ℂ (fun s => ∏ j ∈ S, F j s) := by
      intro s
      exact DifferentiableAt.fun_finsetProd (fun j hj => h_step_49295 j hj s)
    have hP0 : (fun s => ∏ j ∈ S, F j s) s₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr h_step_50716
    have h_step_55675 : (fun s => ∏ j ∈ insert a S, F j s) = F a * (fun s => ∏ j ∈ S, F j s) := by
      funext s
      simp [Finset.prod_insert ha]
    rw [h_step_55675, analyticOrderNatAt_mul (hFa.analyticAt z) (h_step_28935.analyticAt z)
      (AuxNs288.Core.AuxNs282.ne_of_complex_lem (F a) hFa s₀ h_step_30920 z)
      (AuxNs288.Core.AuxNs282.ne_of_complex_lem _ h_step_28935 s₀ hP0 z), ih h_step_49295 h_step_50716, Finset.sum_insert ha]

private lemma complex_eq_zero_lem_11 (F : ℂ → ℂ) (g : ℂ → ℝ) :
    Function.support (fun ρ : ℂ => (analyticOrderNatAt F ρ : ℝ) * g ρ) ⊆ {ρ | F ρ = 0} := by
  intro ρ hρ
  by_contra h
  apply hρ
  have h0 : analyticOrderAt F ρ = 0 := analyticOrderAt_eq_zero.mpr (Or.inr h)
  simp [analyticOrderNatAt, h0]

theorem sum_prod_eq_of_complex_lem_12 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ j ∈ S, Differentiable ℂ (F j)) (s₀ : ℂ) (h₀ : ∀ j ∈ S, F j s₀ ≠ 0) (g : ℂ → ℝ)
    (hg : ∀ j ∈ S, Summable (fun ρ : {ρ : ℂ // F j ρ = 0} =>
      (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) * g ρ)) :
    complexSumDef_42 (fun s => ∏ j ∈ S, F j s) g = ∑ j ∈ S, complexSumDef_42 (F j) g := by
  classical
  have hsum : ∀ j ∈ S, Summable (fun ρ : ℂ => (analyticOrderNatAt (F j) ρ : ℝ) * g ρ) := by
    intro j hj
    have h1 := (summable_subtype_iff_indicator (s := {ρ | F j ρ = 0})
      (f := fun ρ : ℂ => (analyticOrderNatAt (F j) ρ : ℝ) * g ρ)).mp (by exact hg j hj)
    rwa [Set.indicator_eq_self.mpr (complex_eq_zero_lem_11 (F j) g)] at h1
  have aux_sym_3332 : ∀ j ∈ S, complexSumDef_42 (F j) g = ∑' ρ : ℂ, (analyticOrderNatAt (F j) ρ : ℝ) * g ρ := by
    intro j _
    unfold complexSumDef_42
    exact tsum_subtype_eq_of_support_subset (s := {ρ | F j ρ = 0})
      (complex_eq_zero_lem_11 (F j) g)
  have hP : complexSumDef_42 (fun s => ∏ j ∈ S, F j s) g = ∑' ρ : ℂ,
      (analyticOrderNatAt (fun s => ∏ j ∈ S, F j s) ρ : ℝ) * g ρ := by
    unfold complexSumDef_42
    exact tsum_subtype_eq_of_support_subset (s := {ρ | (fun s => ∏ j ∈ S, F j s) ρ = 0})
      (complex_eq_zero_lem_11 _ g)
  rw [hP]
  have h_step_54194 : (fun ρ : ℂ => (analyticOrderNatAt (fun s => ∏ j ∈ S, F j s) ρ : ℝ) * g ρ) =
      fun ρ => ∑ j ∈ S, (analyticOrderNatAt (F j) ρ : ℝ) * g ρ := by
    funext ρ
    rw [sum_prod_eq_of_complex_lem_9 S F hF s₀ h₀ ρ, Nat.cast_sum, Finset.sum_mul]
  rw [h_step_54194, Summable.tsum_finsetSum hsum]
  exact Finset.sum_congr rfl (fun j hj => (aux_sym_3332 j hj).symm)

end AuxNs4514
end Core
end AuxNs288
