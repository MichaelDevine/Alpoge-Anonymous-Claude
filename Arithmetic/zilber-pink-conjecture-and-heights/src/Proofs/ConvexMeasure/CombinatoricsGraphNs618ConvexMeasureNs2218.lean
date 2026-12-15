module
public import Mathlib
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart55

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs444
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

def ConvexMeasureNs2218 (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ C : ℝ, ∀ μ, |f μ| ≤ C

variable {f g : ℝ → ℝ}

theorem ConvexMeasureNs2218.add (hf : ConvexMeasureNs2218 f) (hg : ConvexMeasureNs2218 g) : ConvexMeasureNs2218 (fun μ => f μ + g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  exact ⟨hf.add hg, C + D, fun μ => (abs_add_le _ _).trans (add_le_add (hC μ) (hD μ))⟩

theorem ConvexMeasureNs2218.core_arithmetic_prop_lem_12 (hf : ConvexMeasureNs2218 f) (hg : ConvexMeasureNs2218 g) : ConvexMeasureNs2218 (fun μ => f μ - g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.sub hg, C + D, fun μ => ?_⟩
  show |f μ - g μ| ≤ C + D
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add (hC μ) (by rw [abs_neg]; exact hD μ))

theorem ConvexMeasureNs2218.mul (hf : ConvexMeasureNs2218 f) (hg : ConvexMeasureNs2218 g) : ConvexMeasureNs2218 (fun μ => f μ * g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.mul hg, C * D, fun μ => ?_⟩
  show |f μ * g μ| ≤ C * D
  rw [abs_mul]
  exact mul_le_mul (hC μ) (hD μ) (abs_nonneg _) ((abs_nonneg _).trans (hC μ))

theorem ConvexMeasureNs2218.sum_mem_lem_8 (hf : ConvexMeasureNs2218 f) (c : ℝ) : ConvexMeasureNs2218 (fun μ => c * f μ) :=
  ConvexMeasureNs2218.mul ⟨measurable_const, |c|, fun _ => le_rfl⟩ hf

theorem ConvexMeasureNs2218.core_arithmetic_prop_lem_8 {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, ConvexMeasureNs2218 (F i)) :
    ConvexMeasureNs2218 (fun μ => ∑ i ∈ s, F i μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨measurable_const, 0, fun μ => by simp⟩
  | insert a s ha ih =>
    have hs : ConvexMeasureNs2218 (fun μ => ∑ i ∈ s, F i μ) := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hF : ConvexMeasureNs2218 (F a) := h a (Finset.mem_insert_self a s)
    simpa [Finset.sum_insert ha] using hF.add hs

theorem ConvexMeasureNs2218.integrable_supp_eq_lem {p : ℕ} [Fact p.Prime] (hf : ConvexMeasureNs2218 f) : Integrable f (zmodDef_38 p) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun μ => by rw [Real.norm_eq_abs]; exact hC μ)

theorem convex_measure_eq_of_measurable_lem_62 {p : ℕ} {γ : ℝ → ℝ≥0} (hm : Measurable γ) {B : ℝ≥0} (hB : ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, γ μ ≤ B) :
    ConvexMeasureNs2218 (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p γ μ : ℝ)) := by
  refine ⟨(measurable_coe_nnreal_real.comp (hm.indicator measurableSet_Ioo)), B, fun μ => ?_⟩
  simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2]
  by_cases h : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p
  · rw [Set.indicator_of_mem h, NNReal.abs_eq]; exact_mod_cast hB μ h
  · simp [h]

theorem core_arithmetic_le_lem_6626 {p : ℕ} [Fact p.Prime] (hf : ConvexMeasureNs2218 f) (hg : ConvexMeasureNs2218 g) :
    (∫ μ, f μ ∂zmodDef_38 p) + ∫ μ, g μ ∂zmodDef_38 p = ∫ μ, f μ + g μ ∂zmodDef_38 p :=
  (integral_add hf.integrable_supp_eq_lem hg.integrable_supp_eq_lem).symm

theorem schemes_curves_le_lem_80 {p : ℕ} [Fact p.Prime] (hf : ConvexMeasureNs2218 f) (hg : ConvexMeasureNs2218 g) :
    (∫ μ, f μ ∂zmodDef_38 p) - ∫ μ, g μ ∂zmodDef_38 p = ∫ μ, f μ - g μ ∂zmodDef_38 p :=
  (integral_sub hf.integrable_supp_eq_lem hg.integrable_supp_eq_lem).symm

theorem core_arithmetic_le_lem_102 (p : ℕ) [Fact p.Prime] (c : ℝ) (f : ℝ → ℝ) :
    c * ∫ μ, f μ ∂zmodDef_38 p = ∫ μ, c * f μ ∂zmodDef_38 p :=
  (integral_const_mul c f).symm

theorem sum_integral_mem_of_prime_lem {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, ConvexMeasureNs2218 (F i)) :
    ∑ i ∈ s, ∫ μ, F i μ ∂zmodDef_38 p = ∫ μ, ∑ i ∈ s, F i μ ∂zmodDef_38 p :=
  (integral_finset_sum s fun i hi => (h i hi).integrable_supp_eq_lem).symm

end AnalyticZeroFree.ConvexMeasureNs444
