module
public import Mathlib
public import Proofs.Measure.MeasurableMeasureZmod55
import Proofs.Measure.MeasureIntegralPrimeEqZero4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs1532
open aux_sym_4249 aux_sym_4249.aux_sym_1256

def aux_sym_10922 (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ C : ℝ, ∀ μ, |f μ| ≤ C

variable {f g : ℝ → ℝ}

theorem aux_sym_10922.add (hf : aux_sym_10922 f) (hg : aux_sym_10922 g) : aux_sym_10922 (fun μ => f μ + g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  exact ⟨hf.add hg, C + D, fun μ => (abs_add_le _ _).trans (add_le_add (hC μ) (hD μ))⟩

theorem aux_sym_10922.aux_sym_60 (hf : aux_sym_10922 f) (hg : aux_sym_10922 g) : aux_sym_10922 (fun μ => f μ - g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.sub hg, C + D, fun μ => ?_⟩
  show |f μ - g μ| ≤ C + D
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add (hC μ) (by rw [abs_neg]; exact hD μ))

theorem aux_sym_10922.mul (hf : aux_sym_10922 f) (hg : aux_sym_10922 g) : aux_sym_10922 (fun μ => f μ * g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.mul hg, C * D, fun μ => ?_⟩
  show |f μ * g μ| ≤ C * D
  rw [abs_mul]
  exact mul_le_mul (hC μ) (hD μ) (abs_nonneg _) ((abs_nonneg _).trans (hC μ))

theorem aux_sym_10922.aux_lem_188 (hf : aux_sym_10922 f) (c : ℝ) : aux_sym_10922 (fun μ => c * f μ) :=
  aux_sym_10922.mul ⟨measurable_const, |c|, fun _ => le_rfl⟩ hf

theorem aux_sym_10922.aux_sym_39 {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, aux_sym_10922 (F i)) :
    aux_sym_10922 (fun μ => ∑ i ∈ s, F i μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨measurable_const, 0, fun μ => by simp⟩
  | insert a s ha ih =>
    have hs : aux_sym_10922 (fun μ => ∑ i ∈ s, F i μ) := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hF : aux_sym_10922 (F a) := h a (Finset.mem_insert_self a s)
    simpa [Finset.sum_insert ha] using hF.add hs

theorem aux_sym_10922.integrable_lem {p : ℕ} [Fact p.Prime] (hf : aux_sym_10922 f) : Integrable f (measureEnnrealDef p) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun μ => by rw [Real.norm_eq_abs]; exact hC μ)

theorem of_measurable_nnreal_lem_17 {p : ℕ} {γ : ℝ → ℝ≥0} (hm : Measurable γ) {B : ℝ≥0} (hB : ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p, γ μ ≤ B) :
    aux_sym_10922 (fun μ => (aux_sym_9833.aux_sym_23 p γ μ : ℝ)) := by
  refine ⟨(measurable_coe_nnreal_real.comp (hm.indicator measurableSet_Ioo)), B, fun μ => ?_⟩
  simp only [aux_sym_9833.aux_sym_23]
  by_cases h : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p
  · rw [Set.indicator_of_mem h, NNReal.abs_eq]; exact_mod_cast hB μ h
  · simp [h]

theorem aux_lem_32405 {p : ℕ} [Fact p.Prime] (hf : aux_sym_10922 f) (hg : aux_sym_10922 g) :
    (∫ μ, f μ ∂measureEnnrealDef p) + ∫ μ, g μ ∂measureEnnrealDef p = ∫ μ, f μ + g μ ∂measureEnnrealDef p :=
  (integral_add hf.integrable_lem hg.integrable_lem).symm

theorem aux_lem_5364 {p : ℕ} [Fact p.Prime] (hf : aux_sym_10922 f) (hg : aux_sym_10922 g) :
    (∫ μ, f μ ∂measureEnnrealDef p) - ∫ μ, g μ ∂measureEnnrealDef p = ∫ μ, f μ - g μ ∂measureEnnrealDef p :=
  (integral_sub hf.integrable_lem hg.integrable_lem).symm

theorem aux_lem_509 (p : ℕ) [Fact p.Prime] (c : ℝ) (f : ℝ → ℝ) :
    c * ∫ μ, f μ ∂measureEnnrealDef p = ∫ μ, c * f μ ∂measureEnnrealDef p :=
  (integral_const_mul c f).symm

theorem integral_sum_eq_of_prime_lem {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, aux_sym_10922 (F i)) :
    ∑ i ∈ s, ∫ μ, F i μ ∂measureEnnrealDef p = ∫ μ, ∑ i ∈ s, F i μ ∂measureEnnrealDef p :=
  (integral_finset_sum s fun i hi => (h i hi).integrable_lem).symm

end aux_sym_9833.AuxNs1532
