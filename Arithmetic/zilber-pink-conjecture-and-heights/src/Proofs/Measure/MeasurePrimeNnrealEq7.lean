module
public import Proofs.Measure.MeasureIntegralZmod16

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs6175
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_nnreal_lem_391 (γ γ' : ℝ → ℝ≥0) : integralPrimeNnrealDef p γ γ' = integralPrimeNnrealDef p γ' γ := by
  unfold integralPrimeNnrealDef
  congr 1
  funext μ
  ring

theorem eq_of_nnreal_lem_42 (δ γ : ℝ → ℝ≥0) (t : ℝ≥0) : integralPrimeNnrealDef p δ (t • γ) = t * integralPrimeNnrealDef p δ γ := by
  unfold integralPrimeNnrealDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem eq_zero_of_nnreal_lem_33 (δ : ℝ → ℝ≥0) : integralPrimeNnrealDef p δ 0 = 0 := by
  unfold integralPrimeNnrealDef
  simp

theorem sum_mem_of_nnreal_finset_lem_2 {κ : Type} (t : Finset κ) (f : κ → ℝ → ℝ≥0) (hf : ∀ q ∈ t, aux_sym_5666 p (f q)) :
    aux_sym_5666 p (∑ q ∈ t, f q) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact aux_sym_5666.const (p := p) 0
  | insert q t hq ih =>
    rw [Finset.sum_insert hq]
    exact (hf q (Finset.mem_insert_self q t)).add (ih fun r hr => hf r (Finset.mem_insert_of_mem hr))

theorem sum_eq_of_nnreal_finset_lem_17 {κ : Type} (t : Finset κ) (w : κ → ℝ≥0) (f : κ → ℝ → ℝ≥0) (hf : ∀ q ∈ t, aux_sym_5666 p (f q))
    {δ : ℝ → ℝ≥0} (hδ : aux_sym_5666 p δ) :
    integralPrimeNnrealDef p δ (∑ q ∈ t, w q • f q) = ∑ q ∈ t, (w q : ℝ) * integralPrimeNnrealDef p δ (f q) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using eq_zero_of_nnreal_lem_33 (p := p) δ
  | insert q t hq ih =>
    rw [Finset.sum_insert hq, Finset.sum_insert hq]
    have hq' := hf q (Finset.mem_insert_self q t)
    have ht : ∀ r ∈ t, aux_sym_5666 p (f r) := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    rw [eq_of_nnreal_lem_165 (hq'.smul (w q)) (sum_mem_of_nnreal_finset_lem_2 t _ fun r hr => (ht r hr).smul (w r)) hδ, eq_of_nnreal_lem_42,
      ih ht]

end aux_sym_9833.Cone.AuxNs6175
