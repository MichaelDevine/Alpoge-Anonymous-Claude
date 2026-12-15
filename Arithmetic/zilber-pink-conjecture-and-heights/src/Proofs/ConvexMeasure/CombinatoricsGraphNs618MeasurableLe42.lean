module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod324

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs1982
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650

variable {p : ℕ} [Fact p.Prime]

theorem measurable_le_lem_42 (γ γ' : ℝ → ℝ≥0) : primeIntegralPrimeDef p γ γ' = primeIntegralPrimeDef p γ' γ := by
  unfold primeIntegralPrimeDef
  congr 1
  funext μ
  ring

theorem convex_measure_eq_zero_lem_78 (δ γ : ℝ → ℝ≥0) (t : ℝ≥0) : primeIntegralPrimeDef p δ (t • γ) = t * primeIntegralPrimeDef p δ γ := by
  unfold primeIntegralPrimeDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem convex_measure_eq_zero_lem_746 (δ : ℝ → ℝ≥0) : primeIntegralPrimeDef p δ 0 = 0 := by
  unfold primeIntegralPrimeDef
  simp

theorem sum_mem_lem_248 {κ : Type} (t : Finset κ) (f : κ → ℝ → ℝ≥0) (hf : ∀ q ∈ t, ConvexMeasureNs1140 p (f q)) :
    ConvexMeasureNs1140 p (∑ q ∈ t, f q) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ConvexMeasureNs1140.const (p := p) 0
  | insert q t hq ih =>
    rw [Finset.sum_insert hq]
    exact (hf q (Finset.mem_insert_self q t)).add (ih fun r hr => hf r (Finset.mem_insert_of_mem hr))

theorem sum_mem_lem_1880 {κ : Type} (t : Finset κ) (w : κ → ℝ≥0) (f : κ → ℝ → ℝ≥0) (hf : ∀ q ∈ t, ConvexMeasureNs1140 p (f q))
    {δ : ℝ → ℝ≥0} (hδ : ConvexMeasureNs1140 p δ) :
    primeIntegralPrimeDef p δ (∑ q ∈ t, w q • f q) = ∑ q ∈ t, (w q : ℝ) * primeIntegralPrimeDef p δ (f q) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convex_measure_eq_zero_lem_746 (p := p) δ
  | insert q t hq ih =>
    rw [Finset.sum_insert hq, Finset.sum_insert hq]
    have hq' := hf q (Finset.mem_insert_self q t)
    have ht : ∀ r ∈ t, ConvexMeasureNs1140 p (f r) := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    rw [convex_measure_eq_lem_2398 (hq'.smul (w q)) (sum_mem_lem_248 t _ fun r hr => (ht r hr).smul (w r)) hδ, convex_measure_eq_zero_lem_78,
      ih ht]

end AnalyticZeroFree.Cone.ConvexMeasureNs1982
