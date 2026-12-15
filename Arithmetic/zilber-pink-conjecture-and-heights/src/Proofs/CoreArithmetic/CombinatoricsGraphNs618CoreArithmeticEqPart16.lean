module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe90
import Proofs.CoreArithmetic.CombinatoricsGraphNs618Abs476

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

variable (A : MatrixLinearNs110) {κ : Type} [Fintype κ] {Γ : κ → Type} {h_eq_hyp_9606 : ∀ k, towerBound → Γ k}

theorem core_arithmetic_eq_lem_22364 (hX : CombinatoricsGraphNs454 h_eq_hyp_9606) (a b f : κ → A.M.F)
    (ha : ∀ k, ConvexMeasureConeNs2 (h_eq_hyp_9606 k) (a k) ∧ (a k).integrable_integral_eq_of_tendsto_lem = 0) (hb : ∀ k, ConvexMeasureConeNs2 (h_eq_hyp_9606 k) (b k) ∧ (b k).integrable_integral_eq_of_tendsto_lem = 0)
    (hf : ∀ k, ConvexMeasureConeNs2 (h_eq_hyp_9606 k) (f k) ∧ (f k).integrable_integral_eq_of_tendsto_lem = 0) (r : ℝ≥0) :
    (core_arithmetic_prop_lem_1546 Finset.univ a ⊞₂ r • core_arithmetic_prop_lem_1546 Finset.univ f) ⊞₂ (core_arithmetic_prop_lem_1546 Finset.univ b ⊞₂ r • core_arithmetic_prop_lem_1546 Finset.univ f) =
      core_arithmetic_prop_lem_1546 Finset.univ fun k => (a k ⊞₂ r • f k) ⊞₂ (b k ⊞₂ r • f k) := by
  have hrf : ∀ k, r • f k ∈ absDef_476 A (h_eq_hyp_9606 k) := fun k => (core_arithmetic_mem_lem_642 A (h_eq_hyp_9606 k)).smul r (f k) (hf k)
  have haf : ∀ k, a k ⊞₂ r • f k ∈ absDef_476 A (h_eq_hyp_9606 k) :=
    fun k => (core_arithmetic_mem_lem_642 A (h_eq_hyp_9606 k)).box (a k) (ha k) (r • f k) (hrf k)
  have hbf : ∀ k, b k ⊞₂ r • f k ∈ absDef_476 A (h_eq_hyp_9606 k) :=
    fun k => (core_arithmetic_mem_lem_642 A (h_eq_hyp_9606 k)).box (b k) (hb k) (r • f k) (hrf k)
  rw [convex_measure_eq_lem_336, (sum_eq_lem_1954 A hX (fun k => ha k) hrf).2, (sum_eq_lem_1954 A hX (fun k => hb k) hrf).2,
    (sum_eq_lem_1954 A hX haf hbf).2]

theorem core_arithmetic_eq_lem_5942 (hX : CombinatoricsGraphNs454 h_eq_hyp_9606) (s f : κ → A.M.F) (hs : ∀ k, ConvexMeasureConeNs2 (h_eq_hyp_9606 k) (s k) ∧ (s k).integrable_integral_eq_of_tendsto_lem = 0)
    (hf : ∀ k, ConvexMeasureConeNs2 (h_eq_hyp_9606 k) (f k) ∧ (f k).integrable_integral_eq_of_tendsto_lem = 0) (r : ℝ≥0) :
    core_arithmetic_prop_lem_1546 Finset.univ s ⊞₂ (2 * r) • core_arithmetic_prop_lem_1546 Finset.univ f = core_arithmetic_prop_lem_1546 Finset.univ fun k => s k ⊞₂ (2 * r) • f k := by
  have h2f : ∀ k, (2 * r) • f k ∈ absDef_476 A (h_eq_hyp_9606 k) :=
    fun k => (core_arithmetic_mem_lem_642 A (h_eq_hyp_9606 k)).smul (2 * r) (f k) (hf k)
  rw [convex_measure_eq_lem_336, (sum_eq_lem_1954 A hX (fun k => hs k) h2f).2]

theorem sum_eq_lem_2044 (hX : CombinatoricsGraphNs454 h_eq_hyp_9606) (x x' : κ → A.M.F) (hx : ∀ k, ConvexMeasureConeNs2 (h_eq_hyp_9606 k) (x k) ∧ (x k).integrable_integral_eq_of_tendsto_lem = 0)
    (hx' : ∀ k, ConvexMeasureConeNs2 (h_eq_hyp_9606 k) (x' k) ∧ (x' k).integrable_integral_eq_of_tendsto_lem = 0) :
    dist (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
  exact (sum_eq_lem_1954 A hX (fun k => hx k) (fun k => hx' k)).1

theorem artin_galois_eq_lem_10080 {Δ : κ → Type} {V : ∀ k, towerBound → Δ k} (hV : CombinatoricsGraphNs454 V) (hL : ∀ k, Loc (V k)) :
    core_arithmetic_prop_lem_1546 Finset.univ (fun k => IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (V k)) = IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω k => V k ω) := by
  rw [← zmod_exists_lem_20 A.toConvexMeasureNs210 hV hL]
  simp [coreArithmeticDef_1216]

end AnalyticZeroFree
