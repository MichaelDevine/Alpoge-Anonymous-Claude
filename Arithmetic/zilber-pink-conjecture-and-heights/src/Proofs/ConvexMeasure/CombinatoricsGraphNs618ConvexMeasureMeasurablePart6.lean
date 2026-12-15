module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart50
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_prop_of_measurable_lem_30 {γ : ℝ → ℝ≥0} (h_step_hyp_26646 : Measurable γ) (h_le_hyp_5350 : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) :
    ConvexMeasureNs1910 1 (convexMeasureDef_644 γ) := by
  obtain ⟨B, hB⟩ := h_le_hyp_5350
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · by_cases h : m = 0
    · simp [convexMeasureDef_644, h, h_step_hyp_26646]
    · simp only [convexMeasureDef_644, h, if_false]
      exact measurable_const
  · by_cases h : m = 0
    · simp [convexMeasureDef_644, h, hB μ]
    · simp [convexMeasureDef_644, h]
  · by_cases h : m = 0
    · simp [convexMeasureDef_644, h]
    · simp [convexMeasureDef_644, h]
  · have : m ≠ 0 := by omega
    simp [convexMeasureDef_644, this]

theorem CombinatoricsGraphNs232.convex_measure_eq_of_measurable_prime_lem_6 (w : CombinatoricsGraphNs232) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {γ : ℝ → ℝ≥0}
    (h_step_hyp_26646 : Measurable γ) (h_le_hyp_5350 : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) {E : towerBound → ZMod ((P : ℕ) ^ 1)} (hE : MatrixLinearNs1134 E) :
    w.cone_2 P 1 (convexMeasureDef_644 γ) E = w.zmod_eq_of_measurable_lem_2 P γ (zmodZmodDef_58 (P : ℕ) 0 ∘ E) := by
  unfold CombinatoricsGraphNs232.cone_2 CombinatoricsGraphNs232.zmod_eq_of_measurable_lem_2
  rw [dif_pos hP, Cone.convex_measure_eq_lem_392 (w.sys P hP) (convex_measure_prop_of_measurable_lem_30 h_step_hyp_26646 h_le_hyp_5350) (by simp [convexMeasureDef_644]) le_rfl hE]
  simp [convexMeasureDef_644]

theorem CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_10 (w : CombinatoricsGraphNs232) (P : Nat.Primes) (n : ℕ) (a : Unit → ℕ → ℝ → ℝ≥0)
    (E : Unit → towerBound → ZMod ((P : ℕ) ^ n)) : w.ideal_mem_of_mvpoly_poly_lem P n a E = w.cone_2 P n (a ()) (E ()) := by
  unfold CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem
  rw [Finset.univ_unique]
  exact convex_measure_mem_lem_64 _ _

theorem CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_40 (w : CombinatoricsGraphNs232) (P : Nat.Primes) (n : ℕ) (a : Unit ⊕ Unit → ℕ → ℝ → ℝ≥0)
    (E : Unit ⊕ Unit → towerBound → ZMod ((P : ℕ) ^ n)) :
    w.ideal_mem_of_mvpoly_poly_lem P n a E = w.cone_2 P n (a (.inl ())) (E (.inl ())) ⊞₂ w.cone_2 P n (a (.inr ())) (E (.inr ())) := by
  unfold CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem
  have hu : (Finset.univ : Finset (Unit ⊕ Unit)) = {Sum.inl (), Sum.inr ()} := by decide
  rw [hu]
  exact ConvexMeasureNs878.convex_measure_eq_lem_6586 (by simp) _

end AnalyticZeroFree
