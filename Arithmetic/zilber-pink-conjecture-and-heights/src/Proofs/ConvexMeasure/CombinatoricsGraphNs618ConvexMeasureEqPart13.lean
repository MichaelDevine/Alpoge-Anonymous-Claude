module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Mono
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666

theorem ConvexMeasureNs634.convex_measure_eq_lem_1760 {m : ℕ} [NeZero m] {τ : ℝ} {E : towerBound → ZMod m} {V : towerBound → ℤ} (h : ConvexMeasureNs634 τ E V) (hV : Loc V)
    (g : convexMeasureDef_312) : ConvexMeasureNs634 τ (convex_measure_eq_lem_1760 g E) (convex_measure_eq_lem_1760 g V) := by
  refine ⟨h.1.convex_measure_eq_lem_1760 g, ?_⟩
  have hA : Loc fun ω => E ω ≠ matrixLinearDef_666 m V ω := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, matrix_eq_zero_lem_168⟩ := hV
    refine ⟨I ∪ J, fun ω ω' hω => ?_⟩
    have h1 : E ω = E ω' := hI fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : V ω = V ω' := matrix_eq_zero_lem_168 fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [matrixLinearDef_666, h1, h2]
  have e : (fun ω => PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_1760 g E ω ≠ matrixLinearDef_666 m (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_1760 g V) ω) =
      PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_1760 g (fun ω => E ω ≠ matrixLinearDef_666 m V ω) := rfl
  rw [e, convex_measure_eq_lem_3330 g hA]
  exact h.2

theorem CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_18 (w : CombinatoricsGraphNs232) (P : Nat.Primes) (g : convexMeasureDef_312) (y : w.A.M.F) {γ : ℝ → ℝ≥0}
    (hγ : ConvexMeasureNs1140 (P : ℕ) (core_arithmetic_prop_lem_2 P γ)) {e : towerBound → ZMod (P : ℕ)} (he : MatrixLinearNs1134 e) :
    dist (w.A.primeDef_126 P (g • y)) (w.zmod_eq_of_measurable_lem_2 P γ e) = dist (w.A.primeDef_126 P y) (w.zmod_eq_of_measurable_lem_2 P γ (convex_measure_eq_lem_1760 g⁻¹ e)) := by
  have hb : g⁻¹ • w.zmod_eq_of_measurable_lem_2 P γ e = w.zmod_eq_of_measurable_lem_2 P γ (convex_measure_eq_lem_1760 g⁻¹ e) := by
    unfold CombinatoricsGraphNs232.zmod_eq_of_measurable_lem_2
    rw [← Core.convex_measure_eq_lem_3386, (w.digits P).eqv _ hγ g⁻¹ e he]
  rw [convex_measure_eq_lem_3732, ← smul_inv_smul g (w.zmod_eq_of_measurable_lem_2 P γ e), hb, _root_.dist_smul]

end AnalyticZeroFree
