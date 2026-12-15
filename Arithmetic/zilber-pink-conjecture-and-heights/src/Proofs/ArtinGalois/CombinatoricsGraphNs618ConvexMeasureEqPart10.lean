module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpSqrt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardZmodNe
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ConvexMeasureNs1418.convex_measure_eq_lem_1760 {w : CombinatoricsGraphNs232 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : towerBound → ZMod ((P : ℕ) ^ n)} {V : towerBound → 𝓞 L} (h : w.ConvexMeasureNs1418 P n τ E V) (hV : Loc V) (g : convexMeasureDef_312) :
    w.ConvexMeasureNs1418 P n τ (convex_measure_eq_lem_1760 g E) (convex_measure_eq_lem_1760 g V) := by
  refine ⟨h.1.convex_measure_eq_lem_1760 g, ?_⟩
  have hA : Loc fun ω => E ω ≠ w.matrix_linear_exists_lem_470 P n (V ω) := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, matrix_eq_zero_lem_168⟩ := hV
    refine ⟨I ∪ J, fun ω ω' hω => ?_⟩
    have h1 : E ω = E ω' := hI fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : V ω = V ω' := matrix_eq_zero_lem_168 fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [h1, h2]
  have e : (fun ω => PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_1760 g E ω ≠ w.matrix_linear_exists_lem_470 P n (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_1760 g V ω)) =
      PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_1760 g (fun ω => E ω ≠ w.matrix_linear_exists_lem_470 P n (V ω)) := rfl
  rw [e, convex_measure_eq_lem_3330 g hA]
  exact h.2

private theorem artin_galois_eq_of_prime_lem_10 (w : CombinatoricsGraphNs232 L) (P : Nat.Primes) (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (g : convexMeasureDef_312) (y : w.W.M.F) :
    w.zmodZmodDef P (g • y) = g • w.zmodZmodDef P y := by
  simp only [CombinatoricsGraphNs232.zmodZmodDef, dif_pos hP, ConvexMeasureReductionNs.primeDef_126, CoreArithmeticNs2216.primeDef_126]
  refine FilteredRingGrading.convex_measure_le_lem_124 (D := Set.univ) dense_univ fun a _ => ?_
  rw [FilteredRingGrading.convex_measure_eq_lem_466, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_2926, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_2926,
    FilteredRingGrading.convex_measure_eq_lem_466]
  simp only [w.artin_galois_eq_lem_5446]
  exact w.convex_measure_eq_zero_lem_36 P (w.prop_fld_1344 P hP) (w.ι P hP) g (y.step a)

theorem convex_measure_eq_of_prime_zmod_lem_18 (w : CombinatoricsGraphNs232 L) (P : Nat.Primes) (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (g : convexMeasureDef_312) (y : w.W.M.F)
    {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 (P : ℕ) (core_arithmetic_prop_lem_2 P γ)) {e : towerBound → ZMod (P : ℕ)} (he : MatrixLinearNs1134 e) :
    dist (w.zmodZmodDef P (g • y)) (w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P γ e) = dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P γ (convex_measure_eq_lem_1760 g⁻¹ e)) := by
  have hb : g⁻¹ • w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P γ e = w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P γ (convex_measure_eq_lem_1760 g⁻¹ e) := by
    unfold AnalyticZeroFree.CombinatoricsGraphNs232.zmod_eq_of_measurable_lem_2
    rw [← Core.convex_measure_eq_lem_3386, (w.combinatoricsGraphDef_32.digits P).eqv _ hγ g⁻¹ e he]
  rw [artin_galois_eq_of_prime_lem_10 w P hP g y, ← smul_inv_smul g (w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P γ e), hb]
  exact _root_.dist_smul g _ _

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
