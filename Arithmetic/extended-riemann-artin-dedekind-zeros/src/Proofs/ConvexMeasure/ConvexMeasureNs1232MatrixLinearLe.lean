module
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmetic62Part2
public import Proofs.MatrixLinear.MatrixLinearNs2418AbsLe2128

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1232

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ)

theorem matrix_linear_le_lem_2138 (N : ConvexMeasureCellNs8 Ω) : N.WittSubspacePointsNs4 0 := (N.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 0).2 (by simp)

theorem matrix_linear_prop_lem_274 {N : ConvexMeasureCellNs8 Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.WittSubspaceNs26 p D c y) (hc : 0 ≤ c) (a : ℝ≥0) :
    N.WittSubspaceNs26 p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using ConvexMeasureCellNs8.WittSubspaceNs26.convex_measure_le_lem_2492 (N := N) (p := p) (D := D) (matrix_linear_le_lem_2138 N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 ha, FilteredRingGrading.convex_measure_eq_lem_7182 ha, e]
    exact h1

theorem matrix_linear_eq_lem_13312 {N : ConvexMeasureCellNs8 Ω} {ι : Type} {y : ℕ → ι → Ω.F} (h : ConvexMeasureCellNs4 N p y) (a : ℝ≥0) :
    ConvexMeasureCellNs4 N p fun D i => a • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => matrix_linear_prop_lem_274 ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

theorem convex_measure_eq_lem_488 (k : ℕ →₀ ℤ) {ι : Type} [Fintype ι] (w : ι → IsSubmoduleIffPred42 p m) (j : ι → ℕ) (a : ι → ℝ≥0) :
    ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p fun _ (_ : Unit) => core_arithmetic_prop_lem_1546 Finset.univ fun i => a i • X.ζ (mvpolyPolyDef_42 (w i) (j i)) := by
  have hi : ∀ i, ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p fun _ (_ : Unit) => a i • X.ζ (mvpolyPolyDef_42 (w i) (j i)) := fun i =>
    matrix_linear_eq_lem_13312 (MatrixLinearNs2418.convex_measure_eq_lem_4570 X k (w i) (j i)) (a i)
  unfold core_arithmetic_prop_lem_1546
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => exact ConvexMeasureCellNs4.convex_measure_le_lem_2492 fun _ _ => matrix_linear_le_lem_2138 _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (hi i).box ih

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1232
