module

public import Proofs.ConvexMeasure.FilterZmodZmodLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1576ConvexMeasureEq
public import Proofs.ConvexMeasure.ConeMeasurableEq68
public import Proofs.ConvexMeasure.ConvexMeasureNs1702MeasurablePrimeLe
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370PrimeZmod40Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318MetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1496

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}

private theorem convex_measure_eq_of_measurable_lem_100 {𝒥 : Set ℝ} (h_measurable_hyp_16 : MeasurableSet 𝒥) (hrn : r ≤ n) (t : ℝ≥0) :
    IsConvexMeasureEqPred56 n (t • convexMeasureDef_56 r r (𝒥.indicator fun _ => (1 : ℝ≥0))) := fun i => by
  rw [ArtinDedekindLSeries.ConvexMeasureNs1576.convex_measure_eq_lem_7038]
  refine AnalyticZeroFree.ConvexMeasureNs1702.combinatorics_graph_eq_lem_3096 (AnalyticZeroFree.Cone.convex_measure_prop_of_measurable_lem_60 (measurable_const.indicator h_measurable_hyp_16) ⟨1, fun μ => ?_⟩ hrn) _
  by_cases h : μ ∈ 𝒥
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem convex_measure_eq_of_prime_zmod_lem_24 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {core_arithmetic_eq_of_matrix_lem_476 : ℝ≥0} (h_step_hyp_24042 : 1 ≤ core_arithmetic_eq_of_matrix_lem_476)
    {𝒥 : Set ℝ} (h_measurable_hyp_16 : MeasurableSet 𝒥) (h_step_hyp_47430 : 𝒥 ⊆ matrix_linear_eq_lem_80 p) :
    ConvexMeasureConeNs2 Z (PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_prop_lem_2 W (core_arithmetic_eq_of_matrix_lem_476 * r) (IsZmodZmodLePred4 S core_arithmetic_eq_of_matrix_lem_476 𝒥 Z)) ∧
    ∀ t : AbsAbsStruct r, IsConvexMeasureEqPred56 n t → (∀ i j μ, t i j μ ≤ 1) → ∀ u : Node2,
      tensorLiouvilleDef_126 (IsZmodZmodLePred4 S core_arithmetic_eq_of_matrix_lem_476 𝒥 Z) (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ => IsAbsZmodPropPred8 S n t (fun ω => Z ω k) u) -
               core_arithmetic_eq_of_matrix_lem_476 * r * κ * sumPrimeDef_8 p n t ≤
        tensorLiouvilleDef_126 (PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_prop_lem_2 W (core_arithmetic_eq_of_matrix_lem_476 * r) (IsZmodZmodLePred4 S core_arithmetic_eq_of_matrix_lem_476 𝒥 Z))
          (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ => IsAbsZmodPropPred8 S n t (fun ω => Z ω k) u) := by
  have h_lt_hyp_1880 : ∀ k, MatrixLinearNs1134 fun ω => Z ω k := fun k =>
    IsConvexMeasureExistsPred82.comp (convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ : Fin κ => Fin (r + 1) → ZMod (p ^ n)) k)
      fun y => ⟨fun _ => y, rfl⟩)
  have h_eq_hyp_9734 : ∀ k : Fin κ, IsConvexMeasureEqPred184 (fun ω => Z ω k) Z := fun k ω ω' h => by simp only [h]
  have h_step_hyp_38618 : ∀ t : AbsAbsStruct r, IsConvexMeasureEqPred56 n t → ∀ u : Node2,
      ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ => IsAbsZmodPropPred8 S n t (fun ω => Z ω k) u) := fun t ht u =>
    (closed_abs_eq_lem_2 (X := W.M.F) Z).1.core_arithmetic_prop_lem_1546 fun k _ => (abs_eq_lem_228 S ht (h_lt_hyp_1880 k) u).mono (h_eq_hyp_9734 k)
  have h_step_hyp_50300 : ConvexMeasureConeNs2 Z (IsZmodZmodLePred4 S core_arithmetic_eq_of_matrix_lem_476 𝒥 Z) :=
    (card_abs_zmod_mem_lem (W := W) Z).fib _ _ _ fun x _ => h_step_hyp_38618 _ (convex_measure_eq_of_measurable_lem_100 h_measurable_hyp_16 hrn _) _
  refine ⟨convex_measure_le_lem_1146 IsConvexMeasureExistsPred82.1 h_step_hyp_50300 _, fun t ht _ u => ?_⟩
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := IsConvexMeasureExistsPred82.1
  have h_step_hyp_49800 : IsConvexMeasureEqPred184 Z (IsPrimeLePred116 J) := fun ω ω' h => matrix_eq_zero_lem_168 fun i hi => congrFun h ⟨i, hi⟩
  have hB : (WittSubspaceNs122.core_arithmetic_le_lem_6 J).Is (IsPrimeLePred116 J) := CombinatoricsGraphNs104.convex_measure_iff_lem_158.mpr (convex_measure_iff_lem_304 J)
  have core_arithmetic_eq_lem_15176 := (h_step_hyp_38618 t ht u).mono h_step_hyp_49800
  rw [abs_le_lem_1736 hB (h_step_hyp_50300.mono h_step_hyp_49800)]
  have h1 := (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 (X := W.M.F) (IsPrimeLePred116 J)).1 (closed_abs_eq_lem_2 (X := W.M.F) (IsPrimeLePred116 J)).2
    (IsZmodZmodLePred4 S core_arithmetic_eq_of_matrix_lem_476 𝒥 Z ⊞₂ (core_arithmetic_eq_of_matrix_lem_476 * r : ℝ≥0) • (WittSubspaceNs122.core_arithmetic_le_lem_6 J).mvpoly_poly_eq_lem_14 W)).2.2.1 _ core_arithmetic_eq_lem_15176
  have h2 := CoreArithmeticNs2318.convex_measure_le_lem_3684 (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ => IsAbsZmodPropPred8 S n t (fun ω => Z ω k) u)
    (IsZmodZmodLePred4 S core_arithmetic_eq_of_matrix_lem_476 𝒥 Z) ((core_arithmetic_eq_of_matrix_lem_476 * r : ℝ≥0) • (WittSubspaceNs122.core_arithmetic_le_lem_6 J).mvpoly_poly_eq_lem_14 W)
  have h3 := abs_sum_le_lem_160 ((WittSubspaceNs122.core_arithmetic_le_lem_6 J).mvpoly_poly_eq_lem_14 W) Finset.univ fun k : Fin κ => IsAbsZmodPropPred8 S n t (fun ω => Z ω k) u
  have h4 : ∀ k ∈ (Finset.univ : Finset (Fin κ)),
      -sumPrimeDef_8 p n t ≤ tensorLiouvilleDef_126 ((WittSubspaceNs122.core_arithmetic_le_lem_6 J).mvpoly_poly_eq_lem_14 W) (IsAbsZmodPropPred8 S n t (fun ω => Z ω k) u) := fun k _ => by
    rw [CoreArithmeticNs2318.convex_measure_eq_lem_500]; exact convex_measure_le_lem_3446 S ht (h_lt_hyp_1880 k) u _
  have h5 := Finset.sum_le_sum h4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  rw [CoreArithmeticNs2318.convex_measure_eq_lem_5064, CoreArithmeticNs2318.convex_measure_eq_lem_500 _ (IsZmodZmodLePred4 S core_arithmetic_eq_of_matrix_lem_476 𝒥 Z),
    CoreArithmeticNs2318.convex_measure_eq_lem_500 _ ((WittSubspaceNs122.core_arithmetic_le_lem_6 J).mvpoly_poly_eq_lem_14 W),
    CoreArithmeticNs2318.convex_measure_eq_lem_500 _ (IsZmodZmodLePred4 S core_arithmetic_eq_of_matrix_lem_476 𝒥 Z ⊞₂ (core_arithmetic_eq_of_matrix_lem_476 * r : ℝ≥0) • (WittSubspaceNs122.core_arithmetic_le_lem_6 J).mvpoly_poly_eq_lem_14 W)] at h2
  have hθ : (0 : ℝ) ≤ ((core_arithmetic_eq_of_matrix_lem_476 * r : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left (h5.trans h3) hθ
  push_cast at core_arithmetic_eq_lem_23628 h2 ⊢
  unfold absDef_484
  linarith

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1496
