module
public import Proofs.ConvexMeasure.FilterAbsLe
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyAbsLe1040
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212.ConvexMeasureNs978

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

private theorem convex_measure_le_lem_2338 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {ι : Type} (l : List ι) (u v : ι → w.A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem sum_le_lem_1180 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {ι : Type} (s : Finset ι) (u v : ι → w.A.M.F) :
    dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  exact convex_measure_le_lem_2338 _ _ _

private theorem log_sqrt_card_le_lem_6 {τ a b : ℝ} (hτ : 0 ≤ τ) (hab : a ≤ b) : artinGaloisDef_72 τ a ≤ artinGaloisDef_72 τ b := by
  unfold artinGaloisDef_72
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hab hτ]

theorem convex_measure_prop_of_log_card_lem_16 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : Node2)
    (T : Γ → Φ × Fin (m + 1) → ℤ) {S : ℝ} (hS : Real.log (Fintype.card Γ) ≤ S) :
    PolynomialRingsNs52.TensorLiouvilleNs16 (convexMeasureDef_10 (w := w) m v T) S (2 * m) 0 := by
  intro X X' hX hX' τ h0 h1 hτ
  show dist (core_arithmetic_prop_lem_1546 (Finset.range m) fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (T (X o)))
    (core_arithmetic_prop_lem_1546 (Finset.range m) fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (T (X' o))) ≤ 0 + 2 * m * artinGaloisDef_72 τ S
  have hN : ∀ (i : ℕ) (Z : towerBound → Γ), (Set.range fun o => IsConvexMeasureLePred98 v i (T (Z o))).ncard ≤ Fintype.card Γ := by
    intro i Z
    have hsub : (Set.range fun o => IsConvexMeasureLePred98 v i (T (Z o))) ⊆ (fun g => IsConvexMeasureLePred98 v i (T g)) '' Set.univ := by
      rintro _ ⟨o, rfl⟩
      exact ⟨Z o, Set.mem_univ _, rfl⟩
    calc _ ≤ ((fun g => IsConvexMeasureLePred98 v i (T g)) '' Set.univ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (Set.univ : Set Γ).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = Fintype.card Γ := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  have hb : ∀ i, dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (T (X o)))
      (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (T (X' o))) ≤ 2 * artinGaloisDef_72 τ S := by
    intro i
    have hp : (card_abs_prod_le_lem fun o => IsConvexMeasureLePred98 v i (T (X o)) ≠ IsConvexMeasureLePred98 v i (T (X' o))) ≤ τ := by
      refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 fun o ho => ?_) hτ
      intro hc
      exact ho (by rw [hc])
    have b := log_le_of_ncard_lem w.A.toConvexMeasureNs210 (Loc.comp hX.1 fun g => IsConvexMeasureLePred98 v i (T g))
      (Loc.comp hX'.1 fun g => IsConvexMeasureLePred98 v i (T g)) (hN i X) (hN i X') h0 h1 hp
    exact b.trans (mul_le_mul_of_nonneg_left (log_sqrt_card_le_lem_6 h0 hS) (by norm_num))
  refine (sum_le_lem_1180 _ _ _).trans ?_
  calc ∑ i ∈ Finset.range m, dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (T (X o)))
        (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (T (X' o))) ≤ ∑ _i ∈ Finset.range m, 2 * artinGaloisDef_72 τ S :=
        Finset.sum_le_sum fun i _ => hb i
    _ = 0 + 2 * m * artinGaloisDef_72 τ S := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212.ConvexMeasureNs978
