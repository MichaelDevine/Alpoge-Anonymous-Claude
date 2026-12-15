module
public import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasure836
public import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs188MatrixLinearLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs2076
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n r : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

theorem convex_measure_eq_of_disjoint_lem_60 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {ι : Type} (l : List ι) (hl : l.Nodup) {U : ι → Set ℝ}
    (hU : ∀ k ∈ l, IsOpen (U k)) (hUI : ∀ k ∈ l, U k ⊆ matrix_linear_eq_lem_80 p)
    (prop_fld_1338 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    {d : ι → Fin (r + 1) → ℕ → ℝ≥0} (hd : ∀ k ∈ l, IsConvexMeasureEqZeroPred4 n (d k))
    (hgd : ∀ k ∈ l, IsPrimeLePred16 p (artinGaloisDef_1432 (U k)) (convexMeasureDef_830 (d k) (U k))) {v : ℤ} {τ : ι → CurveReduction p W.M}
    (hτ : ∀ k ∈ l, ZmodStruct46 S n (U k) Z v (d k) (τ k)) {w : CurveReduction p W.M} (hw : w.ConvexMeasureNs310) :
    (l.map fun k => tensorLiouvilleDef_126 (τ k) w).sum ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (Node2.IsConvexMeasureExistsPred2 p (some v)) (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l d U) Z (some v)) w := by
  induction l with
  | nil =>
    have h0 : IsConvexMeasureEqPred56 n (convexMeasureDef_836 ([] : List ι) d U) := convex_measure_prop_of_measurable_lem_42 (p := p) [] (by simp) (by simp) (by simp)
    have hz : IsAbsZmodPropPred8 S n (convexMeasureDef_836 ([] : List ι) d U) Z (some v) = 0 := by
      have h := convex_measure_eq_lem_6202 S h0 0 IsConvexMeasureExistsPred82 (some v)
      have e : (0 : ℝ≥0) • convexMeasureDef_836 ([] : List ι) d U = convexMeasureDef_836 ([] : List ι) d U := by simp [convexMeasureDef_836]
      rw [e] at h
      simpa using h
    rw [hz, ConvexMeasureNs1422.convex_measure_eq_zero_lem_968]
    simp
  | cons a l ih =>
    have matrix_linear_ne_zero_lem_686 : a ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have matrix_linear_mem_lem_2736 : a ∈ a :: l := List.mem_cons_self ..
    have hsub : ∀ k ∈ l, k ∈ a :: l := fun k hk => List.mem_cons_of_mem a hk
    have h_step_hyp_35408 : IsConvexMeasureEqPred56 n (convexMeasureDef_830 (d a) (U a)) := convex_measure_prop_of_measurable_lem_98 (hd a matrix_linear_mem_lem_2736) (hU a matrix_linear_mem_lem_2736).measurableSet (hUI a matrix_linear_mem_lem_2736)
    have h_mem_hyp_1354 : IsConvexMeasureEqPred56 n (convexMeasureDef_836 l d U) := convex_measure_prop_of_measurable_lem_42 l (fun k hk => hd k (hsub k hk))
      (fun k hk => (hU k (hsub k hk)).measurableSet) (fun k hk => hUI k (hsub k hk))
    have hsum : convexMeasureDef_836 (a :: l) d U = convexMeasureDef_830 (d a) (U a) + convexMeasureDef_836 l d U := by simp [convexMeasureDef_836]
    have prod_prop_lem : IsAbsZmodPropPred8 S n (convexMeasureDef_836 (a :: l) d U) Z (some v) =
        IsAbsZmodPropPred8 S n (convexMeasureDef_836 l d U) Z (some v) ⊞₂ zmodZmodDef_46 S n (convexMeasureDef_830 (d a) (U a)) Z v := by
      rw [hsum, convex_measure_eq_lem_5826 S h_step_hyp_35408 h_mem_hyp_1354 IsConvexMeasureExistsPred82, convex_measure_eq_lem_5090]
      rfl
    have h_step_hyp_9926 : tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l d U) Z (some v)) (zmodZmodDef_46 S n (convexMeasureDef_830 (d a) (U a)) Z v) = 0 := by
      have h1 := convex_measure_eq_lem_1360 S h_mem_hyp_1354 h_step_hyp_35408 IsConvexMeasureExistsPred82 (some v)
      rw [show zmodZmodDef_46 S n (convexMeasureDef_830 (d a) (U a)) Z v = IsAbsZmodPropPred8 S n (convexMeasureDef_830 (d a) (U a)) Z (some v) from rfl, h1,
        convex_measure_eq_of_measurable_lem_80 l (fun k hk => hd k (hsub k hk)) (fun k hk => (hU k (hsub k hk)).measurableSet)
          (fun k hk => hUI k (hsub k hk)) h_step_hyp_35408]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact convex_measure_eq_zero_of_disjoint_lem_8 (prop_fld_1338 k (hsub k hk) a matrix_linear_mem_lem_2736 fun h => matrix_linear_ne_zero_lem_686 (h ▸ hk)) _ _
    have hpos : 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l d U) Z (some v))) (τ a) :=
      (hτ a matrix_linear_mem_lem_2736).pos _ ((abs_eq_lem_228 S h_mem_hyp_1354 IsConvexMeasureExistsPred82 (some v)).convex_measure_eq_lem_7594 IsConvexMeasureExistsPred82.1)
    have h_mem_hyp_3566 := matrix_linear_le_lem_1874 S hW (hU a matrix_linear_mem_lem_2736) (hUI a matrix_linear_mem_lem_2736) IsConvexMeasureExistsPred82 (hd a matrix_linear_mem_lem_2736) (hgd a matrix_linear_mem_lem_2736) (hτ a matrix_linear_mem_lem_2736) hw
      (z₀ := IsAbsZmodPropPred8 S n (convexMeasureDef_836 l d U) Z (some v)) (by rw [h_step_hyp_9926]; exact hpos)
    have ih' := ih hl' (fun k hk => hU k (hsub k hk)) (fun k hk => hUI k (hsub k hk))
      (fun k hk k' hk' => prop_fld_1338 k (hsub k hk) k' (hsub k' hk')) (fun k hk => hd k (hsub k hk))
      (fun k hk => hgd k (hsub k hk)) (fun k hk => hτ k (hsub k hk))
    rw [List.map_cons, List.sum_cons, prod_prop_lem]
    linarith

theorem convex_measure_prop_of_disjoint_lem_24 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {ι : Type} (l : List ι) (hl : l.Nodup) {U : ι → Set ℝ}
    (hU : ∀ k ∈ l, IsOpen (U k)) (hUI : ∀ k ∈ l, U k ⊆ matrix_linear_eq_lem_80 p)
    (prop_fld_1338 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    {d : ι → Fin (r + 1) → ℕ → ℝ≥0} (hd : ∀ k ∈ l, IsConvexMeasureEqZeroPred4 n (d k)) (hfd : ∀ k ∈ l, ConvexMeasureNs1216 p (convexMeasureDef_830 (d k) (U k)))
    (hgd : ∀ k ∈ l, IsPrimeLePred16 p (artinGaloisDef_1432 (U k)) (convexMeasureDef_830 (d k) (U k))) {v : ℤ} {τ : ι → CurveReduction p W.M}
    (hτ : ∀ k ∈ l, ZmodStruct46 S n (U k) Z v (d k) (τ k)) {w : CurveReduction p W.M} (hw : w.ConvexMeasureNs310) :
    (l.map fun k => tensorLiouvilleDef_126 (τ k) w).sum ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (Node2.IsConvexMeasureExistsPred2 p none) (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l d U) Z none) w := by
  induction l with
  | nil =>
    have h0 : IsConvexMeasureEqPred56 n (convexMeasureDef_836 ([] : List ι) d U) := convex_measure_prop_of_measurable_lem_42 (p := p) [] (by simp) (by simp) (by simp)
    have hz : IsAbsZmodPropPred8 S n (convexMeasureDef_836 ([] : List ι) d U) Z none = 0 := by
      have h := convex_measure_eq_lem_6202 S h0 0 IsConvexMeasureExistsPred82 none
      have e : (0 : ℝ≥0) • convexMeasureDef_836 ([] : List ι) d U = convexMeasureDef_836 ([] : List ι) d U := by simp [convexMeasureDef_836]
      rw [e] at h
      simpa using h
    rw [hz, ConvexMeasureNs1422.convex_measure_eq_zero_lem_968]
    simp
  | cons a l ih =>
    have matrix_linear_ne_zero_lem_686 : a ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have matrix_linear_mem_lem_2736 : a ∈ a :: l := List.mem_cons_self ..
    have hsub : ∀ k ∈ l, k ∈ a :: l := fun k hk => List.mem_cons_of_mem a hk
    have h_step_hyp_35408 : IsConvexMeasureEqPred56 n (convexMeasureDef_830 (d a) (U a)) := convex_measure_prop_of_measurable_lem_98 (hd a matrix_linear_mem_lem_2736) (hU a matrix_linear_mem_lem_2736).measurableSet (hUI a matrix_linear_mem_lem_2736)
    have h_mem_hyp_1354 : IsConvexMeasureEqPred56 n (convexMeasureDef_836 l d U) := convex_measure_prop_of_measurable_lem_42 l (fun k hk => hd k (hsub k hk))
      (fun k hk => (hU k (hsub k hk)).measurableSet) (fun k hk => hUI k (hsub k hk))
    have hsum : convexMeasureDef_836 (a :: l) d U = convexMeasureDef_830 (d a) (U a) + convexMeasureDef_836 l d U := by simp [convexMeasureDef_836]
    have prod_prop_lem : IsAbsZmodPropPred8 S n (convexMeasureDef_836 (a :: l) d U) Z none =
        IsAbsZmodPropPred8 S n (convexMeasureDef_836 l d U) Z none ⊞₂ zmodDef_228 S n (convexMeasureDef_830 (d a) (U a)) Z := by
      rw [hsum, convex_measure_eq_lem_5826 S h_step_hyp_35408 h_mem_hyp_1354 IsConvexMeasureExistsPred82, convex_measure_eq_lem_5090]
      rfl
    have h_step_hyp_9926 : tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l d U) Z none) (zmodDef_228 S n (convexMeasureDef_830 (d a) (U a)) Z) = 0 := by
      have h1 := convex_measure_eq_lem_1360 S h_mem_hyp_1354 h_step_hyp_35408 IsConvexMeasureExistsPred82 none
      rw [show zmodDef_228 S n (convexMeasureDef_830 (d a) (U a)) Z = IsAbsZmodPropPred8 S n (convexMeasureDef_830 (d a) (U a)) Z none from rfl, h1,
        convex_measure_eq_of_measurable_lem_80 l (fun k hk => hd k (hsub k hk)) (fun k hk => (hU k (hsub k hk)).measurableSet)
          (fun k hk => hUI k (hsub k hk)) h_step_hyp_35408]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact convex_measure_eq_zero_of_disjoint_lem_8 (prop_fld_1338 k (hsub k hk) a matrix_linear_mem_lem_2736 fun h => matrix_linear_ne_zero_lem_686 (h ▸ hk)) _ _
    have hpos : 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l d U) Z none)) (τ a) :=
      (hτ a matrix_linear_mem_lem_2736).pos _ ((abs_eq_lem_228 S h_mem_hyp_1354 IsConvexMeasureExistsPred82 none).convex_measure_eq_lem_7594 IsConvexMeasureExistsPred82.1)
    have h_mem_hyp_3566 := convex_measure_le_of_zmod_lem_26 S hW (hU a matrix_linear_mem_lem_2736) (hUI a matrix_linear_mem_lem_2736) IsConvexMeasureExistsPred82 (hd a matrix_linear_mem_lem_2736) (hfd a matrix_linear_mem_lem_2736) (hgd a matrix_linear_mem_lem_2736) (hτ a matrix_linear_mem_lem_2736) hw
      (z₀ := IsAbsZmodPropPred8 S n (convexMeasureDef_836 l d U) Z none) (by rw [h_step_hyp_9926]; exact hpos)
    have ih' := ih hl' (fun k hk => hU k (hsub k hk)) (fun k hk => hUI k (hsub k hk))
      (fun k hk k' hk' => prop_fld_1338 k (hsub k hk) k' (hsub k' hk')) (fun k hk => hd k (hsub k hk))
      (fun k hk => hfd k (hsub k hk)) (fun k hk => hgd k (hsub k hk)) (fun k hk => hτ k (hsub k hk))
    rw [List.map_cons, List.sum_cons, prod_prop_lem]
    have matrix_linear_exists_lem_288 : Node2.IsConvexMeasureExistsPred2 p none = OnePoint.infty := rfl
    rw [matrix_linear_exists_lem_288] at ih'
    rw [matrix_linear_exists_lem_288]
    linarith

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs2076
