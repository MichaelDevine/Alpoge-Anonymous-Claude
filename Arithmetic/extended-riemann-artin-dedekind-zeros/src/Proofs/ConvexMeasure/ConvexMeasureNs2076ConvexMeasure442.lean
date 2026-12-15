module
public import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasure836
public import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs188CoreArithmeticEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1702MeasurablePrimeLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs2076
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n r : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

def convexMeasureDef_442 {α : Type} (l : List α) (u : α → CurveReduction p W.M) : CurveReduction p W.M := (l.map u).foldr (· ⊞₂ ·) 0

private theorem convex_measure_eq_lem_2600 {α : Type} (a : α) (l : List α) (u : α → CurveReduction p W.M) :
    convexMeasureDef_442 (a :: l) u = u a ⊞₂ convexMeasureDef_442 l u := rfl

private theorem convex_measure_eq_zero_lem_502 (s : OnePoint (AlgClosureLoc6 p)) : (0 : CurveReduction p W.M).convex_measure_eq_lem_120 s = 0 := by
  simpa using ConvexMeasureNs1422.convex_measure_le_lem_1786 (0 : CurveReduction p W.M) s 0

private theorem convex_measure_eq_zero_lem_406 : (0 : CurveReduction p W.M).ConvexMeasureNs310 ∧ (0 : CurveReduction p W.M).matrix_linear_le_lem_12 = 0 := by
  have h := ConvexMeasureNs1422.sum_eq_lem_966 (ξ := (0 : CurveReduction p W.M)) (a := 0)
  simp only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, ENNReal.coe_zero, zero_mul] at h
  exact ⟨by simp [ConvexMeasureNs1422.ConvexMeasureNs310, h], by simp [ConvexMeasureNs1422.matrix_linear_le_lem_12, h]⟩

private theorem convex_measure_le_of_disjoint_lem_2 (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {ι : Type} {U : ι → Set ℝ} {c : ι → Fin (r + 1) → ℕ → ℝ≥0}
    {T : ι → CurveReduction p W.M} (l : List ι) (hl : l.Nodup) (hU : ∀ k ∈ l, IsOpen (U k))
    (hUI : ∀ k ∈ l, U k ⊆ matrix_linear_eq_lem_80 p) (prop_fld_1338 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    (hc : ∀ k ∈ l, IsConvexMeasureEqZeroPred4 n (c k)) (h_mem_hyp_3966 : ∀ k ∈ l, IsConvexMeasureLePred148 p (convexMeasureDef_830 (c k) (U k)))
    (hT : ∀ k ∈ l, ZmodStruct46 S n (U k) Z 0 (c k) (T k)) :
    (convexMeasureDef_442 l T).ConvexMeasureNs310 ∧ (convexMeasureDef_442 l T).matrix_linear_le_lem_12 ≤ (l.map fun k => (T k).matrix_linear_le_lem_12).sum ∧
      (∀ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Z = Z → ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) (convexMeasureDef_442 l T) = convexMeasureDef_442 l T) ∧
      (∀ v : Node2, (convexMeasureDef_442 l T).convex_measure_eq_lem_120 (Node2.IsConvexMeasureExistsPred2 p v) = IsAbsZmodPropPred8 S n (convexMeasureDef_836 l c U) Z v) ∧
      ∀ ξ : CurveReduction p W.M, (l.map fun k => tensorLiouvilleDef_126 ξ (T k)).sum ≤ tensorLiouvilleDef_126 ξ (convexMeasureDef_442 l T) := by
  induction l with
  | nil =>
    obtain ⟨h_step_hyp_12380, h0d⟩ := convex_measure_eq_zero_lem_406 (p := p) (W := W)
    refine ⟨h_step_hyp_12380, by simp [convexMeasureDef_442, h0d], fun g _ => FilteredRingGrading.convex_measure_eq_zero_lem_252 _ _ _, fun v => ?_, fun ξ => ?_⟩
    · simp only [convex_measure_eq_of_measurable_lem_168 S IsConvexMeasureExistsPred82 [] (by simp) (by simp) (by simp) v, List.map_nil, List.foldr_nil]
      exact convex_measure_eq_zero_lem_502 _
    · simp [convexMeasureDef_442]
  | cons a l ih =>
    have ha : a ∈ a :: l := List.mem_cons_self ..
    have hsub : ∀ k ∈ l, k ∈ a :: l := fun k hk => List.mem_cons_of_mem a hk
    have hna : a ∉ l := (List.nodup_cons.1 hl).1
    have h_step_hyp_2074 : ∀ k ∈ a :: l, MeasurableSet (U k) := fun k hk => (hU k hk).measurableSet
    obtain ⟨h_step_hyp_43324, h_step_hyp_6462, h_step_hyp_51506, ihn, ihp⟩ := ih (List.nodup_cons.1 hl).2
      (fun k hk => hU k (hsub k hk)) (fun k hk => hUI k (hsub k hk))
      (fun k hk k' hk' => prop_fld_1338 k (hsub k hk) k' (hsub k' hk')) (fun k hk => hc k (hsub k hk))
      (fun k hk => h_mem_hyp_3966 k (hsub k hk)) (fun k hk => hT k (hsub k hk))
    have h_step_hyp_35408 := hT a ha
    rw [convex_measure_eq_lem_2600]
    refine ⟨h_step_hyp_35408.convex_measure_eq_lem_2858.box h_step_hyp_43324, ?_, ?_, ?_, ?_⟩
    · have hb : (T a ⊞₂ convexMeasureDef_442 l T).PolynomialRingsNs64 ≤ (T a).PolynomialRingsNs64 + (convexMeasureDef_442 l T).PolynomialRingsNs64 := ConvexMeasureNs1422.convex_measure_le_lem_2572 _ _
      have h1 : (T a ⊞₂ convexMeasureDef_442 l T).matrix_linear_le_lem_12 ≤ (T a).matrix_linear_le_lem_12 + (convexMeasureDef_442 l T).matrix_linear_le_lem_12 := by
        unfold ConvexMeasureNs1422.matrix_linear_le_lem_12
        rw [← ENNReal.toReal_add h_step_hyp_35408.convex_measure_eq_lem_2858 h_step_hyp_43324]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h_step_hyp_35408.convex_measure_eq_lem_2858, h_step_hyp_43324⟩) hb
      simp only [List.map_cons, List.sum_cons]
      linarith
    · intro g hg
      have h_cont_hyp_126 : ∀ y : W.M.F, ConvexMeasureNs826.matrix_linear_prop_lem_2170 (W.act.hom g) (W.prop_fld_1460 g Unit) y = g • y := fun y => rfl
      rw [AnalyticZeroFree.ConvexMeasureNs1702.convex_measure_eq_lem_1314, h_step_hyp_51506 g hg]
      congr 1
      exact ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun t => by rw [ConvexMeasureNs1422.matrix_eq_lem_2718, h_cont_hyp_126]; exact h_step_hyp_35408.fix t g hg
    · intro v
      have h_step_hyp_1454 : primeSumPrimeDef p n (convexMeasureDef_830 (c a) (U a)) (convexMeasureDef_836 l c U) = 0 := by
        rw [convex_measure_eq_of_measurable_lem_170 l (fun k hk => hc k (hsub k hk)) (fun k hk => h_step_hyp_2074 k (hsub k hk))
          (fun k hk => hUI k (hsub k hk)) (convex_measure_prop_of_measurable_lem_98 (hc a ha) (h_step_hyp_2074 a ha) (hUI a ha))]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
        exact convex_measure_eq_zero_of_disjoint_lem_8 (prop_fld_1338 a ha k (hsub k hk) fun e => hna (by subst e; exact hk)) _ _
      have sum_le_lem_332 : 0 ≤ tensorLiouvilleDef_126 (T a) (convexMeasureDef_442 l T) := by
        refine le_trans ?_ (ihp (T a))
        refine List.sum_nonneg fun x hx => ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
        exact convex_measure_le_lem_2406 IsConvexMeasureExistsPred82.1 h_step_hyp_35408.fix (hT k (hsub k hk)).pos
      have matrix_eq_lem_2288 := h_step_hyp_35408.val_fld_6112 (h_mem_hyp_3966 a ha) v
      have h_diff_on_diff_eventually_hyp : tensorLiouvilleDef_126 ((T a).convex_measure_eq_lem_120 (Node2.IsConvexMeasureExistsPred2 p v)) ((convexMeasureDef_442 l T).convex_measure_eq_lem_120 (Node2.IsConvexMeasureExistsPred2 p v)) ≤ tensorLiouvilleDef_126 (T a) (convexMeasureDef_442 l T) := by
        rw [matrix_eq_lem_2288, ihn v, convex_measure_eq_lem_1360 S (convex_measure_prop_of_measurable_lem_98 (hc a ha) (h_step_hyp_2074 a ha) (hUI a ha))
          (convex_measure_prop_of_measurable_lem_42 l (fun k hk => hc k (hsub k hk)) (fun k hk => h_step_hyp_2074 k (hsub k hk))
            (fun k hk => hUI k (hsub k hk))) IsConvexMeasureExistsPred82 v, h_step_hyp_1454]
        exact sum_le_lem_332
      have hR : IsAbsZmodPropPred8 S n (convexMeasureDef_836 (a :: l) c U) Z v =
          IsAbsZmodPropPred8 S n (convexMeasureDef_830 (c a) (U a)) Z v ⊞₂ IsAbsZmodPropPred8 S n (convexMeasureDef_836 l c U) Z v := by
        simp only [convex_measure_eq_of_measurable_lem_168 S IsConvexMeasureExistsPred82 (a :: l) hc h_step_hyp_2074 hUI v,
          convex_measure_eq_of_measurable_lem_168 S IsConvexMeasureExistsPred82 l (fun k hk => hc k (hsub k hk)) (fun k hk => h_step_hyp_2074 k (hsub k hk))
            (fun k hk => hUI k (hsub k hk)) v, List.map_cons, List.foldr_cons]
      rw [ConvexMeasureNs1422.convex_measure_eq_lem_4980 _ _ _ h_diff_on_diff_eventually_hyp, matrix_eq_lem_2288, ihn v, hR]
    · intro ξ
      simp only [List.map_cons, List.sum_cons]
      have h1 := ihp ξ
      have h2 := CoreArithmeticNs3666.convex_measure_le_lem_3684 ξ (T a) (convexMeasureDef_442 l T)
      linarith

theorem convex_measure_le_of_disjoint_lem_6 (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {ι : Type} (l : List ι) (hl : l.Nodup) {U : ι → Set ℝ}
    (hU : ∀ k ∈ l, IsOpen (U k)) (hUI : ∀ k ∈ l, U k ⊆ matrix_linear_eq_lem_80 p)
    (prop_fld_1338 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    {c : ι → Fin (r + 1) → ℕ → ℝ≥0} (hc : ∀ k ∈ l, IsConvexMeasureEqZeroPred4 n (c k))
    (h_mem_hyp_3966 : ∀ k ∈ l, IsConvexMeasureLePred148 p (convexMeasureDef_830 (c k) (U k))) {T : ι → CurveReduction p W.M}
    (hT : ∀ k ∈ l, ZmodStruct46 S n (U k) Z 0 (c k) (T k)) :
    (convexMeasureDef_442 l T).ConvexMeasureNs310 ∧ (convexMeasureDef_442 l T).matrix_linear_le_lem_12 ≤ (l.map fun k => (T k).matrix_linear_le_lem_12).sum ∧
      (∀ s, ConvexMeasureConeNs2 Z ((convexMeasureDef_442 l T).convex_measure_eq_lem_120 s)) ∧
      (∀ v : Node2, (convexMeasureDef_442 l T).convex_measure_eq_lem_120 (Node2.IsConvexMeasureExistsPred2 p v) = IsAbsZmodPropPred8 S n (convexMeasureDef_836 l c U) Z v) ∧
      ∀ ξ : CurveReduction p W.M, (l.map fun k => tensorLiouvilleDef_126 ξ (T k)).sum ≤ tensorLiouvilleDef_126 ξ (convexMeasureDef_442 l T) := by
  obtain ⟨hf, hd, hh, hn, hp⟩ := convex_measure_le_of_disjoint_lem_2 S IsConvexMeasureExistsPred82 l hl hU hUI prop_fld_1338 hc h_mem_hyp_3966 hT
  refine ⟨hf, hd, fun s g hg => ?_, hn, hp⟩
  calc g • (convexMeasureDef_442 l T).convex_measure_eq_lem_120 s = ConvexMeasureNs826.matrix_linear_prop_lem_2170 (W.act.hom g) (W.prop_fld_1460 g Unit) ((convexMeasureDef_442 l T).convex_measure_eq_lem_120 s) := rfl
    _ = (ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) (convexMeasureDef_442 l T)).convex_measure_eq_lem_120 s := (ConvexMeasureNs1422.matrix_eq_lem_2718 _ _ _ _).symm
    _ = (convexMeasureDef_442 l T).convex_measure_eq_lem_120 s := by rw [hh g hg]

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs2076
