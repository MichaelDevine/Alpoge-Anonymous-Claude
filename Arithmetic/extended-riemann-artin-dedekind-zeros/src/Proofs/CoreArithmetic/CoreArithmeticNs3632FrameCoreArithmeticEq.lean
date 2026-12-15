module

public import Proofs.CoreArithmetic.CoreArithmeticNs1950ZmodEq154

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632

open ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632.CoreArithmeticNs1950

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs810

section ConvexMeasureNs406
variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ Δ Δ' : Type} [Fintype Γ]

theorem core_arithmetic_eq_lem_13502 {β : towerBound → Δ} (hβ : Loc β) {Z : towerBound → Δ'} (h : Indep β Z) {y y' : w.A.M.F}
    (hy : ConvexMeasureConeNs2 Z y) (hy' : ConvexMeasureConeNs2 Z y') :
    IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β ⊞₂ (y ⊞₂ y') = (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β ⊞₂ y) ⊞₂ y' :=
  (convex_measure_eq_lem_3186 h (convex_measure_eq_lem_3042 hβ) (convex_measure_eq_lem_6708 hβ) hy hy').2

theorem core_arithmetic_eq_of_abs_lem_46 {ι : Type} (P : ι → ConvexMeasureNs1988 w Γ) {B B' : towerBound → Γ} :
    ∀ l : List ι, (∀ j ∈ l, (P j).Y B = (P j).Y B') →
      ((l.map P).foldr add mvpoly_poly_eq_lem_20).Y B = ((l.map P).foldr add mvpoly_poly_eq_lem_20).Y B'
  | [], _ => rfl
  | j :: l, h => by
    simp only [List.map_cons, List.foldr_cons]
    show (P j).Y B ⊞₂ _ = (P j).Y B' ⊞₂ _
    rw [h j List.mem_cons_self, core_arithmetic_eq_of_abs_lem_46 P l fun k hk => h k (List.mem_cons_of_mem _ hk)]

theorem abs_le_lem_1918 {ι : Type} {β : towerBound → Δ} (hβ : Loc β) (P : ι → ConvexMeasureNs1988 w Γ) {B B' : towerBound → Γ}
    (hB : MatrixLinearNs1134 B) (hB' : MatrixLinearNs1134 B') (h_le_hyp_1734 : Indep β B) (h_step_hyp_3522 : Indep β B') (i₀ : ι)
    (hP : ∀ i, i ≠ i₀ → (P i).Y B = (P i).Y B') :
    ∀ l : List ι, l.Nodup →
      dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β ⊞₂ ((l.map P).foldr add mvpoly_poly_eq_lem_20).Y B)
          (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β ⊞₂ ((l.map P).foldr add mvpoly_poly_eq_lem_20).Y B') ≤
        dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β ⊞₂ (P i₀).Y B) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β ⊞₂ (P i₀).Y B')
  | [], _ => by
    show dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β ⊞₂ (0 : w.A.M.F)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β ⊞₂ (0 : w.A.M.F)) ≤ _
    rw [dist_self]
    exact dist_nonneg
  | i :: l, hl => by
    obtain ⟨artin_galois_eq_lem_4524, hnd⟩ := List.nodup_cons.1 hl
    simp only [List.map_cons, List.foldr_cons]
    set R : ConvexMeasureNs1988 w Γ := (l.map P).foldr add mvpoly_poly_eq_lem_20 with h_step_hyp_33862
    show dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β ⊞₂ ((P i).Y B ⊞₂ R.Y B))
      (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β ⊞₂ ((P i).Y B' ⊞₂ R.Y B')) ≤ _
    by_cases hi : i = i₀
    · subst hi
      have hR : R.Y B = R.Y B' :=
        core_arithmetic_eq_of_abs_lem_46 P l fun j hj => hP j fun hji => artin_galois_eq_lem_4524 (hji ▸ hj)
      rw [core_arithmetic_eq_lem_13502 hβ h_le_hyp_1734 ((P i).fix B hB) (R.fix B hB),
        core_arithmetic_eq_lem_13502 hβ h_step_hyp_3522 ((P i).fix B' hB') (R.fix B' hB'), hR]
      refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
      simp
    · rw [convex_measure_eq_lem_5090 ((P i).Y B), convex_measure_eq_lem_5090 ((P i).Y B'),
        core_arithmetic_eq_lem_13502 hβ h_le_hyp_1734 (R.fix B hB) ((P i).fix B hB),
        core_arithmetic_eq_lem_13502 hβ h_step_hyp_3522 (R.fix B' hB') ((P i).fix B' hB'), hP i hi]
      refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
      simpa using abs_le_lem_1918 hβ P hB hB' h_le_hyp_1734 h_step_hyp_3522 i₀ hP l hnd

end ConvexMeasureNs406

section Frame
variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  [Fintype h_step_hyp_49496] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)]

theorem core_arithmetic_prop_of_zmod_lem_34 (h_le_hyp_7376 : e.MatrixLinearNs364 a Q) (J' : ∀ α, ConvexMeasureNs1988 w (ZMod (e.matrix_linear_prop_lem_860 a Q α)))
    (h_step_hyp_48312 : ∀ π, ConvexMeasureNs1988 w (ZMod (Q (e.lo π)))) {Δ : Type} {β : towerBound → Δ} (hβ : Loc β) {B B' : towerBound → Box (e.matrix_linear_prop_lem_860 a Q)}
    (hB : MatrixLinearNs1134 B) (hB' : MatrixLinearNs1134 B') (h_le_hyp_1734 : Indep β B) (h_step_hyp_3522 : Indep β B') (π₀ : Pl) (k : Δ → ℤ)
    (hk : ∀ d, (a : ℤ) ∣ k d)
    (h_step_hyp_28454 : B' = fun o => mvpolyPolyDef_248 e 0 (fun π => if π = π₀ then k (β o) else 0) (B o)) :
    dist ((zmodDef_262 e h_le_hyp_7376 J' h_step_hyp_48312).Y B ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β)
        ((zmodDef_262 e h_le_hyp_7376 J' h_step_hyp_48312).Y B' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β) ≤
      dist ((J' (e.up π₀)).Y (mvpolyPolyDef_12 (fun o => B o (e.up π₀)) (k ∘ β)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β)
        ((J' (e.up π₀)).Y (fun o => B o (e.up π₀)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β) := by
  set F := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β with h_diff_hyp_104
  set P : Pl → ConvexMeasureNs1988 w (Box (e.matrix_linear_prop_lem_860 a Q)) := fun π => add (tensorLiouvilleDef_10 (proj (e.up π)) (core_arithmetic_prop_lem_1512 _) (J' (e.up π)))
    (tensorLiouvilleDef_10 (zmodDef_90 e a π) (core_arithmetic_prop_lem_2238 e h_le_hyp_7376 π) (h_step_hyp_48312 π)) with h_eq_hyp_4996
  set I : h_step_hyp_49496 → ConvexMeasureNs1988 w (Box (e.matrix_linear_prop_lem_860 a Q)) := fun i =>
    tensorLiouvilleDef_10 (proj (e (Sum.inr i))) (core_arithmetic_prop_lem_1512 _) (J' (e (Sum.inr i))) with hId
  have h_step_hyp_39358 : zmodDef_262 e h_le_hyp_7376 J' h_step_hyp_48312 = add (sum_le_of_fin_place_lem_28 P) (sum_le_of_fin_place_lem_28 I) := rfl
  have hc : ∀ o π, (a : ℤ) ∣ (if π = π₀ then k (β o) else 0) := by
    intro o π; split_ifs
    · exact hk _
    · exact dvd_zero _
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ π, (fun o => zmodDef_90 e a π (B' o)) = fun o => zmodDef_90 e a π (B o) := by
    intro π; funext o
    simp only [h_step_hyp_28454, zmodDef_90]
    rw [core_arithmetic_eq_lem_24520 e _ (hc o)]
  have mvpoly_poly_ideal_exists_lem_42 : ∀ π, π ≠ π₀ → (fun o => B' o (e.up π)) = fun o => B o (e.up π) := by
    intro π hπ; funext o
    simp only [h_step_hyp_28454]
    rw [zmod_eq_lem_154]
    simp [hπ]
  have h_step_hyp_54020 : ∀ i, (fun o => B' o (e (Sum.inr i))) = fun o => B o (e (Sum.inr i)) := by
    intro i; funext o
    simp only [h_step_hyp_28454]
    rw [core_arithmetic_eq_lem_22846]
  have hP : ∀ π, π ≠ π₀ → (P π).Y B = (P π).Y B' := by
    intro π hπ
    show (J' (e.up π)).Y (fun o => B o (e.up π)) ⊞₂ (h_step_hyp_48312 π).Y (fun o => zmodDef_90 e a π (B o)) =
      (J' (e.up π)).Y (fun o => B' o (e.up π)) ⊞₂ (h_step_hyp_48312 π).Y (fun o => zmodDef_90 e a π (B' o))
    rw [mvpoly_poly_ideal_exists_lem_42 π hπ, polynomial_rings_le_of_mvpoly_poly_lem_152 π]
  have hI : (sum_le_of_fin_place_lem_28 I).Y B = (sum_le_of_fin_place_lem_28 I).Y B' :=
    core_arithmetic_eq_of_abs_lem_46 I _ fun i _ => by
      show (J' (e (Sum.inr i))).Y (fun o => B o (e (Sum.inr i))) =
        (J' (e (Sum.inr i))).Y (fun o => B' o (e (Sum.inr i)))
      rw [h_step_hyp_54020 i]
  rw [convex_measure_eq_lem_5090 _ F, convex_measure_eq_lem_5090 _ F, h_step_hyp_39358]
  show dist (F ⊞₂ ((sum_le_of_fin_place_lem_28 P).Y B ⊞₂ (sum_le_of_fin_place_lem_28 I).Y B)) (F ⊞₂ ((sum_le_of_fin_place_lem_28 P).Y B' ⊞₂ (sum_le_of_fin_place_lem_28 I).Y B')) ≤ _
  rw [core_arithmetic_eq_lem_13502 hβ h_le_hyp_1734 ((sum_le_of_fin_place_lem_28 P).fix B hB) ((sum_le_of_fin_place_lem_28 I).fix B hB),
    core_arithmetic_eq_lem_13502 hβ h_step_hyp_3522 ((sum_le_of_fin_place_lem_28 P).fix B' hB') ((sum_le_of_fin_place_lem_28 I).fix B' hB'), hI]
  refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
  rw [dist_self, add_zero]
  refine le_trans (abs_le_lem_1918 hβ P hB hB' h_le_hyp_1734 h_step_hyp_3522 π₀ hP _ (Finset.nodup_toList _)) ?_
  set U := tensorLiouvilleDef_10 (proj (e.up π₀)) (core_arithmetic_prop_lem_1512 _) (J' (e.up π₀)) with prop_fld_1338
  set V := tensorLiouvilleDef_10 (zmodDef_90 e a π₀) (core_arithmetic_prop_lem_2238 e h_le_hyp_7376 π₀) (h_step_hyp_48312 π₀) with h_mem_hyp_744
  have hV : V.Y B = V.Y B' := by
    show (h_step_hyp_48312 π₀).Y (fun o => zmodDef_90 e a π₀ (B o)) = (h_step_hyp_48312 π₀).Y (fun o => zmodDef_90 e a π₀ (B' o))
    rw [polynomial_rings_le_of_mvpoly_poly_lem_152 π₀]
  show dist (F ⊞₂ (U.Y B ⊞₂ V.Y B)) (F ⊞₂ (U.Y B' ⊞₂ V.Y B')) ≤ _
  rw [core_arithmetic_eq_lem_13502 hβ h_le_hyp_1734 (U.fix B hB) (V.fix B hB), core_arithmetic_eq_lem_13502 hβ h_step_hyp_3522 (U.fix B' hB') (V.fix B' hB'),
    hV]
  refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
  rw [dist_self, add_zero, dist_comm, convex_measure_eq_lem_5090 F, convex_measure_eq_lem_5090 F]
  have h_coeff_eq_hyp_48 : (fun o => B' o (e.up π₀)) = mvpolyPolyDef_12 (fun o => B o (e.up π₀)) (k ∘ β) := by
    funext o
    simp only [h_step_hyp_28454, mvpolyPolyDef_12, Function.comp]
    rw [zmod_eq_lem_154]
    simp
  show dist ((J' (e.up π₀)).Y (fun o => B' o (e.up π₀)) ⊞₂ F) ((J' (e.up π₀)).Y (fun o => B o (e.up π₀)) ⊞₂ F) ≤ _
  rw [h_coeff_eq_hyp_48]

end Frame

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632
