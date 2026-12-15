module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1406

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem core_arithmetic_prop_of_inj_lem_2 {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (X₀ : towerBound → MatrixLinearNs2330 𝓔 N) (D : towerBound → (MatrixLinearNs1586 κ m → ZMod N₁)) (B' : towerBound → MatrixLinearNs796 (κ := κ) Q)
    (h : MatrixLinearNs1134 (fun o => (X₀ o, D o, B' o))) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' (fun o => zmodDef_64 (X₀ o) (D o))) ∧
    Loc X₀ ∧ Loc D ∧ Loc B' ∧ Loc (fun o => convexMeasureDef_326 1 (B' o) (X₀ o)) ∧
    Indep (mvpoly_poly_eq_lem_28 X₀ D) B' ∧ Indep X₀ (mvpoly_poly_eq_lem_28 (fun o => convexMeasureDef_326 1 (B' o) (X₀ o)) D) ∧
    IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (fun o => convexMeasureDef_326 1 (B' o) (X₀ o)) X₀) (mvpoly_poly_eq_lem_28 B' X₀) ∧
    IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 B' X₀) (mvpoly_poly_eq_lem_28 (fun o => convexMeasureDef_326 1 (B' o) (X₀ o)) X₀) := by
  classical
  have hL : Loc (fun o => (X₀ o, D o, B' o)) := h.1
  have h_step_hyp_16948 : ∀ (b : MatrixLinearNs796 (κ := κ) Q) (x : MatrixLinearNs2330 𝓔 N), convexMeasureDef_326 (-1) (convexMeasureDef_326 1 b x) x = b := by
    intro b x
    funext α
    simp only [convexMeasureDef_326]
    push_cast
    ring
  have h_mem_hyp_1448 : ∀ (b : MatrixLinearNs796 (κ := κ) Q) (x : MatrixLinearNs2330 𝓔 N), convexMeasureDef_326 1 (convexMeasureDef_326 (-1) b x) x = b := by
    intro b x
    funext α
    simp only [convexMeasureDef_326]
    push_cast
    ring
  let e₁ : MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod N₁) × MatrixLinearNs796 (κ := κ) Q ≃
      (MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N) × (MatrixLinearNs1586 κ m → ZMod N₁) :=
    { toFun := fun p => ((p.2.2, zmodDef_64 p.1 p.2.1), p.2.1)
      invFun := fun q => ((q.1.2.1, fun α => q.1.2.2 α - ((q.2 α).val : ZMod N)), q.2, q.1.1)
      left_inv := by
        rintro ⟨⟨e, r⟩, d, b⟩
        show ((e, fun α => r α + ((d α).val : ZMod N) - ((d α).val : ZMod N)), d, b) = ((e, r), d, b)
        simp only [add_sub_cancel_right]
      right_inv := by
        rintro ⟨⟨b, ⟨e, r⟩⟩, d⟩
        show ((b, (e, fun α => r α - ((d α).val : ZMod N) + ((d α).val : ZMod N))), d) = ((b, (e, r)), d)
        simp only [sub_add_cancel] }
  have h1 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B' (fun o => zmodDef_64 (X₀ o) (D o))) D) := convex_measure_eq_lem_4042 h e₁
  let e₂ : MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod N₁) × MatrixLinearNs796 (κ := κ) Q ≃
      MatrixLinearNs2330 𝓔 N × MatrixLinearNs796 (κ := κ) Q × (MatrixLinearNs1586 κ m → ZMod N₁) :=
    { toFun := fun p => (p.1, convexMeasureDef_326 1 p.2.2 p.1, p.2.1)
      invFun := fun q => (q.1, q.2.2, convexMeasureDef_326 (-1) q.2.1 q.1)
      left_inv := by
        rintro ⟨x, d, b⟩
        show (x, d, convexMeasureDef_326 (-1) (convexMeasureDef_326 1 b x) x) = (x, d, b)
        rw [h_step_hyp_16948]
      right_inv := by
        rintro ⟨x, c, d⟩
        show (x, convexMeasureDef_326 1 (convexMeasureDef_326 (-1) c x) x, d) = (x, c, d)
        rw [h_mem_hyp_1448] }
  have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X₀ (mvpoly_poly_eq_lem_28 (fun o => convexMeasureDef_326 1 (B' o) (X₀ o)) D)) := convex_measure_eq_lem_4042 h e₂
  have h3 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X₀ D) B') := convex_measure_eq_lem_4042 h (Equiv.prodAssoc _ _ _).symm
  refine ⟨convex_measure_eq_lem_6298 h1, Loc.convex_measure_eq_lem_7476 hL (fun _ _ hh => congrArg Prod.fst hh),
    Loc.convex_measure_eq_lem_7476 hL (fun _ _ hh => congrArg (fun p => p.2.1) hh),
    Loc.convex_measure_eq_lem_7476 hL (fun _ _ hh => congrArg (fun p => p.2.2) hh),
    Loc.convex_measure_eq_lem_7476 hL (fun _ _ hh => congrArg (fun p => convexMeasureDef_326 1 p.2.2 p.1) hh),
    (convex_measure_iff_lem_102.1 h3).2.2, (convex_measure_iff_lem_102.1 h2).2.2, ?_, ?_⟩
  · intro ω ω' hh
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at hh ⊢
    exact ⟨by rw [hh.1, hh.2], hh.2⟩
  · intro ω ω' hh
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at hh ⊢
    refine ⟨?_, hh.2⟩
    rw [← h_step_hyp_16948 (B' ω) (X₀ ω), hh.1, hh.2, h_step_hyp_16948]

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1406
