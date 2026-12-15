module
public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeLogCardNe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1772

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_prop_of_inj_bij_lem_2 {Γ Δ Θ witt_fld Ω : Type} [Fintype Γ] [Fintype Δ] [DecidableEq Ω] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (φ : Γ → Θ) (ψ : Δ → witt_fld) (V : Γ → Δ → Ω)
    (b : witt_fld → Ω → Θ → Θ) (hb : ∀ e u, Function.Injective (b e u))
    (hφ : ∀ a d, φ (act a d) = b (ψ d) (V a d) (φ a)) (h_step_hyp_41136 : Ω) (t : Finset Ω) (ht : ∀ a d, V a d ∈ t)
    {τ h : ℝ} (h_step_hyp_15398 : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => V p.1 p.2 ≠ h_step_hyp_41136).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hh : Real.log t.card ≤ h) (A : towerBound → Γ) (X : towerBound → Δ) (h_log_hyp_334 : MatrixLinearNs1134 fun o => (A o, X o)) :
    dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => φ (A o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => ψ (X o)))
      (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => φ (act (A o) (X o))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => ψ (X o))) ≤
      2 * artinGaloisDef_72 τ h := by
  classical
  have h_step_hyp_42868 : PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134 (PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28 A X) := h_log_hyp_334
  have hL : PlacedTensorLiouville.MatrixLinearNs370.Loc fun o => (A o, X o) := h_log_hyp_334.1
  have h_step_hyp_430 : PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134 (PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun o => act (A o) (X o)) X) :=
    PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.wittSubspaceDef_454 h_step_hyp_42868 fun d => Equiv.ofBijective _ (hact d)
  have hI1 : PlacedTensorLiouville.MatrixLinearNs370.Indep (fun o => φ (A o)) (fun o => ψ (X o)) :=
    (PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.mvpoly_poly_val_le_lem h_step_hyp_42868).mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  have hI2 : PlacedTensorLiouville.MatrixLinearNs370.Indep (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)) :=
    (PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.mvpoly_poly_val_le_lem h_step_hyp_430).mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  rw [← (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_zero_lem_1022 (W := w.A.toConvexMeasureNs210) hI1).1,
    ← (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_zero_lem_1022 (W := w.A.toConvexMeasureNs210) hI2).1]
  have h_mem_hyp_862 : PlacedTensorLiouville.MatrixLinearNs370.Loc (PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun o => φ (A o)) (fun o => ψ (X o))) :=
    hL.comp fun p => (φ p.1, ψ p.2)
  have h_eq_hyp_6732 : PlacedTensorLiouville.MatrixLinearNs370.Loc
      (PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o))) :=
    hL.comp fun p => (φ (act p.1 p.2), ψ p.2)
  have hLU : PlacedTensorLiouville.MatrixLinearNs370.Loc fun o => V (A o) (X o) := hL.comp fun p => V p.1 p.2
  have hπ : (PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem fun o => V (A o) (X o) ≠ h_step_hyp_41136) ≤ τ := by
    have e := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_eq_lem_3454 h_step_hyp_42868 (fun p : Γ × Δ => V p.1 p.2 ≠ h_step_hyp_41136)
    rw [show (PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem fun o => V (A o) (X o) ≠ h_step_hyp_41136) = _ from e,
      Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, Fintype.card_prod]
    push_cast
    refine div_le_of_le_mul₀ (by positivity) h_step_hyp_15398 ?_
    convert hτ using 3
    rw [Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun p _ => by congr
  have linear_recurrence_eq_lem_486 := AnalyticZeroFree.combinatorics_graph_le_of_log_card_lem hLU h_eq_hyp_6732 (fun _ => h_step_hyp_41136) t (fun o => ht _ _) h_step_hyp_15398 hπ hh
  have linear_recurrence_eq_lem_500 := AnalyticZeroFree.combinatorics_graph_le_of_log_card_lem hLU h_mem_hyp_862 (fun _ => h_step_hyp_41136) t (fun o => ht _ _) h_step_hyp_15398 hπ hh
  have m1 := PlacedTensorLiouville.MatrixLinearNs370.log_card_sum_le_lem_82 (PlacedTensorLiouville.MatrixLinearNs370.Loc.mvpoly_poly_eq_lem_28 hLU h_eq_hyp_6732)
    (Z' := PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28 (PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun o => φ (A o)) (fun o => ψ (X o)))
      (PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) (by
      intro o o' h
      simp only [PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
      obtain ⟨hu, h1, h2⟩ := h
      refine ⟨⟨?_, h2⟩, h1, h2⟩
      rw [hφ, hφ, hu, h2] at h1
      exact hb _ _ h1)
  have log_sum_prod_exists_lem := PlacedTensorLiouville.MatrixLinearNs370.log_card_sum_le_lem_82 (PlacedTensorLiouville.MatrixLinearNs370.Loc.mvpoly_poly_eq_lem_28 hLU h_mem_hyp_862)
    (Z' := PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28 (PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun o => φ (A o)) (fun o => ψ (X o)))
      (PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) (by
      intro o o' h
      simp only [PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
      obtain ⟨hu, h1, h2⟩ := h
      refine ⟨⟨h1, h2⟩, ?_, h2⟩
      rw [hφ, hφ, hu, h1, h2])
  have core_arithmetic_exists_lem_758 : 0 ≤ artinGaloisDef_72 τ h := Real.sqrt_nonneg _
  have e1 : √(PlacedTensorLiouville.MatrixLinearNs370.H (PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28
        (PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun o => φ (A o)) (fun o => ψ (X o)))
        (PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) -
      PlacedTensorLiouville.MatrixLinearNs370.H (PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) ≤
      artinGaloisDef_72 τ h :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq core_arithmetic_exists_lem_758)
  have e2 : √(PlacedTensorLiouville.MatrixLinearNs370.H (PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28
        (PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun o => φ (A o)) (fun o => ψ (X o)))
        (PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) -
      PlacedTensorLiouville.MatrixLinearNs370.H (PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28 (fun o => φ (A o)) (fun o => ψ (X o)))) ≤
      artinGaloisDef_72 τ h :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq core_arithmetic_exists_lem_758)
  have hd := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_le_lem_2762 (W := w.A.toConvexMeasureNs210) h_mem_hyp_862 h_eq_hyp_6732
  linarith

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1772
