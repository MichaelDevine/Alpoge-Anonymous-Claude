module

public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureIff
public import Proofs.ConvexMeasure.AnalyticZeroFreeZmod290

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem zmod_prop_lem_4 {q D Ω P : ℕ} [NeZero q] [NeZero D] (hP : 1 ≤ P) (h_step_hyp_61992 : 1 ≤ Ω) {X'' : towerBound → ZMod q}
    {Y₀ : towerBound → ZMod D} (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X'' Y₀)) :
    let X : towerBound → ZMod q := fun ω => X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)
    let τ₀ : ℝ := 10 * ((P : ℝ) * D / q + (Ω : ℝ) / D + (P : ℝ) / Ω)
    ∃ (C : towerBound → ℕ) (Y' : towerBound → ZMod D), IsConvexMeasureEqPred184 C (mvpoly_poly_eq_lem_28 X'' Y₀) ∧ Indep C X'' ∧ IsConvexMeasureEqPred184 Y' (mvpoly_poly_eq_lem_28 X Y₀) ∧
      IsConvexMeasureEqPred184 Y₀ (mvpoly_poly_eq_lem_28 X Y') ∧ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y') ∧
      ∃ (f : ZMod q × ℕ → ZMod P × ℕ × ZMod D) (g : ZMod P × ℕ × ZMod D → ZMod q × ℕ),
        card_abs_prod_le_lem (fun ω => f (X'' ω, C ω) ≠ (((X ω).val : ZMod P), (X ω).val / Ω, Y' ω)) ≤ τ₀ ∧
        card_abs_prod_le_lem (fun ω => g (((X ω).val : ZMod P), (X ω).val / Ω, Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀ := by
  intro X τ₀
  have hPp : 0 < P := hP
  have h_lt_hyp_1788 : 0 < Ω := h_step_hyp_61992
  refine ⟨fun ω => ConvexMeasureNs540.abelianHeightsDef_4 P Ω (X'' ω) (Y₀ ω), fun ω => ConvexMeasureNs540.zmodZmodDef_160 P Ω (X'' ω) (Y₀ ω),
    ?_, ?_, ?_, ?_, ?_, ConvexMeasureNs540.polynomial_rings_prop_of_has_deriv_lem P Ω, ConvexMeasureNs540.deriv_coeff_eq_zero_of_diff_has_deriv_lem P Ω, ?_, ?_⟩
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show ConvexMeasureNs540.abelianHeightsDef_4 P Ω (X'' ω) (Y₀ ω) = ConvexMeasureNs540.abelianHeightsDef_4 P Ω (X'' ω') (Y₀ ω')
    rw [h1, h2]
  · have val_fld_1674 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X'' fun ω => ConvexMeasureNs540.zmodZmodDef_110 P Ω (X'' ω) (Y₀ ω)) :=
      hU.comp (convex_measure_eq_lem_4216 (ConvexMeasureNs540.zmodDef_126 P Ω))
    obtain ⟨-, -, hind⟩ := convex_measure_iff_lem_102.1 val_fld_1674
    refine hind.symm.mono ?_ (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 X'')
    intro ω ω' h
    have h' : ConvexMeasureNs540.zmodZmodDef_110 P Ω (X'' ω) (Y₀ ω) = ConvexMeasureNs540.zmodZmodDef_110 P Ω (X'' ω') (Y₀ ω') := h
    show ConvexMeasureNs540.abelianHeightsDef_4 P Ω (X'' ω) (Y₀ ω) = ConvexMeasureNs540.abelianHeightsDef_4 P Ω (X'' ω') (Y₀ ω')
    unfold ConvexMeasureNs540.abelianHeightsDef_4
    rw [h']
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h_eq_hyp_8490 : ConvexMeasureNs540.zmodZmodDef_244 P (X'' ω) (Y₀ ω) = ConvexMeasureNs540.zmodZmodDef_244 P (X'' ω') (Y₀ ω') := h1
    show ConvexMeasureNs540.zmodZmodDef_160 P Ω (X'' ω) (Y₀ ω) = ConvexMeasureNs540.zmodZmodDef_160 P Ω (X'' ω') (Y₀ ω')
    unfold ConvexMeasureNs540.zmodZmodDef_160
    rw [h_eq_hyp_8490, h2]
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h_eq_hyp_8490 : ConvexMeasureNs540.zmodZmodDef_244 P (X'' ω) (Y₀ ω) = ConvexMeasureNs540.zmodZmodDef_244 P (X'' ω') (Y₀ ω') := h1
    have h2' : ConvexMeasureNs540.zmodZmodDef_160 P Ω (X'' ω) (Y₀ ω) = ConvexMeasureNs540.zmodZmodDef_160 P Ω (X'' ω') (Y₀ ω') := h2
    unfold ConvexMeasureNs540.zmodZmodDef_160 at h2'
    rw [h_eq_hyp_8490] at h2'
    exact add_right_cancel h2'
  · exact (hU.comp (convex_measure_eq_lem_4216 (ConvexMeasureNs540.zmodDef_290 P))).comp (convex_measure_eq_lem_4216 (ConvexMeasureNs540.zmodDef_306 P Ω))
  · refine le_trans (ConvexMeasureNs540.convex_measure_le_lem_3416 ?_) (ConvexMeasureNs540.convex_measure_le_of_zmod_lem_58 P Ω hP h_step_hyp_61992 hU)
    intro ω hω hg
    exact hω (ConvexMeasureNs540.zmod_eq_lem_476 P Ω hPp h_lt_hyp_1788 hg).1
  · refine le_trans (ConvexMeasureNs540.convex_measure_le_lem_3416 ?_) (ConvexMeasureNs540.convex_measure_le_of_zmod_lem_58 P Ω hP h_step_hyp_61992 hU)
    intro ω hω hg
    exact hω (ConvexMeasureNs540.zmod_eq_lem_476 P Ω hPp h_lt_hyp_1788 hg).2

end AnalyticZeroFree
