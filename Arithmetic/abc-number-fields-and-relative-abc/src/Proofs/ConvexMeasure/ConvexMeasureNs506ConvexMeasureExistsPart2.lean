import Proofs.ConvexMeasure.ConvexMeasureNs506CombinatoricsGraphNs
import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSitesPart3
import Proofs.ConvexMeasure.ConvexMeasureNs506CombinatoricsGraphNsPart4
import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasure846

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : Arithmetic2.ConvexMeasureBoxNs.CombinatoricsGraphNs s n C₀ p)
include h
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_of_zmod_lem_6 {x x' : (towerBound → ZMod (p ^ n)) → W.M.F} {X Y : towerBound → ℤ} {Q : ℤ}
    {E' L₀ : towerBound → ZMod (p ^ n)} (hx : ConvexMeasureStruct116 x)
    (hx' : ConvexMeasureStruct116 x') (le : Le x (IsMvpolyPolyIdealEqZeroPred12 W)) (h_step_hyp_59308 : MatrixLinearNs1134 L₀)
    (h_step_hyp_5094 : card_abs_prod_le_lem (fun ω => L₀ ω ≠ matrixLinearDef_666 _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (h_step_hyp_9118 : MatrixLinearNs1134 E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (h_step_hyp_42814 : card_abs_prod_le_lem (fun ω => E' ω ≠ matrixLinearDef_666 _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) ∧ card_abs_prod_le_lem (fun ω => E₁ ω ≠ matrixLinearDef_666 _ X ω ∨ E₂ ω ≠ matrixLinearDef_666 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, ConvexMeasureNs1482 s E (fun ω => X ω + Q * Y ω) →
        dist (absDef_484 (fun ω => X ω + Q * Y ω) (x (mvpolyPolyDef_42 E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * ackermannBound s := by
  obtain ⟨witt_subspace_le_lem_560, witt_subspace_eq_lem_3180⟩ := h.tendstoCardNcardDef 4
  obtain ⟨h_step_hyp_8314, witt_subspace_eq_lem_2272⟩ := h.tendstoCardNcardDef 3
  set V := fun ω => X ω + Q * Y ω with hV
  have polynomial_rings_eq_lem_1896 : IsConvexMeasureEqPred184 (matrixLinearDef_666 (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, h_step_hyp_62058, iL, idealDef_218⟩ := convex_measure_ne_lem_66 hi.symm polynomial_rings_eq_lem_1896 h_step_hyp_59308
  replace idealDef_218 := idealDef_218.trans h_step_hyp_5094
  obtain ⟨u₁, i₁⟩ := convex_measure_eq_lem_2688 (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) h_step_hyp_62058
      (convex_measure_eq_lem_6492 iL (convex_measure_eq_lem_7102 _ _))
    (by tac_step_22)
  refine ⟨_, E', matrix_linear_prop_of_lin_indep_zmod_lem_2 u₁ h_step_hyp_9118 i₁, ?_, fun E hE => ?_⟩
  · refine (convex_measure_le_lem_1206 idealDef_218 h_step_hyp_42814 fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, matrixLinearDef_666, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show mvpolyPolyDef_42 (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q =
      L from funext fun ω => by simp [mvpolyPolyDef_42], convex_measure_eq_lem_5090,
    convex_measure_eq_lem_982 iL.symm (inj_eq_lem_156 _ _) (hx'.coreArithmeticDef_824 _ h_step_hyp_9118) (hx'.eqv.polynomial_rings_exists_lem h_step_hyp_9118)
        ((hx.eqv.polynomial_rings_exists_lem h_step_hyp_62058).mono (convex_measure_eq_lem_7102 _ _))]
  have d₁ := convex_measure_le_lem_4018 h.convex_measure_le_lem_854 h.log_card_zmod_le_lem_14 hx.eqv (convex_measure_eq_lem_6786 le) h_step_hyp_62058 hi.2.1 polynomial_rings_eq_lem_1896 idealDef_218 (by linarith)
  have d₂ := sum_ne_zero_of_abs_lem h.convex_measure_le_lem_854 h.log_card_zmod_le_lem_14 hx.eqv (convex_measure_eq_lem_6786 le) h_step_hyp_62058 hE.1
    ((convex_measure_le_lem_1206 idealDef_218 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans
        (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (absDef_484 V (x L)) (x E) (x L)]
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
