module
public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6
public import Proofs.ConvexMeasure.ConvexMeasureNs638ConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1096

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.Filter

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ Θ : Type} [Fintype Γ] [Fintype Θ]

theorem combinatorics_graph_eq_lem_3424 {y y' : ConvexMeasureNs1988 w Γ} (h : y.Y = y'.Y) : y = y' := by
  obtain ⟨Y, e, m, f⟩ := y
  obtain ⟨Y', e', m', f'⟩ := y'
  dsimp only at h
  subst h
  rfl

theorem convex_measure_eq_lem_3854 {y y' y'' : ConvexMeasureNs1988 w Γ} {e e' : ℝ} (h : PolynomialRingsNs52.MatrixLinearExpansionNs y y' e) (h' : PolynomialRingsNs52.MatrixLinearExpansionNs y' y'' e') :
    PolynomialRingsNs52.MatrixLinearExpansionNs y y'' (e + e') := by
  intro X hX
  exact (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem artin_galois_subset_lem_36 {y y' : ConvexMeasureNs1988 w Γ} {e e' : ℝ} (h : PolynomialRingsNs52.MatrixLinearExpansionNs y y' e) (he : e ≤ e') : PolynomialRingsNs52.MatrixLinearExpansionNs y y' e' := by
  intro X hX
  exact (h X hX).trans he

theorem convex_measure_eq_lem_7210 (c ρ : ℝ≥0) (φ : Γ → Θ) (y : ConvexMeasureNs1988 w Γ) :
    ConvexMeasureNs1988.smul c (PolynomialRingsNs52.convex_measure_prop_lem_130 ρ φ y) = PolynomialRingsNs52.convex_measure_prop_lem_130 (c * ρ) φ (ConvexMeasureNs1988.smul c y) := by
  apply combinatorics_graph_eq_lem_3424
  funext X
  show c • (y.Y X ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o)) =
    c • y.Y X ⊞₂ (c * ρ) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o)
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_5054, smul_smul]

theorem convex_measure_eq_lem_4850 (ρ ρ' : ℝ≥0) (φ : Γ → Θ) (y : ConvexMeasureNs1988 w Γ) :
    PolynomialRingsNs52.convex_measure_prop_lem_130 ρ φ (PolynomialRingsNs52.convex_measure_prop_lem_130 ρ' φ y) = PolynomialRingsNs52.convex_measure_prop_lem_130 (ρ' + ρ) φ y := by
  apply combinatorics_graph_eq_lem_3424
  funext X
  exact PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_zero_lem_602 _ _ _ _

theorem convex_measure_eq_lem_426 (ρ : ℝ≥0) (u : ConvexMeasureNs1988 w Γ) : PolynomialRingsNs52.convex_measure_prop_lem_130 ρ id u = PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 ρ) u := by
  apply combinatorics_graph_eq_lem_3424
  funext X
  exact CoreArithmeticNs3666.convex_measure_eq_lem_5090 _ _

theorem convex_measure_eq_lem_3066 (ρ : ℝ≥0) : (ConvexMeasureNs1988.coreArithmeticDef_2316 ρ : ConvexMeasureNs1988 w Γ) = PolynomialRingsNs52.convex_measure_prop_lem_130 ρ id PolynomialRingsNs52.mvpoly_poly_eq_lem_20 := by
  apply combinatorics_graph_eq_lem_3424
  funext X
  exact (CoreArithmeticNs3666.convex_measure_eq_lem_2438 _).symm

theorem convex_measure_eq_lem_1274 (P Q : ConvexMeasureNs1988 w Γ) (a b : ℝ≥0) :
    PolynomialRingsNs52.add (PolynomialRingsNs52.add P (ConvexMeasureNs1988.smul a Q)) (ConvexMeasureNs1988.smul b Q) = PolynomialRingsNs52.add P (ConvexMeasureNs1988.smul (a + b) Q) := by
  apply combinatorics_graph_eq_lem_3424
  funext X
  exact PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_zero_lem_602 _ _ _ _

theorem convex_measure_prop_lem_286 (θ ρ : ℝ≥0) (hθ : 0 < θ) (h_lt_hyp_2 : θ ≤ ρ) (y : ConvexMeasureNs1988 w Γ) :
    PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.card_prop_lem_8 θ (PolynomialRingsNs52.convex_measure_prop_lem_130 ρ id y)) (PolynomialRingsNs52.convex_measure_prop_lem_130 (ρ - θ) id y) 0 := by
  set Z := PolynomialRingsNs52.convex_measure_prop_lem_130 (ρ - θ) id y with IsConvexMeasureExistsPred82
  have hY : ∀ X, (ConvexMeasureNs1988.smul θ (ConvexMeasureNs1988.smul θ⁻¹ Z)).Y X = Z.Y X := by
    intro X
    show θ • θ⁻¹ • Z.Y X = Z.Y X
    rw [smul_smul, mul_inv_cancel₀ hθ.ne', one_smul]
  have h1 : PolynomialRingsNs52.convex_measure_prop_lem_130 ρ id y = PolynomialRingsNs52.add (ConvexMeasureNs1988.smul θ (ConvexMeasureNs1988.smul θ⁻¹ Z)) (ConvexMeasureNs1988.coreArithmeticDef_2316 θ) := by
    apply combinatorics_graph_eq_lem_3424
    funext X
    show _ = (ConvexMeasureNs1988.smul θ (ConvexMeasureNs1988.smul θ⁻¹ Z)).Y X ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X
    rw [hY X]
    show y.Y X ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => id (X o)) =
      (y.Y X ⊞₂ (ρ - θ) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => id (X o))) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => id (X o))
    rw [PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_zero_lem_602, tsub_add_cancel_of_le h_lt_hyp_2]
  have key := ArtinDedekindLSeries.Filter.ConvexMeasureNs638.convex_measure_prop_lem_568 (ConvexMeasureNs1988.smul θ⁻¹ Z) θ
  rw [h1]
  intro X hX
  have h := key X hX
  rw [hY X] at h
  exact h

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1096
