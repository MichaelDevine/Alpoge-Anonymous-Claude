module
public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasure648
public import Proofs.ConvexMeasure.ConvexMeasureNs1006ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2182ConvexMeasure370
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

theorem convex_measure_prop_of_log_lem_50 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 : ℕ} [NeZero MatrixLinearNs900],
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    h_step_hyp_43606 ≤ Real.log MatrixLinearNs900 → Real.log MatrixLinearNs900 ≤ US →
    ∀ J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η),
      ∃ val_fld_1388 : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 (convexMeasureDef_680 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)),
        MatrixLinearExpansionNs (ConvexMeasureNs1988.smul (convexMeasureDef_276 β r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)) (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) val_fld_1388)
          ((convexMeasureDef_276 β r : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) := by
  obtain ⟨c, hc⟩ := ConvexMeasureNs1006.convex_measure_prop_of_log_lem_14
  exact ⟨c, fun hN hR hlo mvpoly_poly_ideal_exists_lem_42 J => hc hN hR hlo mvpoly_poly_ideal_exists_lem_42 J⟩

theorem convex_measure_prop_lem_758 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : CombinatoricsGraphNs h η β r k₀) (hr : 1 ≤ r) (i : ℕ) :
    CoreArithmeticNs32.IsZmodEqPred6 (Φ := Unit) (r := convexMeasureDef_68 β r) (2 * r : ℝ≥0) (fun b => convexMeasureDef_680 h η β r k₀ i (b.2 : ℕ)) () =
        ArtinGaloisNs38.coreArithmeticDef_1914 (convexMeasureDef_68 β r) ((IsConvexMeasureLtPred50 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i)).convex_measure_eq_lem_2594 h η)
          ((mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i)).convex_measure_eq_lem_2594 h η) ∧
      ArtinGaloisNs38.coreArithmeticDef_1914 (convexMeasureDef_68 β r) ((IsConvexMeasureLtPred50 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i)).convex_measure_eq_lem_2594 h η)
          ((mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i)).convex_measure_eq_lem_2594 h η) =
        fun l : Fin (convexMeasureDef_68 β r + 1) => (convexMeasureDef_276 β r : ℝ≥0) • (ConvexMeasureNs398 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) (l : ℕ)).convex_measure_eq_lem_2594 h η := by
  have hr' : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
  have h_le_hyp_7764 : (0 : ℝ≥0) < 2 * r := mul_pos two_pos (lt_of_lt_of_le one_pos hr')
  refine ⟨?_, ?_⟩
  · funext l j μ
    simp only [CoreArithmeticNs32.IsZmodEqPred6, convexMeasureDef_680, convexMeasureDef_458, ArtinGaloisNs38.coreArithmeticDef_1914, Pi.smul_apply, smul_eq_mul, AbelianHeightsNs136.convex_measure_eq_lem_2594]
    split_ifs with hμ
    · have hd : ((convexMeasureDef_68 β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r ≠ 0 := (add_pos_of_nonneg_of_pos (by positivity) h_le_hyp_7764).ne'
      rw [mul_div_cancel₀ _ hd]
    · simp
  · funext l j μ
    simp only [ArtinGaloisNs38.coreArithmeticDef_1914, ConvexMeasureNs398, AbelianHeightsNs136.convex_measure_eq_lem_2594, Pi.smul_apply, smul_eq_mul]
    split_ifs with hμ
    · have hρ : (convexMeasureDef_276 β r : ℝ≥0) ≠ 0 := by
        unfold convexMeasureDef_276
        exact_mod_cast (by omega : convexMeasureDef_68 β r + 2 * r ≠ 0)
      rw [mul_div_cancel₀ _ hρ]
    · simp

theorem convex_measure_prop_lem_518 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q : ℕ} [NeZero MatrixLinearNs900] [NeZero Q],
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 → CoreArithmeticNs3722 β r sc h_step_hyp_43606 US MatrixLinearNs900 Q →
    ∀ J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (Φ := Φ) (β := β) (r := r) h η k₀ x).convex_measure_eq_lem_2594 h η),
      ∃ val_fld_1388 : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 (convexMeasureDef_680 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)),
        MatrixLinearExpansionNs (ConvexMeasureNs1988.smul (convexMeasureDef_276 β r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)) (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) val_fld_1388)
            ((convexMeasureDef_276 β r : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) ∧
          (∀ v : Node2, MatrixLinearExpansionNs (convex_measure_eq_lem_6218 (Φ := Φ) (β := β) (r := r) v Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988))
            (ConvexMeasureNs1988.smul ((convexMeasureDef_276 β r : ℝ≥0)⁻¹)
              (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => Q) v (2 * r : ℝ≥0) (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) val_fld_1388)))
            (ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)))) ∧
          ∀ i : Fin 3, WittSubspaceNs982 (convex_measure_eq_lem_6218 (Φ := Φ) (β := β) (r := r) (some (primeDef_168 i)) Q
            (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)) (sc.G ^ 2) (2 * ConvexMeasureNs1482.tendstoDef sc 5) := by
  obtain ⟨c₁, hc₁⟩ := convex_measure_prop_of_log_lem_50
  obtain ⟨c₂, hc₂⟩ := ConvexMeasureNs2182.convex_measure_prop_lem_370
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q _ _ hN hR hS J
  obtain ⟨val_fld_1388, h_step_hyp_40812⟩ := hc₁ hN (ConvexMeasureNs326.mono (le_max_left _ _) hR) hS.2.1 hS.2.2.1 J
  refine ⟨val_fld_1388, h_step_hyp_40812, fun v => ?_, hc₂ hN (ConvexMeasureNs326.mono (le_max_right _ _) hR) hS J val_fld_1388 h_step_hyp_40812⟩
  have hρ : ((convexMeasureDef_276 β r : ℕ) : ℝ) ≠ 0 := by
    have : convexMeasureDef_276 β r ≠ 0 := by
      unfold convexMeasureDef_276
      have := hN.prop_fld_2116
      omega
    exact_mod_cast this
  have hn := MatrixLinearExpansionNs.smul ((convexMeasureDef_276 β r : ℝ≥0)⁻¹) (CoreArithmeticNs32.convex_measure_prop_of_zmod_lem_28 (q' := fun _ : ArtinGaloisNs1314 Φ β r => Q) v (2 * r : ℝ≥0) h_step_hyp_40812)
  intro X hX
  refine (hn X hX).trans (le_of_eq ?_)
  push_cast
  field_simp

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398
