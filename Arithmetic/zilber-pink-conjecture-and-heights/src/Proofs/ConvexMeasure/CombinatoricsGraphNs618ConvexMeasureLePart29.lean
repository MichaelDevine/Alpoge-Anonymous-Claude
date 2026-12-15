module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure870

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.GeneralPosition
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone AnalyticZeroFree.ConvexMeasureNs2138 AnalyticZeroFree.ConvexMeasureNs444

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} {PolynomialRingsNs2078 : WittSubspaceNs1120 D} {n : ℕ}
  {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset CombinatoricsGraphNs16}
  {G : Subgroup convexMeasureDef_312} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → towerBound → ℤ} {ε₁ δ' δ M η h_eq_hyp_66 ζ ρ : ℝ}

theorem convex_measure_le_lem_1344 (F : ZmodStruct52 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_eq_hyp_66 ζ ρ) :
    norm_integral_eq_of_measurable_lem (primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_218 t lam e om) h_step_hyp_41600 ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_338 e om) h_zmod_hyp_8) ≤ 6 * M ^ 2 := by
  have hb := convex_measure_prop_lem_68 F.hyps
  have h1 := F.hSM
  have h2 := F.hn
  have h3 := F.hM
  refine convex_measure_le_of_log_zmod_lem_10 PolynomialRingsNs2078 F.hw F.hM F.hn F.hnp hb.1 hb.2 (fun i μ => ?_) (fun i μ => ?_) F.deriv_norm_eventually_lem
  · have := (computable_le_lem_8 F.hyps i μ).2.2.2.2.2.2.2.2.1
    show (AnalyticZeroFree.convexMeasureDef_308 (coreArithmeticDef_1862 t lam) e om i μ : ℝ) ≤ 4 * M
    linarith
  · have := (computable_le_lem_8 F.hyps i μ).2.2.2.2.2.2.2.2.2
    show (AnalyticZeroFree.convexMeasureDef_146 e om i μ : ℝ) ≤ 4 * M
    linarith

theorem convex_measure_le_lem_4206 (F : ZmodStruct52 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_eq_hyp_66 ζ ρ) :
    matrixMatrixDef_4 p n (convexMeasureDef_218 t lam e om) (convexMeasureDef_218 t lam e om) + matrixMatrixDef_4 p n (convexMeasureDef_338 e om) (convexMeasureDef_338 e om) ≤ 36 * M ^ 4 := by
  have hb := convex_measure_prop_lem_68 F.hyps
  have h := Cone.CoreArithmeticNs2430.convex_measure_eq_of_zmod_lem_310 PolynomialRingsNs2078 (a := convexMeasureDef_218 t lam e om) (c := convexMeasureDef_338 e om) hb.1 hb.2 F.deriv_norm_eventually_lem
    ((0 : ZMod p) : OnePoint (ZMod p))
  rw [zmod_eq_lem_1116] at h
  have core_arithmetic_eq_lem_23628 := convex_measure_le_lem_1344 F
  have h0 := convex_measure_eq_zero_lem_728 (primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_218 t lam e om) h_step_hyp_41600 ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_338 e om) h_zmod_hyp_8)
  rw [← h]
  calc norm_integral_eq_of_measurable_lem (primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_218 t lam e om) h_step_hyp_41600 ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_338 e om) h_zmod_hyp_8) ^ 2 ≤ (6 * M ^ 2) ^ 2 := by gcongr
    _ = 36 * M ^ 4 := by ring

theorem convex_measure_le_lem_522 (F : ZmodStruct52 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_eq_hyp_66 ζ ρ) (θ : Θ × G) (Z : W.M.F) (IsConvexMeasureExistsPred82 : dist (IsMvpolyPolyIdealEqZeroPred12 W (Lv (ν θ.1))) Z ≤ η) :
    dist (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e I₀ G (Lv ∘ ν) θ)
      (t.toNNReal • ((zmodZmodDef_212 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 ⊞₂ Z) ⊞₂ (1 / 2 + e.toNNReal) • ((θ.2 : convexMeasureDef_312) • convexMeasureDef_424 W I₀))) ≤
      t * η := by
  have ht := F.ht
  unfold zmodDef_300
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, Real.coe_toNNReal _ (by linarith)]
  have h1 := convex_measure_eq_lem_7224 (zmodZmodDef_212 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W ((Lv ∘ ν) θ.1))
    ((1 / 2 + e.toNNReal) • ((θ.2 : convexMeasureDef_312) • convexMeasureDef_424 W I₀)) (zmodZmodDef_212 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 ⊞₂ Z)
    ((1 / 2 + e.toNNReal) • ((θ.2 : convexMeasureDef_312) • convexMeasureDef_424 W I₀))
  have h2 := convex_measure_eq_lem_7224 (zmodZmodDef_212 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8) (IsMvpolyPolyIdealEqZeroPred12 W ((Lv ∘ ν) θ.1)) (zmodZmodDef_212 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8) Z
  have hZ' : dist (IsMvpolyPolyIdealEqZeroPred12 W ((Lv ∘ ν) θ.1)) Z ≤ η := IsConvexMeasureExistsPred82
  rw [dist_self] at h1 h2
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem zmod_le_lem_86 (F : ZmodStruct52 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_eq_hyp_66 ζ ρ) (θ : Θ × G) :
    ∃ y : W.M.F, ConvexMeasureNs956 y ∧ dist (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e I₀ G (Lv ∘ ν) θ)
      (t.toNNReal • (((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n)
          (fun o => h_step_hyp_41600 o + ((sl (ν θ.1) : ℤ) : ZMod (p ^ n)) * h_zmod_hyp_8 o) ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om h_zmod_hyp_8) ⊞₂ y) ⊞₂
        (CoreArithmeticNs2462.mvpolyPolyDef_720 e).toNNReal • (⟨(θ.2 : convexMeasureDef_312), I₀⟩ : WittSubspaceNs122).mvpoly_poly_eq_lem_14 W)) ≤ t * η := by
  have hom : ConvexMeasureNs1910 n om := by
    refine Cone.ConvexMeasureNs838.convex_measure_exists_lem_366 F.hyps.convex_measure_eq_lem_2594 ?_
    have h1 := F.hyps.prop_fld_2204
    have h2 : 0 < 1 / (2 * e) := by have := F.hyps.polynomial_rings_lt_lem_40; positivity
    exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)
  rw [convex_measure_le_lem_1534, convex_measure_le_lem_2750 F.hyps.polynomial_rings_lt_lem_40.le]
  obtain ⟨v, L', h⟩ := F.lifts.prop_fld_172 θ.1
  rcases h with ⟨core_arithmetic_eq_lem_15176, ⟨MatrixLinearNs1644⟩⟩ | ⟨core_arithmetic_eq_lem_15176, ⟨MatrixLinearNs1644⟩⟩
  · have hl : Loc MatrixLinearNs1644.IsMvpolyPolyEqPred104 := MatrixLinearNs1644.convex_measure_lt_lem_274.1.1.comp Prod.snd
    refine ⟨IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs1644.IsMvpolyPolyEqPred104, (convex_measure_eq_lem_6708 hl).convex_measure_eq_lem_7594 hl, ?_⟩
    rw [← core_arithmetic_eq_lem_15176, ← (MatrixLinearNs1644.zmod_eq_lem_582 PolynomialRingsNs2078 F.hw hom F.deriv_norm_eventually_lem).1, zmod_eq_lem_350 PolynomialRingsNs2078 F.deriv_norm_eventually_lem hom]
    exact convex_measure_le_lem_522 F θ _ MatrixLinearNs1644.sum_ne_zero_of_abs_lem
  · have hl : Loc MatrixLinearNs1644.zmodDef_16 := MatrixLinearNs1644.convex_measure_lt_lem_274.2.1.comp Prod.snd
    refine ⟨IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs1644.zmodDef_16, (convex_measure_eq_lem_6708 hl).convex_measure_eq_lem_7594 hl, ?_⟩
    rw [← core_arithmetic_eq_lem_15176, ← (MatrixLinearNs1644.zmod_eq_lem_582 PolynomialRingsNs2078 F.hw hom F.deriv_norm_eventually_lem).2, zmod_eq_lem_350 PolynomialRingsNs2078 F.deriv_norm_eventually_lem hom]
    exact convex_measure_le_lem_522 F θ _ MatrixLinearNs1644.mvpoly_poly_val_iff_lem_2

end AnalyticZeroFree.Field.Quantitative.GeneralPosition
