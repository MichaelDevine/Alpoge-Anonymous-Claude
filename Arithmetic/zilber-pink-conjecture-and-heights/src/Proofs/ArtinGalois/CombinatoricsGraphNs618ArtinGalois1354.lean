module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmetic2646
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart41
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart47
import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart13
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ResConvexMeasureLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs402
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_1354 (w : CombinatoricsGraphNs232 L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, ConvexMeasureConeNs14 (u i)) : ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 s u) := by
  unfold core_arithmetic_prop_lem_1546
  have key : ∀ l : List σ, (∀ i ∈ l, ConvexMeasureConeNs14 (u i)) → ConvexMeasureConeNs14 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      haveI := w.artin_galois_eq_lem_1964
      exact PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_170
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.convex_measure_prop_lem_88 w.toConvexMeasureReductionNs.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem artin_galois_eq_lem_2052 (w : CombinatoricsGraphNs232 L) {Δ : Type} {Z : towerBound → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, MatrixLinearNs370.ConvexMeasureConeNs2 Z (u i)) : MatrixLinearNs370.ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_1546 s u) := by
  unfold core_arithmetic_prop_lem_1546
  have key : ∀ l : List σ, (∀ i ∈ l, MatrixLinearNs370.ConvexMeasureConeNs2 Z (u i)) →
      MatrixLinearNs370.ConvexMeasureConeNs2 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ g _; exact convex_measure_eq_zero_lem_972 g
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact ConvexMeasureNs506.convex_measure_eq_lem_178 (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem artin_galois_le_lem_2958 (hH : IsExpGaloisExistsPred L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.ConvexMeasureNs1540 N), (∀ α, K.SchemesCurvesNs40 (N α)) →
    ∀ (CoreArithmeticNs428 : ∀ α, towerBound → convexMeasureDef_696 w.D (N α)) {Δ : Type} [Fintype Δ] (X : towerBound → Δ), MatrixLinearNs1134 X →
      MatrixLinearNs1134 (fun o => fun α : {α // α ≠ α₀} => CoreArithmeticNs428 α o) →
      Indep (fun o => fun α : {α // α ≠ α₀} => CoreArithmeticNs428 α o) X →
    ∀ L₀ : towerBound → convexMeasureDef_696 w.D (N α₀), MatrixLinearNs1134 L₀ → Indep L₀ (fun o => (X o, fun α : {α // α ≠ α₀} => CoreArithmeticNs428 α o)) →
      tensorLiouvilleDef_126 (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN (Function.update CoreArithmeticNs428 α₀ L₀))) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) X) ≤ 0 := by
  refine ⟨0, fun c _ cF w sc g val_fld_3224 σ p κ _ _ K α₀ N _ hN _ CoreArithmeticNs428 Δ _ X h_le_hyp_10292 h_ne_hyp_92 h_eq_hyp_3738 L₀ h_step_hyp_43404 h_step_hyp_23366 => ?_⟩
  classical
  haveI : w.W.IsDense := Ext.artin_galois_eq_lem_1964 w.toConvexMeasureReductionNs.toExt
  set prop_fld_2 : towerBound → ∀ α : {α // α ≠ α₀}, convexMeasureDef_696 w.D (N α) := fun o α => CoreArithmeticNs428 α o with h_step_hyp_4710
  set h_eq_hyp_4136 := Function.update CoreArithmeticNs428 α₀ L₀ with h_step_hyp_57538
  set T : towerBound → ∀ α, convexMeasureDef_696 w.D (N α) := fun o α => h_eq_hyp_4136 α o with hT
  have h1 : Indep L₀ (mvpoly_poly_eq_lem_28 X prop_fld_2) := h_step_hyp_23366
  have h2 : Indep X (mvpoly_poly_eq_lem_28 L₀ prop_fld_2) := (Indep.convex_measure_eq_lem_18 h1 h_eq_hyp_3738.symm).2
  have h_prime_spectrum_val_lt_hyp : IsConvexMeasureEqPred184 T (mvpoly_poly_eq_lem_28 L₀ prop_fld_2) := by
    intro o o' h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    funext α
    rcases eq_or_ne α α₀ with rfl | hα
    · simp only [hT, h_step_hyp_57538, Function.update_self, h.1]
    · simp only [hT, h_step_hyp_57538, Function.update_of_ne hα]
      exact congrFun h.2 ⟨α, hα⟩
  have h_le_hyp_470 : Indep X T := h2.mono (fun _ _ h => h) h_prime_spectrum_val_lt_hyp
  obtain ⟨B, hBX, h_mem_hyp_3366⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 h_le_hyp_10292 h_le_hyp_470
  have hunif : ∀ α, MatrixLinearNs1134 (h_eq_hyp_4136 α) := by
    intro α
    rcases eq_or_ne α α₀ with rfl | hα
    · simpa [h_step_hyp_57538] using h_step_hyp_43404
    · rw [h_step_hyp_57538, Function.update_of_ne hα]
      exact ((convex_measure_iff_lem_316 (E := fun α : {α // α ≠ α₀} => CoreArithmeticNs428 α.1)).mp h_ne_hyp_92).1 ⟨α, hα⟩
  set y := K.U.artinGaloisDef_1594 N hN h_eq_hyp_4136 with hy
  have h_le_hyp_5110 : ConvexMeasureConeNs14 y := by
    rw [hy]; unfold AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs2060.artinGaloisDef_1594
    exact artin_galois_prop_lem_1354 w _ fun α _ => (K.U.IsPolyLtPred α (N α) _ _).coreArithmeticDef_824 (h_eq_hyp_4136 α) (hunif α)
  have polynomial_rings_eq_lem_5492 : MatrixLinearNs370.ConvexMeasureConeNs2 T y := by
    rw [hy]; unfold AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs2060.artinGaloisDef_1594
    exact artin_galois_eq_lem_2052 w _ fun α _ =>
      ((K.U.IsPolyLtPred α (N α) _ _).fix (h_eq_hyp_4136 α) (hunif α)).mono (fun o o' h => congrFun h α)
  have htop : B.top w.W = IsMvpolyPolyIdealEqZeroPred12 w.W X := WittSubspaceNs122.Is.top (W := w.W) hBX
  have h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) := artin_galois_eq_lem_10388 w.toConvexMeasureReductionNs B
  have h_step_hyp_9624 : CoreArithmeticNs3832 w.toConvexMeasureReductionNs (B.top w.W) := htop ▸ core_arithmetic_eq_lem_18084 hBX.core_arithmetic_eq_lem_236
  have h_step_hyp_5754 : CoreArithmeticNs3832 w.toConvexMeasureReductionNs (B.mvpoly_poly_eq_lem_14 w.W) := core_arithmetic_eq_lem_6630 B
  have hk := convex_measure_eq_lem_5446 w.toConvexMeasureReductionNs B h_le_hyp_5110 (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (W := w.W) polynomial_rings_eq_lem_5492 h_mem_hyp_3366)
  have hr : FilteredRingGrading.ConvexMeasureShiftNs (w.toConvexMeasureReductionNs.primeDef_126 p (B.top w.W)) (w.toConvexMeasureReductionNs.primeDef_126 p (B.mvpoly_poly_eq_lem_14 w.W)) := by
    simpa only [one_smul] using artin_galois_prop_lem_448 w.toConvexMeasureReductionNs p B 1
  have hrk := artin_galois_eq_lem_10246 w.toConvexMeasureReductionNs p h_step_hyp_9624 h_step_hyp_5754 h_eq_hyp_3362 h_eq_hyp_3362 hk.1 hr
  have h_step_hyp_26672 : w.primeDef_126 p (B.top w.W) = IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) X := by
    rw [htop]; exact convex_measure_eq_lem_3152 w.toConvexMeasureReductionNs p h_le_hyp_10292.1
  rw [← h_step_hyp_26672]
  have := hrk.2.1
  rw [convex_measure_eq_lem_500 y, hk.2.1] at this
  exact this.le

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs402
