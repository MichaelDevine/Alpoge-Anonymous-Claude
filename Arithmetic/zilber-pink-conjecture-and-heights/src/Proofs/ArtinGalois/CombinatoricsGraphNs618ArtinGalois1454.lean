module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct598
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart47
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ResConvexMeasureLe
import Proofs.ConvexMeasure.IndepFramesSurjective
import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1792
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_1454 (w : CombinatoricsGraphNs232 L) {Δ : Type} {Z : towerBound → Δ} {ι : Type} (s : Finset ι) {u : ι → w.W.M.F}
    (hu : ∀ i ∈ s, MatrixLinearNs370.ConvexMeasureConeNs2 Z (u i)) : MatrixLinearNs370.ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_1546 s u) := by
  unfold core_arithmetic_prop_lem_1546
  have key : ∀ l : List ι, (∀ i ∈ l, MatrixLinearNs370.ConvexMeasureConeNs2 Z (u i)) →
      MatrixLinearNs370.ConvexMeasureConeNs2 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ g _; exact convex_measure_eq_zero_lem_972 g
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact ConvexMeasureNs506.convex_measure_eq_lem_178 (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem artin_galois_le_lem_1622 (hH : IsExpGaloisExistsPred L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (matrix_linear_eq_lem_3834 : ℝ) (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834)
      (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → towerBound → convexMeasureDef_696 w.D ω),
      ArtinGaloisStruct598 K AlgebraicNumbers a Λ X pos ω W →
    ∀ (k : convexMeasureDef_312) (IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 : WittSubspaceNs122), (∀ γ, convex_measure_eq_lem_1760 k (X γ) = IsArtinGaloisPropPred70 w X pos W γ) → (∀ α, convex_measure_eq_lem_1760 k (W α) = W α) →
      IsFinrankSubmoduleExistsPred4.Is (fun o α => X (pos α) o) → IsExpNormExistsPred16.Is (fun o α => W α o) → IsExpNormExistsPred16.IsConvexMeasureLePred66 (fun o γ => X γ o) →
      IsFinrankSubmoduleExistsPred4.IsConvexMeasureLePred66 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      ∀ C, IsArtinGaloisPropPred124 w p W C → 0 ≤ tensorLiouvilleDef_126 (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) C := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g val_fld_3224 σ p κ _ _ K ν _ _ AlgebraicNumbers _ a matrix_linear_eq_lem_3834 Λ X pos ω _ W hG k IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 _ _ _ h_mem_hyp_3230 _ _ C hC
  classical
  haveI : w.W.IsDense := Ext.artin_galois_eq_lem_1964 w.toConvexMeasureReductionNs.toExt
  obtain ⟨n, Γ, f, s, rfl⟩ := hC
  set MatrixLinearNs312 : towerBound → ∀ γ, convexMeasureDef_696 w.D (AlgebraicNumbers γ) := fun o γ => X γ o with h_step_hyp_11428
  set ConvexMeasureNs1494 : towerBound → κ → convexMeasureDef_696 w.D ω := fun o α => W α o with h_prod_eq_hyp_8
  have h_step_hyp_26658 : Indep MatrixLinearNs312 ConvexMeasureNs1494 := MatrixLinearNs1134.mvpoly_poly_val_le_lem (E := MatrixLinearNs312) (E' := ConvexMeasureNs1494) hG.val_fld_4476
  have hU : ∀ γ, MatrixLinearNs1134 (X γ) := fun γ => ((convex_measure_iff_lem_316 (E := X)).mp hG.val_fld_2108).1 γ
  set y := Λ.IsConvexMeasureExistsPred2 X with hy
  have polynomial_rings_eq_lem_5492 : MatrixLinearNs370.ConvexMeasureConeNs2 MatrixLinearNs312 y := by
    rw [hy]; unfold AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs1988.IsConvexMeasureExistsPred2
    exact artin_galois_prop_lem_1454 w _ fun γ _ => (Λ.fix γ (X γ) (hU γ)).mono (fun o o' h => congrFun h γ)
  have h_step_hyp_50406 : Loc ConvexMeasureNs1494 := WittSubspaceNs122.Is.core_arithmetic_eq_lem_236 h_mem_hyp_3230
  have h_abs_hyp_36 : ∀ i, 0 ≤ tensorLiouvilleDef_126 (w.primeDef_126 p y) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) fun o => f i (ConvexMeasureNs1494 o)) := by
    intro i
    have hI : Indep MatrixLinearNs312 (fun o => f i (ConvexMeasureNs1494 o)) :=
      h_step_hyp_26658.mono (fun _ _ h => h) (fun o o' h => congrArg (f i) h)
    have h0 : tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => f i (ConvexMeasureNs1494 o)) = 0 := (convex_measure_eq_zero_lem_106 (W := w.W) hI polynomial_rings_eq_lem_5492).2
    have hle : tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => f i (ConvexMeasureNs1494 o)) ≤
        tensorLiouvilleDef_126 (w.toConvexMeasureReductionNs.primeDef_126 p y) (w.toConvexMeasureReductionNs.primeDef_126 p (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => f i (ConvexMeasureNs1494 o))) :=
      (FilteredRingGrading.convex_measure_le_lem_168 _ (fun S => (w.toConvexMeasureReductionNs.res p).convex_measure_eq_lem_6836 S) (w.toConvexMeasureReductionNs.res p).witt_subspace_eq_lem_2762 _ _).1
    have hloc : Loc fun o => f i (ConvexMeasureNs1494 o) := h_step_hyp_50406.comp (f i)
    rw [AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.convex_measure_eq_lem_3152 w.toConvexMeasureReductionNs p hloc, h0] at hle
    exact hle
  refine le_trans ?_ (MatrixLinearNs370.abs_sum_le_lem_160 (w.primeDef_126 p y) Finset.univ _)
  refine Finset.sum_nonneg fun i _ => ?_
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_5064]
  exact mul_nonneg (s i).2 (h_abs_hyp_36 i)

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1792
