module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct598
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart47
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart41
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart13
public import Proofs.CoreArithmetic.ConvexMeasureShiftNsWittSubspaceEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1840
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_2936 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Ξ h_step_hyp_16826 : W.M.F} (h_step_hyp_60028 : FilteredRingGrading.ConvexMeasureShiftNs Ξ h_step_hyp_16826)
    {ι : Type} (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (u i)) :
    FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (core_arithmetic_prop_lem_1546 s u) := by
  apply FilteredRingGrading.ConvexMeasureShiftNs.matrix_linear_prop_lem_2440 h_step_hyp_60028
  have h₁ := abs_sum_le_lem_160 Ξ s u
  have h₂ := abs_sum_le_lem_160 h_step_hyp_16826 s u
  have h₀ : ∑ i ∈ s, (tensorLiouvilleDef_126 Ξ (u i) + tensorLiouvilleDef_126 h_step_hyp_16826 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [convex_measure_eq_lem_500 Ξ, convex_measure_eq_lem_500 h_step_hyp_16826]; exact FilteredRingGrading.ConvexMeasureShiftNs.matrix_linear_eq_of_matrix_lem_4 h_step_hyp_60028 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [convex_measure_eq_lem_500 (core_arithmetic_prop_lem_1546 s u) Ξ, convex_measure_eq_lem_500 (core_arithmetic_prop_lem_1546 s u) h_step_hyp_16826]
  linarith

theorem artin_galois_prop_lem_654 {B : WittSubspaceNs122} {Γ Δ : Type} {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : B.IsConvexMeasureLePred66 Z)
    (hf : IsConvexMeasureEqPred184 Z' Z) : B.IsConvexMeasureLePred66 Z' := by
  obtain ⟨⟨I, hI⟩, hc⟩ := h
  exact ⟨⟨I, fun x y hxy => hf x y (hI hxy)⟩, fun x y hxy => hf x y (hc hxy)⟩

theorem artin_galois_prop_lem_2804 {w : CombinatoricsGraphNs232 L} (p : CoreArithmeticNs226 L) {B : WittSubspaceNs122} {Γ Δ : Type} {Y : towerBound → Δ} (val_fld_1154 : B.Is Y)
    {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : B.IsConvexMeasureLePred66 Z) :
    FilteredRingGrading.WittSubspacePointsNs4 (B.top (w.A.res p.1.P)) (B.mvpoly_poly_eq_lem_14 (w.A.res p.1.P)) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) Z) := by
  haveI : w.W.IsDense := w.toConvexMeasureReductionNs.artin_galois_eq_lem_1964
  have h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) := artin_galois_eq_lem_10388 w.toConvexMeasureReductionNs B
  have hy : FilteredRingGrading.WittSubspacePointsNs4 (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) (IsMvpolyPolyIdealEqZeroPred12 w.W Z) :=
    (convex_measure_eq_lem_5446 w.toConvexMeasureReductionNs B (convex_measure_eq_lem_3042 IsConvexMeasureExistsPred82.1) (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (convex_measure_eq_lem_6708 IsConvexMeasureExistsPred82.1) IsConvexMeasureExistsPred82)).1
  have htop : B.top w.W = IsMvpolyPolyIdealEqZeroPred12 w.W Y := by
    have hB' : Setoid.ker Y = B.polynomialRingsDef_42 := val_fld_1154
    unfold IsMvpolyPolyIdealEqZeroPred12 WittSubspaceNs122.top
    rw [hB']
  have hu : CoreArithmeticNs3832 w.toConvexMeasureReductionNs (B.top w.W) := by
    rw [htop]
    exact core_arithmetic_eq_lem_18084 val_fld_1154.core_arithmetic_eq_lem_236
  have hu' : CoreArithmeticNs3832 w.toConvexMeasureReductionNs (B.mvpoly_poly_eq_lem_14 w.W) := core_arithmetic_eq_lem_6630 B
  have hr : FilteredRingGrading.ConvexMeasureShiftNs (w.primeDef_126 p (B.top w.W)) (w.primeDef_126 p (B.mvpoly_poly_eq_lem_14 w.W)) := by
    simpa only [one_smul] using artin_galois_prop_lem_448 w.toConvexMeasureReductionNs p B 1
  have hk := (artin_galois_eq_lem_10246 w.toConvexMeasureReductionNs p hu hu' h_eq_hyp_3362 h_eq_hyp_3362 hy hr).1
  rwa [artin_galois_eq_lem_4882 w.toConvexMeasureReductionNs p B, artin_galois_eq_lem_5518 w.toConvexMeasureReductionNs p B, convex_measure_eq_lem_3152 w.toConvexMeasureReductionNs p IsConvexMeasureExistsPred82.1] at hk

theorem artin_galois_prop_lem_62 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ}
    {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834} {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → towerBound → convexMeasureDef_696 w.D ω} (hG : ArtinGaloisStruct598 K AlgebraicNumbers a Λ X pos ω W) {k : convexMeasureDef_312} {IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 : WittSubspaceNs122}
    (hk : ∀ γ, convex_measure_eq_lem_1760 k (X γ) = IsArtinGaloisPropPred70 w X pos W γ) (h_eq_hyp_678 : ∀ α, convex_measure_eq_lem_1760 k (W α) = W α)
    (hBX : IsFinrankSubmoduleExistsPred4.Is (fun o α => X (pos α) o)) (h_mem_hyp_3230 : IsExpNormExistsPred16.Is (fun o α => W α o))
    (h_step_hyp_3994 : IsExpNormExistsPred16.IsConvexMeasureLePred66 (fun o γ => X γ o))
    (h_step_hyp_39344 : IsFinrankSubmoduleExistsPred4.IsConvexMeasureLePred66 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    FilteredRingGrading.WittSubspacePointsNs4 (IsFinrankSubmoduleExistsPred4.top (w.A.res p.1.P)) (IsFinrankSubmoduleExistsPred4.mvpoly_poly_eq_lem_14 (w.A.res p.1.P)) (coreArithmeticDef_1216 (w.A.res p.1.P) (fun α => artinGaloisDef_854 p (W α)) t) ∧
      FilteredRingGrading.WittSubspacePointsNs4 (IsFinrankSubmoduleExistsPred4.top (w.A.res p.1.P)) (IsFinrankSubmoduleExistsPred4.mvpoly_poly_eq_lem_14 (w.A.res p.1.P)) (IsExpNormExistsPred16.top (w.A.res p.1.P)) := by
  have h_prod_eq_hyp_8 : IsFinrankSubmoduleExistsPred4.IsConvexMeasureLePred66 (fun o α => W α o) :=
    artin_galois_prop_lem_654 h_step_hyp_39344 fun o o' h => congrArg Prod.snd h
  have h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (IsFinrankSubmoduleExistsPred4.top (w.A.res p.1.P)) (IsFinrankSubmoduleExistsPred4.mvpoly_poly_eq_lem_14 (w.A.res p.1.P)) := WittSubspaceNs122.matrix_linear_eq_lem_3368 IsFinrankSubmoduleExistsPred4
  refine ⟨?_, ?_⟩
  · unfold coreArithmeticDef_1216
    refine artin_galois_prop_lem_2936 h_eq_hyp_3362 _ fun α _ => h_eq_hyp_3362.convex_measure_eq_lem_3316 ?_ _
    refine artin_galois_prop_lem_2804 p hBX (artin_galois_prop_lem_654 h_prod_eq_hyp_8 fun o o' h => ?_)
    show p.1.ι (w.artinGaloisDef_1058 1 (W α) o) = p.1.ι (w.artinGaloisDef_1058 1 (W α) o')
    have h2 : W α o = W α o' := congrFun h α
    simp only [CombinatoricsGraphNs232.artinGaloisDef_1058, h2]
  · have htop : IsExpNormExistsPred16.top (w.A.res p.1.P) = IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (fun o α => W α o) := by
      have hB' : Setoid.ker (fun o α => W α o) = IsExpNormExistsPred16.polynomialRingsDef_42 := h_mem_hyp_3230
      unfold IsMvpolyPolyIdealEqZeroPred12 WittSubspaceNs122.top
      rw [hB']
    rw [htop]
    exact artin_galois_prop_lem_2804 p hBX h_prod_eq_hyp_8

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1840
