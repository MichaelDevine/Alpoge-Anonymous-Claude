module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct284
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart36
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart47
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart41
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart13
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3
public import Proofs.CoreArithmetic.ConvexMeasureShiftNsWittSubspaceEqPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart65

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs172.ArtinGaloisNs132

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrix_linear_prop_lem_314 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Ξ h_step_hyp_16826 : W.M.F} (h_step_hyp_60028 : FilteredRingGrading.ConvexMeasureShiftNs Ξ h_step_hyp_16826) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (u i)) : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (core_arithmetic_prop_lem_1546 s u) := by
  apply FilteredRingGrading.ConvexMeasureShiftNs.matrix_linear_prop_lem_2440 h_step_hyp_60028
  have h₁ := abs_sum_le_lem_160 Ξ s u
  have h₂ := abs_sum_le_lem_160 h_step_hyp_16826 s u
  have h₀ : ∑ i ∈ s, (tensorLiouvilleDef_126 Ξ (u i) + tensorLiouvilleDef_126 h_step_hyp_16826 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [convex_measure_eq_lem_500 Ξ, convex_measure_eq_lem_500 h_step_hyp_16826]; exact FilteredRingGrading.ConvexMeasureShiftNs.matrix_linear_eq_of_matrix_lem_4 h_step_hyp_60028 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [convex_measure_eq_lem_500 (core_arithmetic_prop_lem_1546 s u) Ξ, convex_measure_eq_lem_500 (core_arithmetic_prop_lem_1546 s u) h_step_hyp_16826]
  linarith

theorem sum_mem_lem_42 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Ξ h_step_hyp_16826 : W.M.F} (h_step_hyp_60028 : FilteredRingGrading.ConvexMeasureShiftNs Ξ h_step_hyp_16826) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (u i)) :
    tensorLiouvilleDef_126 Ξ (core_arithmetic_prop_lem_1546 s u) = ∑ i ∈ s, tensorLiouvilleDef_126 Ξ (u i) := by
  have h₁ := abs_sum_le_lem_160 Ξ s u
  have h₂ := abs_sum_le_lem_160 h_step_hyp_16826 s u
  have h₀ : ∑ i ∈ s, (tensorLiouvilleDef_126 Ξ (u i) + tensorLiouvilleDef_126 h_step_hyp_16826 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [convex_measure_eq_lem_500 Ξ, convex_measure_eq_lem_500 h_step_hyp_16826]; exact FilteredRingGrading.ConvexMeasureShiftNs.matrix_linear_eq_of_matrix_lem_4 h_step_hyp_60028 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  have hb : tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 s u) Ξ + tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 s u) h_step_hyp_16826 = 0 := FilteredRingGrading.ConvexMeasureShiftNs.matrix_linear_eq_of_matrix_lem_4 h_step_hyp_60028 (matrix_linear_prop_lem_314 h_step_hyp_60028 s h)
  rw [convex_measure_eq_lem_500 (core_arithmetic_prop_lem_1546 s u) Ξ, convex_measure_eq_lem_500 (core_arithmetic_prop_lem_1546 s u) h_step_hyp_16826] at hb
  linarith

theorem artin_galois_eq_lem_3590 (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} {ν : Type} [Fintype ν] [DecidableEq ν] {AlgebraicNumbers : ν → ℕ}
    [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ} (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a o)
    {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} (hU : ∀ γ, MatrixLinearNs1134 (X γ)) (z : ν) {B : WittSubspaceNs122} (hB : B.Is (X z))
    (hoff : B.IsConvexMeasureLePred66 (fun o (γ : {γ // γ ≠ z}) => X γ.1 o)) :
    FilteredRingGrading.WittSubspacePointsNs4 (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) (Λ.IsConvexMeasureExistsPred2 X) ∧ tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 w.W) (Λ.IsConvexMeasureExistsPred2 X) = tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 w.W) (Λ.part z (X z)) := by
  classical
  haveI : w.W.IsDense := w.artin_galois_eq_lem_1964
  have h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) := artin_galois_eq_lem_10388 w.toConvexMeasureReductionNs B
  have core_arithmetic_le_lem_6836 : ∀ γ, FilteredRingGrading.WittSubspacePointsNs4 (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) (Λ.part γ (X γ)) ∧
      (γ ≠ z → tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 w.W) (Λ.part γ (X γ)) = 0) := by
    intro γ
    by_cases hγ : γ = z
    · subst hγ
      exact ⟨artin_galois_eq_lem_4182 w.toConvexMeasureReductionNs B (ConvexMeasureNs878.convex_measure_eq_lem_4428 hB (Λ.fix _ _ (hU _))), fun h => absurd rfl h⟩
    · have hfix : MatrixLinearNs370.ConvexMeasureConeNs2 (fun o (γ' : {γ // γ ≠ z}) => X γ'.1 o) (Λ.part γ (X γ)) :=
        (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun h ⟨γ, hγ⟩
      have hk := convex_measure_eq_lem_5446 w.toConvexMeasureReductionNs B (Λ.coreArithmeticDef_824 _ _ (hU _)) (hfix.IsTensorLiouvilleLtPred hoff)
      exact ⟨hk.1, fun _ => hk.2.2⟩
  have hk : FilteredRingGrading.WittSubspacePointsNs4 (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) (Λ.IsConvexMeasureExistsPred2 X) := matrix_linear_prop_lem_314 h_eq_hyp_3362 _ fun γ _ => (core_arithmetic_le_lem_6836 γ).1
  refine ⟨hk, ?_⟩
  have hip := sum_mem_lem_42 (FilteredRingGrading.ConvexMeasureShiftNs.symm h_eq_hyp_3362) Finset.univ (u := fun γ => Λ.part γ (X γ))
    fun γ _ => FilteredRingGrading.WittSubspacePointsNs4.symm (core_arithmetic_le_lem_6836 γ).1
  simp only [CombinatoricsGraphNs232.ConvexMeasureNs1988.IsConvexMeasureExistsPred2]
  rw [hip, Finset.sum_eq_single z (fun γ _ hγ => (core_arithmetic_le_lem_6836 γ).2 hγ) (fun h => absurd (Finset.mem_univ z) h)]

theorem convex_measure_eq_lem_6546 (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) {Γ : Type} {Z : towerBound → Γ} {B : WittSubspaceNs122} (hB : B.Is Z) {y : w.W.M.F}
    (hk : FilteredRingGrading.WittSubspacePointsNs4 (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) y) :
    FilteredRingGrading.WittSubspacePointsNs4 (w.primeDef_126 p (B.top w.W)) (w.primeDef_126 p (B.mvpoly_poly_eq_lem_14 w.W)) (w.primeDef_126 p y) ∧
      tensorLiouvilleDef_126 (w.primeDef_126 p y) (w.primeDef_126 p (B.mvpoly_poly_eq_lem_14 w.W)) = tensorLiouvilleDef_126 y (B.mvpoly_poly_eq_lem_14 w.W) := by
  have h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) := artin_galois_eq_lem_10388 w.toConvexMeasureReductionNs B
  have htop : IsMvpolyPolyIdealEqZeroPred12 w.W Z = B.top w.W := by
    simp only [IsMvpolyPolyIdealEqZeroPred12, WittSubspaceNs122.top]
    rw [show Setoid.ker Z = B.polynomialRingsDef_42 from hB]
  have hpu : CoreArithmeticNs3832 w.toConvexMeasureReductionNs (B.top w.W) := htop ▸ core_arithmetic_eq_lem_18084 (h := w.toConvexMeasureReductionNs) (WittSubspaceNs122.Is.core_arithmetic_eq_lem_236 hB)
  have hr := artin_galois_prop_lem_448 w.toConvexMeasureReductionNs p B 1
  simp only [one_smul] at hr
  refine ⟨(artin_galois_eq_lem_10246 w.toConvexMeasureReductionNs p hpu (core_arithmetic_eq_lem_6630 B) h_eq_hyp_3362 h_eq_hyp_3362 hk hr).1, ?_⟩
  exact (artin_galois_eq_lem_10246 w.toConvexMeasureReductionNs p (core_arithmetic_eq_lem_6630 B) hpu (FilteredRingGrading.ConvexMeasureShiftNs.symm h_eq_hyp_3362) (FilteredRingGrading.ConvexMeasureShiftNs.symm h_eq_hyp_3362) (FilteredRingGrading.WittSubspacePointsNs4.symm hk)
    (FilteredRingGrading.ConvexMeasureShiftNs.symm hr)).2.1

theorem artin_galois_ne_lem_172 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ γ, Fintype (Γ γ)]
    {X : ∀ γ, towerBound → Γ γ} (hX : MatrixLinearNs1134 (fun o γ => X γ o)) (z : ν) :
    ∃ B : WittSubspaceNs122, B.Is (X z) ∧ B.IsConvexMeasureLePred66 (fun o (γ : {γ // γ ≠ z}) => X γ.1 o) := by
  have hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X z) (fun o (γ : {γ // γ ≠ z}) => X γ.1 o)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX (Equiv.piSplitAt z Γ)
  obtain ⟨h_le_hyp_10246, -, h_mem_hyp_3946⟩ := convex_measure_iff_lem_102.mp hu
  exact MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 h_le_hyp_10246 h_mem_hyp_3946

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs172.ArtinGaloisNs132

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs172

variable {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ} {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834}
  {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : ArtinGaloisStruct284 K AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi'} {h_step_hyp_50238 : L ≃ₐ[ℚ] L} (AbelianHeightsNs314 : ArtinGaloisNs172 I h_step_hyp_50238)

theorem core_arithmetic_eq_lem_25058 : ∃ B IsFinrankSubmoduleExistsPred4 matrixDef_280 : WittSubspaceNs122, (B.Is fun o => (AbelianHeightsNs314.D.MatrixLinearNs2022.X o, AbelianHeightsNs314.D.MatrixLinearNs2022.T₀ o, AbelianHeightsNs314.D.Y o)) ∧ IsFinrankSubmoduleExistsPred4.Is AbelianHeightsNs314.D.MatrixLinearNs2022.X ∧
    matrixDef_280.Is AbelianHeightsNs314.D.Y ∧
    -val_fld_3224 ^ (-145 : ℤ) ≤ tensorLiouvilleDef_126 (w.primeDef_126 p AbelianHeightsNs314.u') (w.primeDef_126 p (IsFinrankSubmoduleExistsPred4.mvpoly_poly_eq_lem_14 w.W)) ∧
    -(AbelianHeightsNs314.D.sumDef_106 + val_fld_3224 ^ (-145 : ℤ)) ≤ tensorLiouvilleDef_126 (w.primeDef_126 p (AbelianHeightsNs314.IsSchemesCurvesNeZeroPred AbelianHeightsNs314.D.c₀)) (w.primeDef_126 p (matrixDef_280.mvpoly_poly_eq_lem_14 w.W)) ∧
    FilteredRingGrading.ConvexMeasureShiftNs (w.primeDef_126 p (B.top w.W)) (w.primeDef_126 p (B.mvpoly_poly_eq_lem_14 w.W)) ∧
    FilteredRingGrading.ConvexMeasureShiftNs (w.primeDef_126 p (IsFinrankSubmoduleExistsPred4.top w.W)) (w.primeDef_126 p (IsFinrankSubmoduleExistsPred4.mvpoly_poly_eq_lem_14 w.W)) ∧
    FilteredRingGrading.ConvexMeasureShiftNs (w.primeDef_126 p (matrixDef_280.top w.W)) (w.primeDef_126 p (matrixDef_280.mvpoly_poly_eq_lem_14 w.W)) ∧
    FilteredRingGrading.WittSubspacePointsNs4 (w.primeDef_126 p (matrixDef_280.top w.W)) (w.primeDef_126 p (matrixDef_280.mvpoly_poly_eq_lem_14 w.W)) (w.primeDef_126 p AbelianHeightsNs314.u') ∧
    FilteredRingGrading.WittSubspacePointsNs4 (w.primeDef_126 p (IsFinrankSubmoduleExistsPred4.top w.W)) (w.primeDef_126 p (IsFinrankSubmoduleExistsPred4.mvpoly_poly_eq_lem_14 w.W)) (w.primeDef_126 p (AbelianHeightsNs314.IsSchemesCurvesNeZeroPred AbelianHeightsNs314.D.c₀)) := by
  classical
  obtain ⟨-, -, hX, hT₀, -, hUy, -, ha⟩ := AbelianHeightsNs314.hD
  have hY : AbelianHeightsNs314.D.Y = X y := hUy
  have hU : ∀ γ, MatrixLinearNs1134 (X γ) := (convex_measure_iff_lem_316.1 I.deriv_norm_eventually_lem).1
  have val_fld_5822 : (1 : ℝ) ≤ val_fld_3224 := by linarith [K.prop_fld_1224]
  have val_fld_2864 : (0 : ℝ) ≤ val_fld_3224 := by linarith
  obtain ⟨B, hB⟩ := MatrixLinearNs1134.matrix_linear_eq_lem_10900 I.deriv_norm_eventually_lem
  obtain ⟨IsFinrankSubmoduleExistsPred4, hBX, h_step_hyp_39344⟩ := ArtinGaloisNs132.artin_galois_ne_lem_172 I.deriv_norm_eventually_lem x
  obtain ⟨matrixDef_280, val_fld_1154, h_step_hyp_48114⟩ := ArtinGaloisNs132.artin_galois_ne_lem_172 I.deriv_norm_eventually_lem y
  have hBt : B.Is fun o => (AbelianHeightsNs314.D.MatrixLinearNs2022.X o, AbelianHeightsNs314.D.MatrixLinearNs2022.T₀ o, AbelianHeightsNs314.D.Y o) := by
    rw [hY, hX, hT₀]
    show Setoid.ker _ = B.polynomialRingsDef_42
    rw [← show Setoid.ker (fun o γ => X γ o) = B.polynomialRingsDef_42 from hB]
    ext o o'
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      have h1 : X x o = X x o' := congrArg (fun t => t.1) h
      have h2 : ∀ γ : CoreArithmeticNs706 x y, X γ.1 o = X γ.1 o' := fun γ => congrFun (congrArg (fun t => t.2.1) h) γ
      have h3 : X y o = X y o' := congrArg (fun t => t.2.2) h
      funext γ
      by_cases hγx : γ = x
      · subst hγx; exact h1
      · by_cases h_step_hyp_37332 : γ = y
        · subst h_step_hyp_37332; exact h3
        · exact h2 ⟨γ, hγx, h_step_hyp_37332⟩
    · intro h
      rw [Prod.mk.injEq]
      refine ⟨congrFun h x, ?_⟩
      exact Prod.ext (funext fun γ => congrFun h γ.1) (congrFun h y)
  have hxr : x ∉ Set.range (Function.update pos α₀ y) := by
    rintro ⟨α, hα⟩
    by_cases h : α = α₀
    · subst h; rw [Function.update_self] at hα; exact I.hxy hα.symm
    · rw [Function.update_of_ne h] at hα
      exact h (I.matrix_linear_eq_lem_8496 (hα.trans I.val_fld_2528.symm))
  have hu' : AbelianHeightsNs314.u' = AbelianHeightsNs314.val_fld_3182.IsConvexMeasureExistsPred2 X := rfl
  obtain ⟨h_step_hyp_39328, h_step_hyp_19212⟩ := ArtinGaloisNs132.artin_galois_eq_lem_3590 w AbelianHeightsNs314.val_fld_3182 hU x hBX h_step_hyp_39344
  obtain ⟨h_step_hyp_11408, -⟩ := ArtinGaloisNs132.artin_galois_eq_lem_3590 w AbelianHeightsNs314.val_fld_3182 hU y val_fld_1154 h_step_hyp_48114
  obtain ⟨h_step_hyp_12470, -⟩ := ArtinGaloisNs132.artin_galois_eq_lem_3590 w Λ hU x hBX h_step_hyp_39344
  obtain ⟨h_step_hyp_18482, h_step_hyp_60052⟩ := ArtinGaloisNs132.artin_galois_eq_lem_3590 w Λ hU y val_fld_1154 h_step_hyp_48114
  have h_eq_hyp_4758 := ArtinGaloisNs132.convex_measure_eq_lem_6546 w p hBX h_step_hyp_39328
  have h_eq_hyp_9356 := ArtinGaloisNs132.convex_measure_eq_lem_6546 w p val_fld_1154 h_step_hyp_11408
  have h_eq_hyp_4718 := ArtinGaloisNs132.convex_measure_eq_lem_6546 w p hBX h_step_hyp_12470
  have h_eq_hyp_8692 := ArtinGaloisNs132.convex_measure_eq_lem_6546 w p val_fld_1154 h_step_hyp_18482
  have h_eq_hyp_3362 : ∀ B' : WittSubspaceNs122, FilteredRingGrading.ConvexMeasureShiftNs (w.primeDef_126 p (B'.top w.W)) (w.primeDef_126 p (B'.mvpoly_poly_eq_lem_14 w.W)) := fun B' => by
    have hr := artin_galois_prop_lem_448 w.toConvexMeasureReductionNs p B' 1
    simp only [one_smul] at hr
    exact hr
  have h_le_hyp_9256 : matrix_linear_eq_lem_3834 ≤ val_fld_3224 ^ (-145 : ℤ) := by
    have h1 : (sc.T ^ 5)⁻¹ = val_fld_3224 ^ (-150 : ℤ) := by
      rw [K.T_eq, ← pow_mul, zpow_neg]
      norm_cast
    have h2 : val_fld_3224 ^ (-150 : ℤ) ≤ val_fld_3224 ^ (-145 : ℤ) := zpow_le_zpow_right₀ val_fld_5822 (by norm_num)
    linarith [I.prop_fld_2132]
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (matrixDef_280.top w.W) ^ 2 ≤ sc.T ^ 2 := by
    have htop : IsMvpolyPolyIdealEqZeroPred12 w.W (X y) = matrixDef_280.top w.W := by
      simp only [IsMvpolyPolyIdealEqZeroPred12, WittSubspaceNs122.top]
      rw [show Setoid.ker (X y) = matrixDef_280.polynomialRingsDef_42 from val_fld_1154]
    rw [← htop, convex_measure_eq_lem_5852 (W := w.W) (hU y).1, (hU y).H]
    have hcard : (Fintype.card (convexMeasureDef_696 w.D (AlgebraicNumbers y)) : ℝ) = (AlgebraicNumbers y : ℝ) ^ Fintype.card w.D := by
      simp [convexMeasureDef_696, Fintype.card_fun, ZMod.card]
    rw [hcard, Real.log_pow]
    have hs := I.val_fld_4378.2.2.2
    have h_le_hyp_4054 : val_fld_3224 ≤ val_fld_3224 ^ (30 * 2) := le_self_pow₀ val_fld_5822 (by norm_num)
    rw [K.T_eq, ← pow_mul]
    linarith
  have h_witt_hyp_30 : AbelianHeightsNs314.D.sumDef_106 = CombinatoricsGraphNs232.sumDef_86 sc a y := by
    simp only [ArtinGaloisNs750.sumDef_106, CombinatoricsGraphNs232.sumDef_86, ha]
    rfl
  have hx0 : AbelianHeightsNs314.val_fld_3182.part x (X x) = 0 := by rw [AbelianHeightsNs314.prop_fld_1364 x hxr]; rfl
  refine ⟨B, IsFinrankSubmoduleExistsPred4, matrixDef_280, hBt, hX ▸ hBX, hY ▸ val_fld_1154, ?_, ?_, h_eq_hyp_3362 B, h_eq_hyp_3362 IsFinrankSubmoduleExistsPred4, h_eq_hyp_3362 matrixDef_280, ?_, ?_⟩
  · rw [hu', h_eq_hyp_4758.2, convex_measure_eq_lem_500, h_step_hyp_19212, hx0, convex_measure_eq_zero_lem_128]
    exact neg_nonpos.2 (zpow_nonneg val_fld_2864 _)
  · rw [AbelianHeightsNs314.artin_galois_eq_lem_222, h_eq_hyp_8692.2, convex_measure_eq_lem_500, h_step_hyp_60052, convex_measure_eq_lem_500, h_witt_hyp_30]
    have := Λ.neg_le y (X y) (hU y) matrixDef_280 h_step_hyp_16176
    linarith
  · rw [hu']; exact h_eq_hyp_9356.1
  · rw [AbelianHeightsNs314.artin_galois_eq_lem_222]; exact h_eq_hyp_4718.1

end ArtinGaloisNs172

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
