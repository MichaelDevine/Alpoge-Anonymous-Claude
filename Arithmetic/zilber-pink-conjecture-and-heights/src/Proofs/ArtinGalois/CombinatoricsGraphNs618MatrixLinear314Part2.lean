module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart36
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinear314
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

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2930.ArtinGaloisNs1522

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

theorem artin_galois_eq_lem_986 (sc : CoreArithmeticNs3364) {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (IsComplexAnalyticMemPred2 : κ → ℕ → ℝ → ℝ≥0)
    (γ : ν) : CombinatoricsGraphNs232.sumDef_86 sc (CombinatoricsGraphNs232.artinGaloisDef_306 pos σ IsComplexAnalyticMemPred2) γ = IsPrimeSumIntegralNeZeroPred sc.n (Function.extend pos IsComplexAnalyticMemPred2 0 γ) := by
  unfold CombinatoricsGraphNs232.sumDef_86
  rw [Finset.sum_eq_single σ]
  · simp [CombinatoricsGraphNs232.artinGaloisDef_306]
  · intro τ' _ h
    simp [CombinatoricsGraphNs232.artinGaloisDef_306, h, IsPrimeSumIntegralNeZeroPred]
  · intro h
    exact absurd (Finset.mem_univ σ) h

theorem inj_prop_lem_40 {κ ν : Type} [DecidableEq κ] {pos : κ → ν} (hpos : Function.Injective pos) (α₀ : κ)
    {y : ν} (hy : y ∉ Set.range pos) : Function.Injective (Function.update pos α₀ y) := by
  intro a b h
  by_cases ha : a = α₀ <;> by_cases hb : b = α₀
  · rw [ha, hb]
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨b, h.symm⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨a, h⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact hpos h

theorem artin_galois_le_lem_470 {val_fld_3224 T : ℝ} (hT : T = val_fld_3224 ^ 30) (val_fld_5822 : 1 ≤ val_fld_3224) : (T ^ 5)⁻¹ ≤ val_fld_3224 ^ (-145 : ℤ) := by
  have h1 : (T ^ 5)⁻¹ = val_fld_3224 ^ (-150 : ℤ) := by
    rw [hT, ← pow_mul, zpow_neg]
    norm_cast
  rw [h1]
  exact zpow_le_zpow_right₀ val_fld_5822 (by norm_num)

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2930.ArtinGaloisNs1522

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2930

variable {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ} {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834}
  {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : ArtinGaloisStruct284 K AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi'} {h_step_hyp_50238 : L ≃ₐ[ℚ] L} (AbelianHeightsNs314 : ArtinGaloisNs172 I h_step_hyp_50238)

theorem ArtinGaloisNs1522.artin_galois_le_lem_1300 (z : ν) (hz : K.SchemesCurvesNs40 (AlgebraicNumbers z)) (h_eq_hyp_4974 : MatrixLinearNs1134 (X z)) {B : WittSubspaceNs122} (hB : B.Is (X z)) :
    IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (X z) = w.primeDef_126 p (B.top w.W) ∧ norm_integral_eq_of_measurable_lem (B.top w.W) ^ 2 ≤ sc.T ^ 2 := by
  have val_fld_5822 : (1 : ℝ) ≤ val_fld_3224 := by linarith [K.prop_fld_1224]
  have htop : IsMvpolyPolyIdealEqZeroPred12 w.W (X z) = B.top w.W := by
    simp only [IsMvpolyPolyIdealEqZeroPred12, WittSubspaceNs122.top]
    rw [show Setoid.ker (X z) = B.polynomialRingsDef_42 from hB]
  refine ⟨?_, ?_⟩
  · rw [← htop]
    exact (convex_measure_eq_lem_3152 w.toConvexMeasureReductionNs p (WittSubspaceNs122.Is.core_arithmetic_eq_lem_236 hB)).symm
  · rw [← htop, convex_measure_eq_lem_5852 (W := w.W) h_eq_hyp_4974.1, h_eq_hyp_4974.H]
    have hcard : (Fintype.card (convexMeasureDef_696 w.D (AlgebraicNumbers z)) : ℝ) = (AlgebraicNumbers z : ℝ) ^ Fintype.card w.D := by
      simp [convexMeasureDef_696, Fintype.card_fun, ZMod.card]
    rw [hcard, Real.log_pow]
    have hs := hz.2.2.2
    have h_le_hyp_4054 : val_fld_3224 ≤ val_fld_3224 ^ (30 * 2) := le_self_pow₀ val_fld_5822 (by norm_num)
    rw [K.T_eq, ← pow_mul]
    linarith

theorem artin_galois_le_lem_2662 : tensorLiouvilleDef_126 (w.primeDef_126 p (AbelianHeightsNs314.IsSchemesCurvesNeZeroPred AbelianHeightsNs314.D.c₀)) (AbelianHeightsNs314.D.CoreArithmeticNs2796 AbelianHeightsNs314.D.MatrixLinearNs2022.X) ≤ AbelianHeightsNs314.D.sumDef_244 + val_fld_3224 ^ (-145 : ℤ) := by
  classical
  have hX : AbelianHeightsNs314.D.MatrixLinearNs2022.X = X x := AbelianHeightsNs314.hD.2.2.1
  have hU : ∀ γ, MatrixLinearNs1134 (X γ) := (convex_measure_iff_lem_316.1 I.deriv_norm_eventually_lem).1
  have val_fld_5822 : (1 : ℝ) ≤ val_fld_3224 := by linarith [K.prop_fld_1224]
  obtain ⟨IsFinrankSubmoduleExistsPred4, hBX, h_step_hyp_39344⟩ := ArtinGaloisNs1522.artin_galois_ne_lem_172 I.deriv_norm_eventually_lem x
  obtain ⟨kX, iX⟩ := ArtinGaloisNs1522.artin_galois_eq_lem_3590 w Λ hU x hBX h_step_hyp_39344
  have matrix_linear_eq_lem_2478 := ArtinGaloisNs1522.convex_measure_eq_lem_6546 w p hBX kX
  have h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (w.primeDef_126 p (IsFinrankSubmoduleExistsPred4.top w.W)) (w.primeDef_126 p (IsFinrankSubmoduleExistsPred4.mvpoly_poly_eq_lem_14 w.W)) := by
    have hr := artin_galois_prop_lem_448 w.toConvexMeasureReductionNs p IsFinrankSubmoduleExistsPred4 1
    simp only [one_smul] at hr
    exact hr
  obtain ⟨h_step_hyp_11026, h_step_hyp_16176⟩ := ArtinGaloisNs1522.artin_galois_le_lem_1300 (K := K) x I.val_fld_1412 (hU x) hBX
  have h_step_hyp_44244 : AbelianHeightsNs314.D.CoreArithmeticNs2796 AbelianHeightsNs314.D.MatrixLinearNs2022.X = w.primeDef_126 p (IsFinrankSubmoduleExistsPred4.top w.W) := by
    show IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) AbelianHeightsNs314.D.MatrixLinearNs2022.X = _
    rw [hX]
    exact h_step_hyp_11026
  have hm : AbelianHeightsNs314.D.sumDef_244 = CombinatoricsGraphNs232.sumDef_86 sc a x := by
    simp only [ArtinGaloisNs750.sumDef_244]
    exact ArtinGaloisNs1150.sum_eq_lem_2038 AbelianHeightsNs314.hD
  have h_le_hyp_9256 : matrix_linear_eq_lem_3834 ≤ val_fld_3224 ^ (-145 : ℤ) := I.prop_fld_2132.trans (ArtinGaloisNs1522.artin_galois_le_lem_470 K.T_eq val_fld_5822)
  have coreArithmeticDef_1500 : tensorLiouvilleDef_126 (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) (w.primeDef_126 p (IsFinrankSubmoduleExistsPred4.top w.W)) + tensorLiouvilleDef_126 (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) (w.primeDef_126 p (IsFinrankSubmoduleExistsPred4.mvpoly_poly_eq_lem_14 w.W))
      = 0 := FilteredRingGrading.ConvexMeasureShiftNs.matrix_linear_eq_of_matrix_lem_4 h_eq_hyp_3362 matrix_linear_eq_lem_2478.1
  have hneg := Λ.neg_le x (X x) (hU x) IsFinrankSubmoduleExistsPred4 h_step_hyp_16176
  have e1 : tensorLiouvilleDef_126 (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) (w.primeDef_126 p (IsFinrankSubmoduleExistsPred4.mvpoly_poly_eq_lem_14 w.W)) = tensorLiouvilleDef_126 (Λ.part x (X x)) (IsFinrankSubmoduleExistsPred4.mvpoly_poly_eq_lem_14 w.W) := by
    rw [matrix_linear_eq_lem_2478.2, convex_measure_eq_lem_500, iX, convex_measure_eq_lem_500]
  rw [h_step_hyp_44244, AbelianHeightsNs314.artin_galois_eq_lem_222, hm]
  linarith

theorem artin_galois_le_lem_2686 : tensorLiouvilleDef_126 (w.primeDef_126 p AbelianHeightsNs314.u') (AbelianHeightsNs314.D.CoreArithmeticNs2796 AbelianHeightsNs314.D.Y) ≤ AbelianHeightsNs314.E.sumDef_244 + val_fld_3224 ^ (-145 : ℤ) := by
  classical
  have hY : AbelianHeightsNs314.D.Y = X y := AbelianHeightsNs314.hD.2.2.2.2.2.1
  have hU : ∀ γ, MatrixLinearNs1134 (X γ) := (convex_measure_iff_lem_316.1 I.deriv_norm_eventually_lem).1
  have val_fld_5822 : (1 : ℝ) ≤ val_fld_3224 := by linarith [K.prop_fld_1224]
  obtain ⟨matrixDef_280, val_fld_1154, h_step_hyp_48114⟩ := ArtinGaloisNs1522.artin_galois_ne_lem_172 I.deriv_norm_eventually_lem y
  obtain ⟨kY, iY⟩ := ArtinGaloisNs1522.artin_galois_eq_lem_3590 w AbelianHeightsNs314.val_fld_3182 hU y val_fld_1154 h_step_hyp_48114
  have cardDef_120 := ArtinGaloisNs1522.convex_measure_eq_lem_6546 w p val_fld_1154 kY
  have h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (w.primeDef_126 p (matrixDef_280.top w.W)) (w.primeDef_126 p (matrixDef_280.mvpoly_poly_eq_lem_14 w.W)) := by
    have hr := artin_galois_prop_lem_448 w.toConvexMeasureReductionNs p matrixDef_280 1
    simp only [one_smul] at hr
    exact hr
  obtain ⟨h_step_hyp_11026, h_step_hyp_16176⟩ := ArtinGaloisNs1522.artin_galois_le_lem_1300 (K := K) y I.val_fld_4378 (hU y) val_fld_1154
  have h_step_hyp_44244 : AbelianHeightsNs314.D.CoreArithmeticNs2796 AbelianHeightsNs314.D.Y = w.primeDef_126 p (matrixDef_280.top w.W) := by
    show IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) AbelianHeightsNs314.D.Y = _
    rw [hY]
    exact h_step_hyp_11026
  have hinj := ArtinGaloisNs1522.inj_prop_lem_40 I.matrix_linear_eq_lem_8496 α₀ I.val_fld_2062
  have schemes_curves_eq_lem_3492 := hinj.extend_apply (artinGaloisDef_364 K) 0 α₀
  rw [Function.update_self] at schemes_curves_eq_lem_3492
  have h_step_hyp_32508 : CombinatoricsGraphNs232.sumDef_86 sc (CombinatoricsGraphNs232.artinGaloisDef_306 (Function.update pos α₀ y) σ (artinGaloisDef_364 K)) y =
      IsPrimeSumIntegralNeZeroPred sc.n (artinGaloisDef_364 K α₀) := by
    rw [ArtinGaloisNs1522.artin_galois_eq_lem_986, schemes_curves_eq_lem_3492]
  have hE : AbelianHeightsNs314.E.sumDef_244 = IsPrimeSumIntegralNeZeroPred sc.n (artinGaloisDef_364 K α₀) := by
    simp only [ArtinGaloisNs750.sumDef_244]
    rw [ArtinGaloisNs1150.sum_eq_lem_2038 AbelianHeightsNs314.hE, ArtinGaloisNs1522.artin_galois_eq_lem_986, ← I.val_fld_2528, I.matrix_linear_eq_lem_8496.extend_apply]
  have h_step_hyp_33364 : (sc.T ^ 5)⁻¹ ≤ val_fld_3224 ^ (-145 : ℤ) := ArtinGaloisNs1522.artin_galois_le_lem_470 K.T_eq val_fld_5822
  have hu' : AbelianHeightsNs314.u' = AbelianHeightsNs314.val_fld_3182.IsConvexMeasureExistsPred2 X := rfl
  have coreArithmeticDef_1500 : tensorLiouvilleDef_126 (w.primeDef_126 p (AbelianHeightsNs314.val_fld_3182.IsConvexMeasureExistsPred2 X)) (w.primeDef_126 p (matrixDef_280.top w.W)) +
      tensorLiouvilleDef_126 (w.primeDef_126 p (AbelianHeightsNs314.val_fld_3182.IsConvexMeasureExistsPred2 X)) (w.primeDef_126 p (matrixDef_280.mvpoly_poly_eq_lem_14 w.W)) = 0 := FilteredRingGrading.ConvexMeasureShiftNs.matrix_linear_eq_of_matrix_lem_4 h_eq_hyp_3362 cardDef_120.1
  have hneg := AbelianHeightsNs314.val_fld_3182.neg_le y (X y) (hU y) matrixDef_280 h_step_hyp_16176
  rw [h_step_hyp_32508] at hneg
  have e1 : tensorLiouvilleDef_126 (w.primeDef_126 p (AbelianHeightsNs314.val_fld_3182.IsConvexMeasureExistsPred2 X)) (w.primeDef_126 p (matrixDef_280.mvpoly_poly_eq_lem_14 w.W)) = tensorLiouvilleDef_126 (AbelianHeightsNs314.val_fld_3182.part y (X y)) (matrixDef_280.mvpoly_poly_eq_lem_14 w.W) := by
    rw [cardDef_120.2, convex_measure_eq_lem_500, iY, convex_measure_eq_lem_500]
  rw [h_step_hyp_44244, hu', hE]
  linarith

end ArtinGaloisNs2930

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
