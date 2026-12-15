module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogAbsLe
public import Proofs.ConvexMeasure.ConvexMeasureNs320ConvexMeasureEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1564ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1564

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q Q : ℕ} [NeZero q] [NeZero Q] {a : ℕ → ℝ → ℝ≥0}

theorem matrix_linear_prop_of_matrix_lem {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {q' : ℕ} [NeZero q'] {δ : ℝ}
    (h_le_hyp_13692 : (100 : ℝ) ≤ sc.T) (he : 100 * sc.e * sc.T ≤ 1 / sc.T) (h_log_le_hyp_872 : Real.log Q ≤ sc.T / 2)
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q)
    (diff_on_diff_exists_lem_8 : Real.log (Fintype.card (ZMod Q × Γ)) ≤ sc.T)
    (J : w.ConvexMeasureNs1206 sc Q a) {ζ : ZmodLogZmodStruct w sc q a} {ζ' : ZmodLogZmodStruct w sc q' a} (hζ : AbsZmodStruct2 ζ) (hζ' : AbsZmodStruct2 ζ')
    {P : towerBound → Γ} {X : towerBound → ZMod q} {X' : towerBound → ZMod q'} {B₁ B' : towerBound → ZMod Q}
    (h_step_hyp_36836 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 P X')) (h_le_hyp_10292 : MatrixLinearNs1134 X) (h_card_eq_hyp_30 : IsConvexMeasureEqPred184 X (mvpoly_poly_eq_lem_28 P X'))
    (h_step_hyp_16238 : MatrixLinearNs1134 B₁) (h_step_hyp_47080 : Indep B₁ (mvpoly_poly_eq_lem_28 P X')) (h_step_hyp_43050 : MatrixLinearNs1134 B') (h_val_hyp_114 : Indep B' (mvpoly_poly_eq_lem_28 P X'))
    (hU : mvpolyPolyDef_12 B₁ (core_arithmetic_iff_lem_206 X) = mvpolyPolyDef_12 B' (core_arithmetic_iff_lem_206 X'))
    (hδ : dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₁ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 P)
      (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 P) ≤ δ) :
    dist (ζ.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 P) (ζ'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 P) ≤
      2 / sc.T + 2 * δ +
        √(2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T))) := by
  classical
  set W := w.A.toConvexMeasureNs210 with hW
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have prop_fld_1244 : 0 ≤ δ := le_trans dist_nonneg hδ
  have hP : MatrixLinearNs1134 P := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_36836
  have hX' : MatrixLinearNs1134 X' := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_step_hyp_36836
  have h_step_hyp_57904 : Indep P X' := ((convex_measure_iff_lem_102).1 h_step_hyp_36836).2.2
  have h_step_hyp_6944 : MatrixLinearNs1134 fun o => (B₁ o, X o) :=
    (convex_measure_iff_lem_102).2 ⟨h_step_hyp_16238, h_le_hyp_10292, Indep.mono h_step_hyp_47080 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) h_card_eq_hyp_30⟩
  have h_step_hyp_8162 : MatrixLinearNs1134 fun o => (B' o, X' o) :=
    (convex_measure_iff_lem_102).2 ⟨h_step_hyp_43050, hX', Indep.mono h_val_hyp_114 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.inj_eq_lem_156 P X')⟩
  have h1 := ζ.cell Q hQ h_log_le_hyp_872 J B₁ X h_step_hyp_6944
  have h2 := ζ'.cell Q hQ' h_log_le_hyp_872 J B' X' h_step_hyp_8162
  rw [hU] at h1
  set U : towerBound → ZMod Q := mvpolyPolyDef_12 B' (core_arithmetic_iff_lem_206 X') with h_step_hyp_40330
  have h_step_hyp_25490 : IsConvexMeasureEqPred184 U (mvpoly_poly_eq_lem_28 B' X') := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [U, mvpolyPolyDef_12, core_arithmetic_iff_lem_206, h1, h2]
  have h_step_hyp_55434 : Indep B' X' := ((convex_measure_iff_lem_102).1 h_step_hyp_8162).2.2
  have h_step_hyp_31472 : MatrixLinearNs1134 U :=
    (Indep.wittSubspaceDef_454 h_step_hyp_43050 h_step_hyp_55434 fun x : ZMod q' => Equiv.addRight (((x.val : ℤ)) : ZMod Q)).1
  have h_le_hyp_2190 : Indep (mvpoly_poly_eq_lem_28 B' X') P := by
    have h0 : Indep B' (mvpoly_poly_eq_lem_28 X' P) := Indep.mono h_val_hyp_114 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (by
      intro ω ω' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      simp only [mvpoly_poly_eq_lem_28, h1, h2])
    exact (Indep.convex_measure_eq_lem_18 h0 h_step_hyp_57904.symm).1
  have h_card_le_hyp_42 : Indep U P := Indep.mono h_le_hyp_2190 h_step_hyp_25490 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
  have h_step_hyp_8286 : Indep B₁ P := Indep.mono h_step_hyp_47080 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 P X')
  have h_step_hyp_62732 : Indep B' P := Indep.mono h_val_hyp_114 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 P X')
  have h_step_hyp_26166 : Indep X B₁ := Indep.mono h_step_hyp_47080.symm h_card_eq_hyp_30 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
  have h_step_hyp_52596 : Indep X' B' := h_step_hyp_55434.symm
  have h_step_hyp_36220 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 P X') (ζ.Y X) := convex_measure_prop_lem_1572 h_card_eq_hyp_30 (ζ.fix X h_le_hyp_10292)
  have IsCombinatoricsGraphLePred42 : ConvexMeasureConeNs2 P (IsMvpolyPolyIdealEqZeroPred12 W P) := convex_measure_eq_lem_6708 hP.1
  have h_step_hyp_43252 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 P X') (IsMvpolyPolyIdealEqZeroPred12 W P) := convex_measure_prop_lem_1572 (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 P X') IsCombinatoricsGraphLePred42
  have h_step_hyp_13210 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 P X') (ζ'.Y X') := convex_measure_prop_lem_1572 (CombinatoricsGraphNs104.inj_eq_lem_156 P X') (ζ'.fix X' hX')
  have h_step_hyp_44072 : ConvexMeasureConeNs2 B₁ (IsMvpolyPolyIdealEqZeroPred12 W B₁) := convex_measure_eq_lem_6708 h_step_hyp_16238.1
  have h_step_hyp_32968 : ConvexMeasureConeNs2 B' (IsMvpolyPolyIdealEqZeroPred12 W B') := convex_measure_eq_lem_6708 h_step_hyp_43050.1
  have h_step_hyp_62884 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B' X') (J.Y U) := convex_measure_prop_lem_1572 h_step_hyp_25490 (J.fix U h_step_hyp_31472)
  have h_step_hyp_54320 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B' X') (IsMvpolyPolyIdealEqZeroPred12 W B') := convex_measure_prop_lem_1572 (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 B' X') h_step_hyp_32968
  have h_eq_zero_hyp_8 : (ζ.Y X).integrable_integral_eq_of_tendsto_lem = 0 := ζ.mean X h_le_hyp_10292
  have h_eq_zero_hyp_94 : (ζ'.Y X').integrable_integral_eq_of_tendsto_lem = 0 := ζ'.mean X' hX'
  have h_step_hyp_22870 : (J.Y U).integrable_integral_eq_of_tendsto_lem = 0 := J.mean U h_step_hyp_31472
  have mZ : (IsMvpolyPolyIdealEqZeroPred12 W P).integrable_integral_eq_of_tendsto_lem = 0 := convex_measure_eq_zero_lem_636 P hP.1
  have h_eq_zero_hyp_60 : (IsMvpolyPolyIdealEqZeroPred12 W B').integrable_integral_eq_of_tendsto_lem = 0 := convex_measure_eq_zero_lem_636 B' h_step_hyp_43050.1
  have nN : ∀ y : w.A.M.F, y.integrable_integral_eq_of_tendsto_lem = 0 → ConvexMeasureConeNs14 y := fun y h => convex_measure_eq_lem_3976 h
  have h_step_hyp_8300 : ∀ x y : w.A.M.F, (x ⊞₂ y).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem + y.integrable_integral_eq_of_tendsto_lem := fun x y => FilteredRingGrading.convex_measure_eq_lem_1062 x y
  have h_eq_hyp_7378 := nN _ h_eq_zero_hyp_8
  have h_eq_hyp_8058 := nN _ h_eq_zero_hyp_94
  have h_step_hyp_63304 := nN _ h_step_hyp_22870
  have iZ := nN _ mZ
  have iB' := nN _ h_eq_zero_hyp_60
  have core_arithmetic_le_lem_4728 : ConvexMeasureConeNs14 (ζ.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) := nN _ (by rw [h_step_hyp_8300, h_eq_zero_hyp_8, mZ]; ring)
  have core_arithmetic_le_lem_2850 : ConvexMeasureConeNs14 (ζ'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) := nN _ (by rw [h_step_hyp_8300, h_eq_zero_hyp_94, mZ]; ring)
  have core_arithmetic_le_lem_5274 : ConvexMeasureConeNs14 ((ζ.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ⊞₂ (ζ'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P)) :=
    nN _ (by rw [h_step_hyp_8300, h_step_hyp_8300, h_step_hyp_8300, h_eq_zero_hyp_8, h_eq_zero_hyp_94, mZ]; ring)
  have h_step_hyp_23226 : ConvexMeasureConeNs14 (J.Y U ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B') := nN _ (by rw [h_step_hyp_8300, h_step_hyp_22870, h_eq_zero_hyp_60]; ring)
  have h_step_hyp_58052 : ConvexMeasureConeNs14 (J.Y U ⊞₂ 0) := by rw [convex_measure_eq_lem_2852]; exact h_step_hyp_63304
  have i0 : ConvexMeasureConeNs14 (0 : w.A.M.F) := nN _ (by rw [FilteredRingGrading.convex_measure_eq_zero_lem_854])
  have h_step_hyp_25296 : Indep (mvpoly_poly_eq_lem_28 P X') B₁ := h_step_hyp_47080.symm
  have h_sum_mem_hyp_92 : Indep (mvpoly_poly_eq_lem_28 P X') B' := h_val_hyp_114.symm
  have WittSubspaceWeightNs10 := convex_measure_eq_lem_7626 (W := W) h_step_hyp_25296 core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_5274 (ConvexMeasureNs1908.convex_measure_eq_lem_178 h_step_hyp_36220 h_step_hyp_43252) (ConvexMeasureNs1908.convex_measure_eq_lem_178 h_step_hyp_13210 h_step_hyp_43252) h_step_hyp_44072 h_step_hyp_44072
  have N2 := (convex_measure_eq_lem_7626 (W := W) h_step_hyp_25296 h_eq_hyp_7378 iZ core_arithmetic_le_lem_4728 h_step_hyp_36220 h_step_hyp_43252 h_step_hyp_44072 (Chain2.zmod_eventually_lem_12 B₁)).2.2
  have MatrixLinearNs1366 := convex_measure_eq_lem_7626 (W := W) h_le_hyp_2190 h_step_hyp_63304 iB' h_step_hyp_23226 h_step_hyp_62884 h_step_hyp_54320 (Chain2.zmod_eventually_lem_12 P) IsCombinatoricsGraphLePred42
  have ArtinGaloisNs2224 := (convex_measure_eq_lem_7626 (W := W) h_sum_mem_hyp_92 h_eq_hyp_8058 iZ core_arithmetic_le_lem_2850 h_step_hyp_13210 h_step_hyp_43252 h_step_hyp_32968 (Chain2.zmod_eventually_lem_12 B')).2.2
  have MatrixLinearNs1506 := (convex_measure_eq_lem_7626 (W := W) h_sum_mem_hyp_92 h_eq_hyp_8058 iZ core_arithmetic_le_lem_2850 h_step_hyp_13210 h_step_hyp_43252 (Chain2.zmod_eventually_lem_12 B') h_step_hyp_32968).2.2
  have MatrixLinearNs2642 := (convex_measure_eq_lem_7626 (W := W) h_step_hyp_25296 h_eq_hyp_8058 iZ core_arithmetic_le_lem_2850 h_step_hyp_13210 h_step_hyp_43252 (Chain2.zmod_eventually_lem_12 B₁) h_step_hyp_44072).2.2
  have MatrixLinearNs2746 := (convex_measure_eq_lem_7626 (W := W) h_card_le_hyp_42 h_step_hyp_63304 i0 h_step_hyp_58052 (J.fix U h_step_hyp_31472) (Chain2.zmod_eventually_lem_12 U) (Chain2.zmod_eventually_lem_12 P) IsCombinatoricsGraphLePred42).2.1
  simp only [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438] at N2 MatrixLinearNs1366 ArtinGaloisNs2224 MatrixLinearNs1506 MatrixLinearNs2642 MatrixLinearNs2746
  rw [dist_self] at WittSubspaceWeightNs10
  have h_step_hyp_62782 : tensorLiouvilleDef_126 (J.Y U) (IsMvpolyPolyIdealEqZeroPred12 W P) = 0 := by rw [MatrixLinearNs2746, convex_measure_eq_zero_lem_578, convex_measure_eq_zero_lem_128]; ring
  have h_step_hyp_7114 : tensorLiouvilleDef_126 (J.Y U) (IsMvpolyPolyIdealEqZeroPred12 W B' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) = tensorLiouvilleDef_126 (J.Y U) (IsMvpolyPolyIdealEqZeroPred12 W B') := by
    rw [MatrixLinearNs1366.2.1, convex_measure_eq_zero_lem_578]; ring
  have h_exists_hyp_54 := J.abs_le_of_zmod_lem w h_step_hyp_31472
  have h_le_hyp_12792 := J.abs_le_lem_2132 w h_step_hyp_31472
  have h_norm_hyp_56 := hζ.finrank_abs_zmod_eq_lem X h_le_hyp_10292
  have h_eq_hyp_9008 := hζ'.finrank_abs_zmod_eq_lem X' hX'
  have h_mem_hyp_4128 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_le_hyp_13692
  have h_le_hyp_12982 : 2 * √sc.T ≤ 2 * √(2 * sc.T) := by gcongr; linarith
  have h_step_hyp_56404 : (2 * √(2 * sc.T)) ^ 2 = 8 * sc.T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hJ2 : norm_integral_eq_of_measurable_lem (J.Y U) ^ 2 ≤ 4 * sc.T := by
    have := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) h_le_hyp_12792 2
    rw [mul_pow, Real.sq_sqrt val_fld_2864.le] at this
    linarith
  have h_mem_hyp_1250 : norm_integral_eq_of_measurable_lem (J.Y U) ≤ 2 * √(2 * sc.T) := h_le_hyp_12792.trans h_le_hyp_12982
  have h_le_hyp_6974 : norm_integral_eq_of_measurable_lem (ζ.Y X) ≤ 2 * √(2 * sc.T) := by
    have : norm_integral_eq_of_measurable_lem (ζ.Y X) ^ 2 ≤ (2 * √(2 * sc.T)) ^ 2 := by
      rw [h_step_hyp_56404]
      have a1 := abs_le.1 h_exists_hyp_54
      have a2 := abs_le.1 h_norm_hyp_56
      linarith
    exact (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (by positivity) two_ne_zero).1 this
  have h_step_hyp_722 : norm_integral_eq_of_measurable_lem (ζ'.Y X') ≤ 2 * √(2 * sc.T) := by
    have : norm_integral_eq_of_measurable_lem (ζ'.Y X') ^ 2 ≤ (2 * √(2 * sc.T)) ^ 2 := by
      rw [h_step_hyp_56404]
      have a1 := abs_le.1 h_exists_hyp_54
      have a2 := abs_le.1 h_eq_hyp_9008
      linarith
    exact (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (by positivity) two_ne_zero).1 this
  have hn1 : |norm_integral_eq_of_measurable_lem (J.Y U) ^ 2 - norm_integral_eq_of_measurable_lem (ζ.Y X) ^ 2| ≤ 2 / sc.T := by
    have a1 := abs_le.1 h_exists_hyp_54
    have a2 := abs_le.1 h_norm_hyp_56
    have h_step_hyp_50432 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [abs_le, h_step_hyp_50432]
    constructor <;> linarith
  have hn2 : |norm_integral_eq_of_measurable_lem (J.Y U) ^ 2 - norm_integral_eq_of_measurable_lem (ζ'.Y X') ^ 2| ≤ 2 / sc.T := by
    have a1 := abs_le.1 h_exists_hyp_54
    have a2 := abs_le.1 h_eq_hyp_9008
    have h_step_hyp_50432 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [abs_le, h_step_hyp_50432]
    constructor <;> linarith
  have h_ideal_hyp_20 : ∀ V : towerBound → ZMod Q, Loc V → H V ≤ 2 * sc.T := fun V hV =>
    (PlacedTensorLiouville.Heights.ConvexMeasureNs320.log_card_le_lem_28 hV).trans (by rw [ZMod.card]; linarith)
  have ArtinGaloisNs1956 := ArtinDedekindLSeries.PolynomialRingsNs50.sqrt_abs_le_lem_6 W h_step_hyp_16238.1 h_le_hyp_10292.1 h_step_hyp_26166 h_step_hyp_22870 h_eq_zero_hyp_8 h_eq_hyp_7378 (ζ.fix X h_le_hyp_10292) (h_ideal_hyp_20 B₁ h_step_hyp_16238.1) h_mem_hyp_1250 h_le_hyp_6974 h1 hn1
  have ArtinGaloisNs2232 := ArtinDedekindLSeries.PolynomialRingsNs50.sqrt_abs_le_lem_6 W h_step_hyp_43050.1 hX'.1 h_step_hyp_52596 h_step_hyp_22870 h_eq_zero_hyp_94 h_eq_hyp_8058 (ζ'.fix X' hX') (h_ideal_hyp_20 B' h_step_hyp_43050.1) h_mem_hyp_1250 h_step_hyp_722
    h2 hn2
  have h_eq_hyp_8376 := (convex_measure_eq_zero_lem_1022 (W := W) h_step_hyp_8286).1
  have h_eq_hyp_8806 := (convex_measure_eq_zero_lem_1022 (W := W) h_step_hyp_62732).1
  have h_step_hyp_58928 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' P) := (convex_measure_iff_lem_102).2 ⟨h_step_hyp_43050, hP, h_step_hyp_62732⟩
  have h_step_hyp_20548 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B₁ P) := (convex_measure_iff_lem_102).2 ⟨h_step_hyp_16238, hP, h_step_hyp_8286⟩
  have h_le_hyp_8008 : ∀ V : towerBound → ZMod Q, Loc (mvpoly_poly_eq_lem_28 V P) → norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 V P)) ≤ √sc.T := by
    intro V hV
    rw [Real.le_sqrt (convex_measure_eq_zero_lem_728 _) val_fld_2864.le, convex_measure_eq_lem_5852 hV]
    exact (PlacedTensorLiouville.Heights.ConvexMeasureNs320.log_card_le_lem_28 hV).trans diff_on_diff_exists_lem_8
  have h_step_hyp_29482 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W B₁ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ≤ √sc.T := by rw [← h_eq_hyp_8376]; exact h_le_hyp_8008 B₁ h_step_hyp_20548.1
  have h_le_hyp_11278 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W B' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ≤ √sc.T := by rw [← h_eq_hyp_8806]; exact h_le_hyp_8008 B' h_step_hyp_58928.1
  have h_eq_hyp_7534 := convex_measure_le_lem_888 (J.Y U) (IsMvpolyPolyIdealEqZeroPred12 W B₁ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) (IsMvpolyPolyIdealEqZeroPred12 W B' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P)
  have hΔ : tensorLiouvilleDef_126 (J.Y U) (IsMvpolyPolyIdealEqZeroPred12 W B₁ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) - tensorLiouvilleDef_126 (J.Y U) (IsMvpolyPolyIdealEqZeroPred12 W B' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ≤ δ * (6 * √sc.T) := by
    have hfac : 2 * norm_integral_eq_of_measurable_lem (J.Y U) + norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W B₁ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) + norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W B' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ≤ 6 * √sc.T := by
      linarith
    have h_le_hyp_11566 : 0 ≤ 2 * norm_integral_eq_of_measurable_lem (J.Y U) + norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W B₁ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) + norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W B' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) := by
      have := convex_measure_eq_zero_lem_728 (J.Y U)
      have := convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 W B₁ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P)
      have := convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 W B' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P)
      linarith
    exact h_eq_hyp_7534.trans (mul_le_mul hδ hfac h_le_hyp_11566 prop_fld_1244)
  have hreg := convex_measure_le_lem_2584 (J.Y U) (IsMvpolyPolyIdealEqZeroPred12 W B₁) (IsMvpolyPolyIdealEqZeroPred12 W P)
  have h_eq_hyp_5532 := abs_le.1 ArtinGaloisNs1956
  have h_eq_hyp_8214 := abs_le.1 ArtinGaloisNs2232
  have norm_le_lem_480 : dist ((J.Y U ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B₁) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) (J.Y U ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W B₁ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P)) ^ 2 ≤
      2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T)) := by
    rw [h_step_hyp_7114] at hΔ
    linarith [h_eq_hyp_5532.1, h_eq_hyp_8214.2, h_step_hyp_62782]
  have hr : dist ((J.Y U ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B₁) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) (J.Y U ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W B₁ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P)) ≤
      √(2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt norm_le_lem_480)
  have h_step_hyp_27802 : dist ((ζ.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B₁) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ((J.Y U ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B₁) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ≤ 1 / sc.T := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]
    exact h1
  have h_step_hyp_23746 : dist (J.Y U ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W B₁ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P)) (J.Y U ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W B' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P)) ≤ δ := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact hδ
  have h_step_hyp_4750 : dist ((J.Y U ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ((ζ'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ≤ 1 / sc.T := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2
  have h_step_hyp_12672 : dist ((ζ'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B') ((ζ'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B₁) ≤ δ := by
    rw [← MatrixLinearNs1506, ← MatrixLinearNs2642]
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, zero_add, convex_measure_eq_lem_5090 (IsMvpolyPolyIdealEqZeroPred12 W P) (IsMvpolyPolyIdealEqZeroPred12 W B'), convex_measure_eq_lem_5090 (IsMvpolyPolyIdealEqZeroPred12 W P) (IsMvpolyPolyIdealEqZeroPred12 W B₁), dist_comm]
    exact hδ
  have h_le_hyp_7034 : dist ((ζ.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B₁) ((ζ'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B₁) ≤
      2 / sc.T + 2 * δ +
        √(2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T))) := by
    rw [← N2]
    have t1 := dist_triangle ((ζ.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B₁) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ((J.Y U ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B₁) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P)
      ((ζ'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B₁)
    have t2 := dist_triangle ((J.Y U ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B₁) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) (J.Y U ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W B₁ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P))
      ((ζ'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B₁)
    have matrix_linear_le_lem_2088 := dist_triangle (J.Y U ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W B₁ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P)) (J.Y U ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W B' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P))
      ((ζ'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B₁)
    have matrix_linear_lt_lem_352 := dist_triangle ((J.Y U ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ((ζ'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P)
      ((ζ'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B₁)
    rw [MatrixLinearNs1366.2.2] at matrix_linear_le_lem_2088 h_step_hyp_23746
    rw [ArtinGaloisNs2224] at matrix_linear_lt_lem_352 h_step_hyp_4750
    rw [show 2 / sc.T + 2 * δ = 1 / sc.T + δ + 1 / sc.T + δ by ring]
    linarith
  have hd := dist_nonneg (x := ζ.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) (y := ζ'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P)
  have hd' := dist_nonneg (x := (ζ.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B₁) (y := (ζ'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B₁)
  have hsq : dist (ζ.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) (ζ'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ^ 2 ≤
      dist ((ζ.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B₁) ((ζ'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W P) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W B₁) ^ 2 := by
    exact le_of_eq (by rw [WittSubspaceWeightNs10.1]; ring)
  exact ((pow_le_pow_iff_left₀ hd hd' two_ne_zero).1 hsq).trans h_le_hyp_7034

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1564
