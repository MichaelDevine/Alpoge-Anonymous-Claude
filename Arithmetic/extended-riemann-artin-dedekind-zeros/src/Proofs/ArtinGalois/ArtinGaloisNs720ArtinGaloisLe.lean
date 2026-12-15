module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs720
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_1096 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (x y : X) :
    norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  have h1 := CoreArithmeticNs3666.convex_measure_le_lem_3988 x y
  have h2 := (abs_le.mp (CoreArithmeticNs3666.abs_le_lem_606 x y)).2
  have hx := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 x
  have hy := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 y
  have hxy := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (x ⊞₂ y)
  nlinarith

theorem sum_le_lem_1362 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ν : Type} [Fintype ν]
    (u : ν → X) : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ u) ≤ ∑ i, norm_integral_eq_of_measurable_lem (u i) := by
  classical
  have key : ∀ l : List ν, norm_integral_eq_of_measurable_lem ((l.map u).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => norm_integral_eq_of_measurable_lem (u i)).sum := by
    intro l
    induction l with
    | nil => simp [CoreArithmeticNs3666.convex_measure_iff_lem_362]
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact le_trans (artin_galois_le_lem_1096 _ _) (by linarith)
  have h := key (Finset.univ : Finset ν).toList
  unfold core_arithmetic_prop_lem_1546
  refine le_of_le_of_eq h ?_
  exact Finset.sum_map_toList _ _

theorem artin_galois_le_lem_3040 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m q : ℕ) [NeZero q] (a : ConvexMeasureNs884 L) (X : towerBound → convexMeasureDef_696 E.w.D q), E.ArtinGaloisNs1154 m a q → MatrixLinearNs1134 X →
      norm_integral_eq_of_measurable_lem (E.core_arithmetic_le_lem_14 a q X) ^ 2 ≤ sumDef_634 m a a + (E.sc.T)⁻¹ := by
  refine ⟨3, fun E hE m q _ a X hF hX => ?_⟩
  have core_arithmetic_prop_lem_2528 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a := ⟨hF.1, hF.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, hF.2.2.2.1⟩
  have hc3 : 3 ≤ E.matrixDef_284 := hE.1
  have h1 := ArtinDedekindLSeries.ArtinGaloisNs36.abs_le_lem_436 E.ℛ (by omega) (by omega) core_arithmetic_prop_lem_2528 core_arithmetic_prop_lem_2528 hF.2.2.2.2 hX
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_266] at h1
  have h_eq_hyp_8490 := (abs_le.mp h1).2
  have h_step_hyp_26672 : norm_integral_eq_of_measurable_lem (E.core_arithmetic_le_lem_14 a q X) = norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q X) := by
    show norm_integral_eq_of_measurable_lem (E.S.res.primeDef_126 _) = _
    unfold AnalyticZeroFree.Field.CoreArithmeticNs2216.primeDef_126
    exact (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ _ 0).2
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have h_lt_hyp_1728 : 0 < E.sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T)⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
    have hp : E.sc.T ^ 3 ≤ E.sc.T ^ E.matrixDef_284 := pow_le_pow_right₀ val_fld_5822 hc3
    have hpos : 0 < E.sc.T ^ 3 := by positivity
    have h_eq_hyp_1590 : E.sc.e ≤ (E.sc.T ^ 3)⁻¹ := le_trans he (inv_anti₀ hpos hp)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right h_eq_hyp_1590 (by positivity)
      _ = (E.sc.T)⁻¹ := by
          have val_fld_2864 : E.sc.T ≠ 0 := h_lt_hyp_1728.ne'
          field_simp
  rw [h_step_hyp_26672]
  linarith

theorem card_le_lem_780 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (b : ν → ConvexMeasureNs884 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (CombinatoricsGraphNs270 : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)), (∀ i, E.ArtinGaloisNs1154 m (b i) (q i)) → E.IsArtinGaloisPropPred54 CombinatoricsGraphNs270 →
      norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 b q CombinatoricsGraphNs270)) ≤ Fintype.card ν * (E.Z * E.sc.T) := by
  obtain ⟨c, hc⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.artin_galois_le_lem_2974 (L := L)
  refine ⟨c, ?_⟩
  intro E hE ν _ _ m b q _ CombinatoricsGraphNs270 hF hX
  have hU : ∀ i, MatrixLinearNs1134 (CombinatoricsGraphNs270 i) := (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316.mp hX).1
  have h_diff_hyp : 0 ≤ E.Z := by linarith [E.prop_fld_1142]
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have hZT : E.Z ≤ E.Z * E.sc.T := le_mul_of_one_le_right h_diff_hyp val_fld_5822
  have hi : ∀ i, norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (b i) (q i) (CombinatoricsGraphNs270 i)) ≤ E.Z * E.sc.T := fun i =>
    le_trans ((pow_le_pow_iff_left₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) h_diff_hyp two_ne_zero).mp
      (hc E hE m (q i) (b i) (CombinatoricsGraphNs270 i) (hF i) (hU i))) hZT
  have h_step_hyp_26672 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 b q CombinatoricsGraphNs270)) = norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 b q CombinatoricsGraphNs270) := by
    show norm_integral_eq_of_measurable_lem (E.S.res.primeDef_126 _) = _
    unfold AnalyticZeroFree.Field.CoreArithmeticNs2216.primeDef_126
    exact (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ _ 0).2
  rw [h_step_hyp_26672]
  calc norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 b q CombinatoricsGraphNs270) ≤ ∑ i, norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (b i) (q i) (CombinatoricsGraphNs270 i)) := sum_le_lem_1362 _
    _ ≤ ∑ _i : ν, E.Z * E.sc.T := Finset.sum_le_sum fun i _ => hi i
    _ = Fintype.card ν * (E.Z * E.sc.T) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs720

end
