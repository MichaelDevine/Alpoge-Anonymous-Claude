module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ArtinGalois.ArtinGaloisNs1550CardLe1210
public import Proofs.ArtinGalois.ArtinGaloisNs720CardLe50
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.ArtinGalois.ArtinGaloisNs2036ArtinGaloisEq
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGalois1838
public import Proofs.ArtinGalois.ArtinGaloisNs816ArtinGalois2154
public import Proofs.ArtinGalois.QuantitativeConvexMeasureEqPart7
public import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1070
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem card_le_lem_850 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → ConvexMeasureNs884 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (E.P ^ r))
      (H : ∀ i, towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.ArtinGaloisNs1154 m (b i) (q i)) → (∀ i, E.ArtinGaloisNs1154 m (c i) (q i)) → (∀ i, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.SchemesCurvesNs40 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      MatrixLinearNs1134 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun ω (i : ι) => D i ω))) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q X)) ≤ tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun ω (i : ι) => D i ω))) (E.S.zmodZmodDef (E.artinGaloisDef_332 c (fun _ => E.top) (fun i => E.zmodDef_134 r (D i) (H i) E.top))) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h_step_hyp_16080⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.card_le_lem_912 (L := L) κ (k + κ + 5)
  obtain ⟨c₂, hV⟩ := ArtinGaloisNs1550.card_le_lem_1210 (L := L) κ
  obtain ⟨c₃, hN⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.card_le_lem_878 (L := L) κ
  obtain ⟨c₄, h_le_hyp_9538⟩ := ArtinGaloisNs720.artin_galois_le_lem_3760 (L := L)
  refine ⟨k₁, c₁ + c₂ + c₃ + c₄ + k + κ + 20, ?_⟩
  intro E hE ι _ _ m r b c q _ X D H hι hr hb hc h_mem_hyp_2456 h_step_hyp_57970 htop hU
  classical
  haveI := E.w.toExt.artin_galois_eq_lem_1964
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ val_fld_588 (by omega : c₁ + c₂ + c₃ + c₄ + k + κ + 20 ≠ 0)).trans hE.2.1
  have hcR : c₁ + c₂ + c₃ + c₄ + k + κ + 20 ≤ E.matrixDef_284 := hE.1
  set X' : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i) := fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))
  set D'' : ∀ i, towerBound → convexMeasureDef_696 E.w.D E.top := fun i => E.zmodDef_134 r (D i) (H i) E.top
  set W : ∀ i, towerBound → convexMeasureDef_696 E.w.D E.top := fun i => E.mvpoly_poly_deriv_exists_lem_52 (D'' i) (X' i)
  set IsArtinGaloisMemPred14 : towerBound → ∀ i, convexMeasureDef_696 E.w.D (q i) := fun ω i => X' i ω
  set PolynomialRingsNs280 : towerBound → ι → convexMeasureDef_696 E.w.D (E.P ^ r) := fun ω i => D i ω
  set AbelianHeightsNs252 : towerBound → ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r) := fun ω i => H i ω
  set ConvexMeasureNs1494 : towerBound → ι → convexMeasureDef_696 E.w.D E.top := fun ω i => W i ω
  set h_step_hyp_7444 : towerBound → ι → convexMeasureDef_696 E.w.D E.top := fun ω i => D'' i ω
  obtain ⟨polynomial_rings_le_lem_1622, h_step_hyp_15584, hVc, hres, hiv, h_mem_hyp_2262, h_step_hyp_23864⟩ :=
    hV E (hE.mono (by omega)) m r q X D H hι hr h_step_hyp_57970 htop hU
  have h_step_hyp_40784 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 IsArtinGaloisMemPred14 (mvpoly_poly_eq_lem_28 PolynomialRingsNs280 AbelianHeightsNs252)) := polynomial_rings_le_lem_1622
  have h_step_hyp_39754 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 IsArtinGaloisMemPred14 ConvexMeasureNs1494) := h_step_hyp_15584
  have hUc : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_7444 IsArtinGaloisMemPred14) := hVc
  have hJX : E.IsArtinGaloisPropPred54 X := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (show MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (i : ι) => X i ω) (mvpoly_poly_eq_lem_28 PolynomialRingsNs280 AbelianHeightsNs252)) from hU)
  have h_eq_hyp_9132 : E.IsArtinGaloisPropPred54 W := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_step_hyp_39754
  have h_step_hyp_21332 : MatrixLinearNs1134 IsArtinGaloisMemPred14 := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_40784
  have h_step_hyp_20882 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 PolynomialRingsNs280 AbelianHeightsNs252) := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_step_hyp_40784
  have h_step_hyp_36800 : MatrixLinearNs1134 PolynomialRingsNs280 := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_20882
  have h_step_hyp_42106 : MatrixLinearNs1134 h_step_hyp_7444 := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hUc
  have h_step_hyp_55848 : ∀ i, MatrixLinearNs1134 (X' i) := fun i => ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := X')).1 h_step_hyp_21332).1 i
  have h_integrable_hyp_114 : ∀ i, MatrixLinearNs1134 (W i) := fun i => ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := W)).1 h_eq_hyp_9132).1 i
  have h_step_hyp_43994 : ∀ i, MatrixLinearNs1134 (D'' i) := fun i => ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := D'')).1 h_step_hyp_42106).1 i
  have h_step_hyp_47322 : ∀ i, E.ArtinGaloisNs1154 m (c i) E.top := fun i =>
    h_le_hyp_9538 E (hE.mono (by omega)) m (c i) (hc i).1 (hc i).2.1 (hc i).2.2.1 (hc i).2.2.2.1
  have h_step_hyp_4600 : ∀ _ : ι, E.SchemesCurvesNs40 m r E.top := fun i => by
    refine ArtinGaloisNs1624.convex_measure_prop_lem_1070 E hr ?_
    have h1 := (h_step_hyp_57970 i).1
    have h_le_hyp_814 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have h2 : (q i : ℝ) ≤ E.top := by exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ h_le_hyp_814) (htop i)
    linarith
  have e₁ := h_step_hyp_16080 E (hE.mono (by omega)) m r c q (fun _ => E.top) X W hι hc h_step_hyp_47322 h_mem_hyp_2456 h_step_hyp_57970 h_step_hyp_4600 hJX h_eq_hyp_9132 hres
  have h_step_hyp_36928 : ∀ {a : ConvexMeasureNs884 L} {qq : ℕ}, E.ArtinGaloisNs1154 m a qq → ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, hf.2.2.2.1⟩
  have h_step_hyp_17556 : PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 IsArtinGaloisMemPred14 (E.artinGaloisDef_332 b q X') :=
    AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_1974 E.w _ fun i _ =>
      (E.ℛ.fix (X' i) (h_step_hyp_36928 (hb i)) (hb i).2.2.2.2 (h_step_hyp_55848 i)).mono (fun o o' h => congrFun h i)
  have h_mem_hyp_2742 : ConvexMeasureConeNs14 (E.artinGaloisDef_332 b q X') := AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_2154 E.w _ fun i _ =>
    E.ℛ.coreArithmeticDef_824 (X' i) (h_step_hyp_36928 (hb i)) (hb i).2.2.2.2 (h_step_hyp_55848 i)
  have h_step_hyp_38618 : PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 ConvexMeasureNs1494 (E.artinGaloisDef_332 c (fun _ => E.top) W) :=
    AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_1974 E.w _ fun i _ =>
      (E.ℛ.fix (W i) (h_step_hyp_36928 (h_step_hyp_47322 i)) (h_step_hyp_47322 i).2.2.2.2 (h_integrable_hyp_114 i)).mono (fun o o' h => congrFun h i)
  have hNB : ConvexMeasureConeNs14 (E.artinGaloisDef_332 c (fun _ => E.top) W) := AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_2154 E.w _ fun i _ =>
    E.ℛ.coreArithmeticDef_824 (W i) (h_step_hyp_36928 (h_step_hyp_47322 i)) (h_step_hyp_47322 i).2.2.2.2 (h_integrable_hyp_114 i)
  have h_step_hyp_24278 : ∀ i o o', D i o = D i o' → H i o = H i o' → D'' i o = D'' i o' := by
    intro i o o' h1 h2
    funext j
    show E.zmodDef_134 r (D i) (H i) E.top o j = E.zmodDef_134 r (D i) (H i) E.top o' j
    simp only [SchemesCurvesNs564.zmodDef_134]
    rw [ArtinGaloisNs2036.artin_galois_eq_lem_202 E r (D i) o j, ArtinGaloisNs2036.artin_galois_eq_lem_202 E r (D i) o' j, h1, h2]
  have h_step_hyp_59638 : PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 PolynomialRingsNs280 AbelianHeightsNs252) (E.artinGaloisDef_332 c (fun _ => E.top) D'') :=
    AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_1974 E.w _ fun i _ =>
      (E.ℛ.fix (D'' i) (h_step_hyp_36928 (h_step_hyp_47322 i)) (h_step_hyp_47322 i).2.2.2.2 (h_step_hyp_43994 i)).mono (fun o o' h =>
        h_step_hyp_24278 i o o' (congrArg (fun p => p.1 i) h) (congrArg (fun p => p.2 i) h))
  have h_step_hyp_9868 : ConvexMeasureConeNs14 (E.artinGaloisDef_332 c (fun _ => E.top) D'') :=
    AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_2154 E.w _ fun i _ =>
      E.ℛ.coreArithmeticDef_824 (D'' i) (h_step_hyp_36928 (h_step_hyp_47322 i)) (h_step_hyp_47322 i).2.2.2.2 (h_step_hyp_43994 i)
  have h_step_hyp_19608 : PlacedTensorLiouville.MatrixLinearNs370.Loc PolynomialRingsNs280 := h_step_hyp_36800.1
  have h_finite_hyp_38 : PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 PolynomialRingsNs280 AbelianHeightsNs252) (IsMvpolyPolyIdealEqZeroPred12 E.w.W PolynomialRingsNs280) :=
    (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_6708 h_step_hyp_19608).mono (fun o o' h => congrArg Prod.fst h)
  have h_step_hyp_2194 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 E.w.W PolynomialRingsNs280) := (AnalyticZeroFree.Field.Quantitative.core_arithmetic_eq_lem_18084 (h := E.w.toConvexMeasureReductionNs) h_step_hyp_19608).coreArithmeticDef_824
  have h_step_hyp_35754 : PlacedTensorLiouville.MatrixLinearNs370.Loc IsArtinGaloisMemPred14 := h_step_hyp_21332.1
  have h_step_hyp_16914 : AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs (IsMvpolyPolyIdealEqZeroPred12 E.w.W IsArtinGaloisMemPred14) := AnalyticZeroFree.Field.Quantitative.core_arithmetic_eq_lem_18084 h_step_hyp_35754
  obtain ⟨u', hu', ho', h_step_hyp_48030, h_step_hyp_12416⟩ := ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_19906 (h := E.w.toConvexMeasureReductionNs) h_step_hyp_40784 (1 : ℝ≥0)
  obtain ⟨u'', hu'', h_le_hyp_5374, h_step_hyp_49494, h_step_hyp_14592⟩ := ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_19906 (h := E.w.toConvexMeasureReductionNs) h_step_hyp_39754 (1 : ℝ≥0)
  simp only [one_smul] at ho' h_step_hyp_48030 h_step_hyp_12416 h_le_hyp_5374 h_step_hyp_14592
  have hKA : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W IsArtinGaloisMemPred14) u' (E.artinGaloisDef_332 b q X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W PolynomialRingsNs280) :=
    ho'.convex_measure_eq_lem_6714 (h_step_hyp_48030 _ h_step_hyp_17556) (h_step_hyp_12416 _ h_step_hyp_2194 h_finite_hyp_38)
  have h_step_hyp_124 : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W IsArtinGaloisMemPred14) u' (E.artinGaloisDef_332 c (fun _ => E.top) D'') := h_step_hyp_12416 _ h_step_hyp_9868 h_step_hyp_59638
  have h_step_hyp_46810 : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W IsArtinGaloisMemPred14) u'' (E.artinGaloisDef_332 c (fun _ => E.top) W) := h_step_hyp_14592 _ hNB h_step_hyp_38618
  have hν : (Fintype.card ι : ℝ) ≤ E.sc.T :=
    hι.trans ((pow_le_pow_right₀ val_fld_588 (by omega : κ ≤ c₁ + c₂ + c₃ + c₄ + k + κ + 20)).trans hE.2.1)
  have h_coeff_eq_hyp_48 := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_prop_of_card_lem_66 E.ℛ (a := c) (X := D'') (X' := W) (Z := IsArtinGaloisMemPred14) hν (by omega)
    (fun i => h_step_hyp_36928 (h_step_hyp_47322 i)) (fun i => (h_step_hyp_47322 i).2.2.2.2) (fun i => (h_step_hyp_47322 i).2.2.2.2) hUc h_integrable_hyp_114
    (by rw [PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.H h_step_hyp_21332]; exact h_mem_hyp_2262) (fun _ => 1) (fun _ => Or.inl rfl)
    (fun i z => core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z i)) hiv
  have h_step_hyp_146 := ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_le_lem_1712 E.S h_step_hyp_16914 hu' hu'' ho' h_le_hyp_5374 hKA h_step_hyp_124 h_step_hyp_46810 h_coeff_eq_hyp_48
  have h_step_hyp_26658 : PlacedTensorLiouville.MatrixLinearNs370.Indep IsArtinGaloisMemPred14 PolynomialRingsNs280 :=
    (PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.mvpoly_poly_val_le_lem h_step_hyp_40784).mono (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
      (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _)
  have h_ne_zero_hyp_1368 : tensorLiouvilleDef_126 (E.artinGaloisDef_332 b q X') (IsMvpolyPolyIdealEqZeroPred12 E.w.W PolynomialRingsNs280) = 0 := (convex_measure_eq_zero_lem_106 h_step_hyp_26658 h_step_hyp_17556).2
  have hnA : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 b q X') ≤ E.Z ^ (κ + 1) := hN E (hE.mono (by omega)) m b q X' hι hb h_step_hyp_55848
  have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W PolynomialRingsNs280) ^ 2 ≤ E.Z ^ (κ + 5) := by
    rw [ArtinDedekindLSeries.SchemesCurvesNs564.log_card_eq_lem_40 E PolynomialRingsNs280 h_step_hyp_36800]; exact h_step_hyp_23864
  have hnα : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 b q X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W PolynomialRingsNs280) ≤ E.Z ^ (κ + 3) := by
    have hsq := convex_measure_le_lem_3988 (E.artinGaloisDef_332 b q X') (IsMvpolyPolyIdealEqZeroPred12 E.w.W PolynomialRingsNs280)
    rw [h_ne_zero_hyp_1368] at hsq
    have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 b q X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W PolynomialRingsNs280) := dist_nonneg
    have h_lt_hyp_686 : 0 ≤ norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 b q X') := dist_nonneg
    have hA2 : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 b q X') ^ 2 ≤ E.Z ^ (2 * κ + 2) := by
      calc norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 b q X') ^ 2 ≤ (E.Z ^ (κ + 1)) ^ 2 := pow_le_pow_left₀ h_lt_hyp_686 hnA 2
        _ = E.Z ^ (2 * κ + 2) := by ring
    have p1 : E.Z ^ (2 * κ + 2) ≤ E.Z ^ (2 * κ + 5) := pow_le_pow_right₀ val_fld_588 (by omega)
    have p2 : E.Z ^ (κ + 5) ≤ E.Z ^ (2 * κ + 5) := pow_le_pow_right₀ val_fld_588 (by omega)
    have core_arithmetic_ne_zero_lem_70 : 2 * E.Z ^ (2 * κ + 5) ≤ (E.Z ^ (κ + 3)) ^ 2 := by
      have : (E.Z ^ (κ + 3)) ^ 2 = E.Z * E.Z ^ (2 * κ + 5) := by ring
      rw [this]
      have : (0 : ℝ) ≤ E.Z ^ (2 * κ + 5) := by positivity
      nlinarith [E.prop_fld_1142]
    have hle : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 b q X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W PolynomialRingsNs280) ^ 2 ≤ (E.Z ^ (κ + 3)) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).1 hle
  have core_arithmetic_le_lem_2850 := (abs_le.1 (abs_le_lem_896 (E.S.zmodZmodDef (E.artinGaloisDef_332 b q X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W PolynomialRingsNs280)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q X))
    (E.S.zmodZmodDef (E.artinGaloisDef_332 c (fun _ => E.top) W)))).2
  rw [ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544] at core_arithmetic_le_lem_2850
  have hm1 : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 b q X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W PolynomialRingsNs280) *
      dist (E.S.zmodZmodDef (E.artinGaloisDef_332 c q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c (fun _ => E.top) W)) ≤
      E.Z ^ (κ + 3) * (E.Z ^ (k + κ + 5))⁻¹ := mul_le_mul hnα e₁ dist_nonneg (by positivity)
  have he := ArtinGaloisNs2036.artin_galois_le_lem_1034 E (j := k + κ + 5) (by omega) hZT
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.polynomial_rings_lt_lem_40.le (by positivity)
  have matrix_linear_eq_zero_lem_508 : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 b q X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W PolynomialRingsNs280) * (E.sc.e * E.sc.T ^ 2) ≤
      E.Z ^ (κ + 3) * (E.Z ^ (k + κ + 5))⁻¹ := mul_le_mul hnα he he0 (by positivity)
  have hfin : E.Z ^ (κ + 3) * (E.Z ^ (k + κ + 5))⁻¹ = (E.Z ^ (k + 2))⁻¹ := by
    rw [show k + κ + 5 = (κ + 3) + (k + 2) by ring, pow_add E.Z (κ + 3) (k + 2)]
    have : E.Z ^ (κ + 3) ≠ 0 := pow_ne_zero _ h_diff_hyp.ne'
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ this, one_mul]
  have h2 : 2 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [show k + 2 = k + 1 + 1 by ring, pow_succ, pow_succ, mul_inv, mul_inv]
    have h_step_hyp_14122 : E.Z⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [E.prop_fld_1142])
    have core_arithmetic_exists_lem_758 : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.2 (pow_pos h_diff_hyp k)
    have h_le_hyp_58 : (0 : ℝ) ≤ E.Z⁻¹ := inv_nonneg.2 h_diff_hyp.le
    have hx2 : E.Z⁻¹ * E.Z⁻¹ ≤ 1 / 16 := by nlinarith
    have hx3 := mul_le_mul_of_nonneg_left hx2 core_arithmetic_exists_lem_758.le
    nlinarith
  have key : tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 b q X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W PolynomialRingsNs280)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q X)) ≤
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 b q X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W PolynomialRingsNs280)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c (fun _ => E.top) D'')) + (E.Z ^ k)⁻¹ := by
    linarith
  exact key

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1070

end
