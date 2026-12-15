module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois1584
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart5
public import Proofs.ArtinGalois.SchemesCurvesNs564MatrixDetCard
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ArtinGalois.ArtinGaloisNs2036ArtinGaloisEq
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGalois1838
public import Proofs.ArtinGalois.ArtinGaloisNs816ArtinGalois2154
public import Proofs.ArtinGalois.QuantitativeConvexMeasureEqPart7
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2074

set_option maxHeartbeats 800000 in
theorem matrix_card_le_lem_16 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → ConvexMeasureNs884 L) (s : ConvexMeasureNs884 L) (G : Matrix ι ι ℤ)
      (mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 : ι → ℕ) [∀ i, NeZero (mvpoly_poly_tot_deg_eq_lem_10 i)] [∀ i, NeZero (h_step_hyp_62858 i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 i)) (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (h_step_hyp_62858 i)) (H : ι → towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.ArtinGaloisNs1154 m (a i) (mvpoly_poly_tot_deg_eq_lem_10 i)) → (∀ i, E.ArtinGaloisNs1154 m s (h_step_hyp_62858 i)) → (∀ i, E.ArtinGaloisNs1154 m (c i) E.top) →
      (∀ i, E.P ^ r ∣ mvpoly_poly_tot_deg_eq_lem_10 i) → (∀ i, E.P ^ r ∣ h_step_hyp_62858 i) → (∀ i, h_step_hyp_62858 i * E.Υ ≤ mvpoly_poly_tot_deg_eq_lem_10 i) → (∀ i, mvpoly_poly_tot_deg_eq_lem_10 i * E.Υ ≤ E.top) →
      MatrixLinearNs1134 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 (fun i => computable_eq_lem_108 (X i) (D i)) ⊞₂ E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D))
               (E.S.zmodZmodDef (E.artinGaloisDef_332 c (fun _ => E.top) (matrixDef_486 E G (matrixDef_102 E G r D H) (fun i => computable_eq_lem_108 (X i) (D i))))) ≤
        tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 (fun i => computable_eq_lem_108 (X i) (D i)) ⊞₂ E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c (fun _ => E.top) (matrixDef_102 E G r D H))) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hV⟩ := ArtinGaloisNs194.matrix_det_card_eq_zero_lem_2 (L := L) κ
  obtain ⟨c₂, hN⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.card_le_lem_878 (L := L) κ
  refine ⟨c₁ + c₂ + k + κ + 20, ?_⟩
  intro E hE ι _ _ m r a c s G mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 _ _ X D H hι hr matrix_linear_le_lem_662 diff_det_eq_of_matrix_lem_6 ha hs hc h_eq_hyp_7576 h_step_hyp_56208 hDX h_step_hyp_25086 hU
  classical
  haveI := E.w.toExt.artin_galois_eq_lem_1964
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ val_fld_588 (by omega : c₁ + c₂ + k + κ + 20 ≠ 0)).trans hE.2.1
  have hcR : c₁ + c₂ + k + κ + 20 ≤ E.matrixDef_284 := hE.1
  have h_eq_hyp_5682 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h_step_hyp_20874 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ val_fld_588 (by norm_num)
    have hh : (r : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := (hr.trans h_step_hyp_20874).trans (Nat.le_ceil _)
    exact_mod_cast hh
  set X' : ∀ i, towerBound → convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 i) := fun i => computable_eq_lem_108 (X i) (D i) with hX'
  set D'' : ι → towerBound → convexMeasureDef_696 E.w.D E.top := matrixDef_102 E G r D H with h_step_hyp_27502
  set W : ι → towerBound → convexMeasureDef_696 E.w.D E.top := matrixDef_486 E G D'' X' with hW
  set IsArtinGaloisMemPred14 : towerBound → ∀ i, convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 i) := fun ω i => X' i ω
  set PolynomialRingsNs280 : towerBound → ∀ i, convexMeasureDef_696 E.w.D (h_step_hyp_62858 i) := fun ω i => D i ω
  set AbelianHeightsNs252 : towerBound → ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r) := fun ω i => H i ω
  set ConvexMeasureNs1494 : towerBound → ι → convexMeasureDef_696 E.w.D E.top := fun ω i => W i ω
  set h_step_hyp_7444 : towerBound → ι → convexMeasureDef_696 E.w.D E.top := fun ω i => D'' i ω
  obtain ⟨hM1, hM2, hM3, h_le_hyp_9894⟩ := artin_galois_prop_of_matrix_det_lem_10 E G r X D H h_eq_hyp_5682 h_step_hyp_56208 diff_det_eq_of_matrix_lem_6 hU
  obtain ⟨hVc, hiv, h_mem_hyp_2262⟩ :=
    hV E (hE.mono (by omega)) r G mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 X D H hι hr matrix_linear_le_lem_662 diff_det_eq_of_matrix_lem_6 h_eq_hyp_7576 h_step_hyp_56208 hDX h_step_hyp_25086 hU
  have h_step_hyp_40784 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 IsArtinGaloisMemPred14 (mvpoly_poly_eq_lem_28 PolynomialRingsNs280 AbelianHeightsNs252)) := hM3
  have h_step_hyp_39754 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 IsArtinGaloisMemPred14 ConvexMeasureNs1494) := h_le_hyp_9894
  have hUc : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_7444 IsArtinGaloisMemPred14) := hVc
  have h_eq_hyp_9132 : E.IsArtinGaloisPropPred54 W := hM2
  have h_step_hyp_21332 : MatrixLinearNs1134 IsArtinGaloisMemPred14 := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_40784
  have h_step_hyp_20882 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 PolynomialRingsNs280 AbelianHeightsNs252) := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_step_hyp_40784
  have h_step_hyp_36800 : MatrixLinearNs1134 PolynomialRingsNs280 := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_20882
  have h_step_hyp_42106 : MatrixLinearNs1134 h_step_hyp_7444 := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hUc
  have h_step_hyp_55848 : ∀ i, MatrixLinearNs1134 (X' i) := hM1
  have h_integrable_hyp_114 : ∀ i, MatrixLinearNs1134 (W i) := fun i => ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := W)).1 h_eq_hyp_9132).1 i
  have h_le_hyp_12454 : ∀ i, MatrixLinearNs1134 (D i) := fun i => ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := D)).1 h_step_hyp_36800).1 i
  have h_step_hyp_43994 : ∀ i, MatrixLinearNs1134 (D'' i) := fun i => ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := D'')).1 h_step_hyp_42106).1 i
  have h_step_hyp_36928 : ∀ {b : ConvexMeasureNs884 L} {qq : ℕ}, E.ArtinGaloisNs1154 m b qq → ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m b :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, hf.2.2.2.1⟩
  have h_step_hyp_17556 : PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 IsArtinGaloisMemPred14 (E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 X') :=
    AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_1974 E.w _ fun i _ =>
      (E.ℛ.fix (X' i) (h_step_hyp_36928 (ha i)) (ha i).2.2.2.2 (h_step_hyp_55848 i)).mono (fun o o' h => congrFun h i)
  have h_step_hyp_49276 : PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 PolynomialRingsNs280 AbelianHeightsNs252) (E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D) :=
    AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_1974 E.w _ fun i _ =>
      (E.ℛ.fix (D i) (h_step_hyp_36928 (hs i)) (hs i).2.2.2.2 (h_le_hyp_12454 i)).mono (fun o o' h => congrArg (fun p => p.1 i) h)
  have h_le_hyp_12420 : ConvexMeasureConeNs14 (E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D) := AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_2154 E.w _ fun i _ =>
    E.ℛ.coreArithmeticDef_824 (D i) (h_step_hyp_36928 (hs i)) (hs i).2.2.2.2 (h_le_hyp_12454 i)
  have h_step_hyp_38618 : PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 ConvexMeasureNs1494 (E.artinGaloisDef_332 c (fun _ => E.top) W) :=
    AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_1974 E.w _ fun i _ =>
      (E.ℛ.fix (W i) (h_step_hyp_36928 (hc i)) (hc i).2.2.2.2 (h_integrable_hyp_114 i)).mono (fun o o' h => congrFun h i)
  have hNB : ConvexMeasureConeNs14 (E.artinGaloisDef_332 c (fun _ => E.top) W) := AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_2154 E.w _ fun i _ =>
    E.ℛ.coreArithmeticDef_824 (W i) (h_step_hyp_36928 (hc i)) (hc i).2.2.2.2 (h_integrable_hyp_114 i)
  have h_step_hyp_24278 : ∀ i o o', (∀ l, D l o = D l o') → (∀ l, H l o = H l o') → D'' i o = D'' i o' := by
    intro i o o' h1 h2
    have hres : ∀ l, E.tensor_liouville_le_lem_2 r (D l) o = E.tensor_liouville_le_lem_2 r (D l) o' := fun l => by
      funext j
      rw [ArtinGaloisNs2036.artin_galois_eq_lem_202, ArtinGaloisNs2036.artin_galois_eq_lem_202, h1 l]
    show matrixDef_102 E G r D H i o = matrixDef_102 E G r D H i o'
    funext j
    simp only [matrixDef_102, SchemesCurvesNs564.matrixDef_884, hres, h2 i]
  have h_step_hyp_59638 : PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 PolynomialRingsNs280 AbelianHeightsNs252) (E.artinGaloisDef_332 c (fun _ => E.top) D'') :=
    AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_1974 E.w _ fun i _ =>
      (E.ℛ.fix (D'' i) (h_step_hyp_36928 (hc i)) (hc i).2.2.2.2 (h_step_hyp_43994 i)).mono (fun o o' h =>
        h_step_hyp_24278 i o o' (fun l => congrArg (fun p => p.1 l) h) (fun l => congrArg (fun p => p.2 l) h))
  have h_step_hyp_9868 : ConvexMeasureConeNs14 (E.artinGaloisDef_332 c (fun _ => E.top) D'') :=
    AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_2154 E.w _ fun i _ =>
      E.ℛ.coreArithmeticDef_824 (D'' i) (h_step_hyp_36928 (hc i)) (hc i).2.2.2.2 (h_step_hyp_43994 i)
  have h_step_hyp_35754 : PlacedTensorLiouville.MatrixLinearNs370.Loc IsArtinGaloisMemPred14 := h_step_hyp_21332.1
  have h_step_hyp_16914 : AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs (IsMvpolyPolyIdealEqZeroPred12 E.w.W IsArtinGaloisMemPred14) := AnalyticZeroFree.Field.Quantitative.core_arithmetic_eq_lem_18084 h_step_hyp_35754
  obtain ⟨u', hu', ho', h_step_hyp_48030, h_step_hyp_12416⟩ := ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_19906 (h := E.w.toConvexMeasureReductionNs) h_step_hyp_40784 (1 : ℝ≥0)
  obtain ⟨u'', hu'', h_le_hyp_5374, h_step_hyp_49494, h_step_hyp_14592⟩ := ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_19906 (h := E.w.toConvexMeasureReductionNs) h_step_hyp_39754 (1 : ℝ≥0)
  simp only [one_smul] at ho' h_step_hyp_48030 h_step_hyp_12416 h_le_hyp_5374 h_step_hyp_14592
  have hKA : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W IsArtinGaloisMemPred14) u' (E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 X' ⊞₂ E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D) :=
    ho'.convex_measure_eq_lem_6714 (h_step_hyp_48030 _ h_step_hyp_17556) (h_step_hyp_12416 _ h_le_hyp_12420 h_step_hyp_49276)
  have h_step_hyp_124 : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W IsArtinGaloisMemPred14) u' (E.artinGaloisDef_332 c (fun _ => E.top) D'') := h_step_hyp_12416 _ h_step_hyp_9868 h_step_hyp_59638
  have h_step_hyp_46810 : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W IsArtinGaloisMemPred14) u'' (E.artinGaloisDef_332 c (fun _ => E.top) W) := h_step_hyp_14592 _ hNB h_step_hyp_38618
  have hν : (Fintype.card ι : ℝ) ≤ E.sc.T :=
    hι.trans ((pow_le_pow_right₀ val_fld_588 (by omega : κ ≤ c₁ + c₂ + k + κ + 20)).trans hE.2.1)
  have h_coeff_eq_hyp_48 := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_prop_of_card_lem_66 E.ℛ (a := c) (X := D'') (X' := W) (Z := IsArtinGaloisMemPred14) hν (by omega)
    (fun i => h_step_hyp_36928 (hc i)) (fun i => (hc i).2.2.2.2) (fun i => (hc i).2.2.2.2) hUc h_integrable_hyp_114
    (by rw [PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.H h_step_hyp_21332]; exact h_mem_hyp_2262) (fun _ => 1) (fun _ => Or.inl rfl)
    (fun i z => ∑ l, (G i l : 𝓞 L) * core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z l)) hiv
  have h_step_hyp_146 := ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_le_lem_1712 E.S h_step_hyp_16914 hu' hu'' ho' h_le_hyp_5374 hKA h_step_hyp_124 h_step_hyp_46810 h_coeff_eq_hyp_48
  have hnA : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 X') ≤ E.Z ^ (κ + 1) := hN E (hE.mono (by omega)) m a mvpoly_poly_tot_deg_eq_lem_10 X' hι ha h_step_hyp_55848
  have hnS : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D) ≤ E.Z ^ (κ + 1) :=
    hN E (hE.mono (by omega)) m (fun _ => s) h_step_hyp_62858 D hι hs h_le_hyp_12454
  have hnα : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 X' ⊞₂ E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D) ≤ 2 * E.Z ^ (κ + 1) :=
    (ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.combinatorics_graph_le_lem_520 _ _).trans (by linarith)
  have he := ArtinGaloisNs2036.artin_galois_le_lem_1034 E (j := k + κ + 3) (by omega) hZT
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.polynomial_rings_lt_lem_40.le (by positivity)
  have hm : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 X' ⊞₂ E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D) * (E.sc.e * E.sc.T ^ 2) ≤
      2 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ := mul_le_mul hnα he he0 (by positivity)
  have hfin : 2 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hB : 0 < E.Z ^ k := pow_pos h_diff_hyp k
    have heq : 2 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ = 2 / E.Z ^ 2 * (E.Z ^ k)⁻¹ := by
      rw [show k + κ + 3 = (κ + 1) + k + 2 by ring, pow_add, pow_add]
      have hA : E.Z ^ (κ + 1) ≠ 0 := pow_ne_zero _ h_diff_hyp.ne'
      have hB' : E.Z ^ k ≠ 0 := hB.ne'
      have hC : E.Z ^ 2 ≠ 0 := pow_ne_zero _ h_diff_hyp.ne'
      field_simp
      ring
    rw [heq]
    have h2 : 2 / E.Z ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [E.prop_fld_1142]
    calc 2 / E.Z ^ 2 * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hB.le)
      _ = (E.Z ^ k)⁻¹ := one_mul _
  linarith [h_step_hyp_146, hm.trans hfin]

end ArtinGaloisNs2074

end ArtinDedekindLSeries.SchemesCurvesNs564

end
