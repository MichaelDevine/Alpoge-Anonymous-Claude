module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs2142ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs820ConvexMeasureMatrix
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs318AbsMem8
public import Proofs.ArtinGalois.ArtinGaloisNs402ArtinGalois1354
public import Proofs.ArtinGalois.QuantitativeConvexMeasureEqPart7
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs962CombinatoricsGraphIff
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2452
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_lem_922 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : ConvexMeasureNs884 L) (b : ι → ConvexMeasureNs884 L)
      (X : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
      (H : towerBound → convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → towerBound → convexMeasureDef_696 E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.ArtinGaloisNs1154 m s₀ (E.P ^ e) → E.ArtinGaloisNs1154 m s₀ (E.P ^ e * E.Υ ^ 2) → E.ArtinGaloisNs1154 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.ArtinGaloisNs1154 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.ArtinGaloisNs1154 m (b z) (E.P ^ e)) →
      E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s₀ → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (b z)) →
      E.SchemesCurvesNs40 m r (E.P ^ e) → E.SchemesCurvesNs40 m r (E.P ^ e * E.Υ ^ 4) →
      MatrixLinearNs1134 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      |tensorLiouvilleDef_126 (E.S.CoreArithmeticNs2796 X) (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ X ⊞₂
        E.artinGaloisDef_332 b (fun _ => E.P ^ e) T)) - sumDef_566 m s₀| ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨0, k + 2, ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H T _hι _hr core_arithmetic_eq_of_has_deriv_lem_2 _hs h_step_hyp_9470 hf₀ _hf₁ hf₁ hfb _hr₀ h_step_hyp_16810 h_step_hyp_33964 h_step_hyp_47834 h_step_hyp_47120 hU
  classical
  have polynomial_rings_le_lem_644 := ArtinGaloisNs2142.artin_galois_eq_lem_7572 E r e X Y H T core_arithmetic_eq_of_has_deriv_lem_2 hU
  set W := E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X with hW
  set A₁ := E.ℛ.matrix_linear_exists_lem_470 s₁ _ W with hA₁
  set A₀ := E.ℛ.matrix_linear_exists_lem_470 s₀ _ X with hA₀
  set A₂ := E.artinGaloisDef_332 b (fun _ => E.P ^ e) T with hA₂
  set F := IsMvpolyPolyIdealEqZeroPred12 E.w.W X with hF
  have h_le_hyp_10292 : MatrixLinearNs1134 X := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 polynomial_rings_le_lem_644
  have hVU := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7358 polynomial_rings_le_lem_644
  have hWU : MatrixLinearNs1134 W := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun ω z => T z ω) hVU
  have hTU : MatrixLinearNs1134 (fun ω z => T z ω) := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := W) hVU
  have hTi : ∀ z, MatrixLinearNs1134 (T z) := fun z => ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := T)).1 hTU).1 z
  have h_step_hyp_36928 : ∀ {a : ConvexMeasureNs884 L} {qq : ℕ}, E.ArtinGaloisNs1154 m a qq → ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, hf.2.2.2.1⟩
  have h_step_hyp_27854 : PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 X A₀ := E.ℛ.fix X (h_step_hyp_36928 hf₀) hf₀.2.2.2.2 h_le_hyp_10292
  have hN₀ : ConvexMeasureConeNs14 A₀ := E.ℛ.coreArithmeticDef_824 X (h_step_hyp_36928 hf₀) hf₀.2.2.2.2 h_le_hyp_10292
  have h_step_hyp_26996 : PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (fun ω => (W ω, fun z => T z ω)) A₁ :=
    (E.ℛ.fix W (h_step_hyp_36928 hf₁) hf₁.2.2.2.2 hWU).mono (fun o o' h => congrArg Prod.fst h)
  have hN₁ : ConvexMeasureConeNs14 A₁ := E.ℛ.coreArithmeticDef_824 W (h_step_hyp_36928 hf₁) hf₁.2.2.2.2 hWU
  have h_step_hyp_4214 : PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (fun ω => (W ω, fun z => T z ω)) A₂ :=
    AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs402.artin_galois_eq_lem_2052 E.w _ fun i _ =>
      (E.ℛ.fix (T i) (h_step_hyp_36928 (hfb i)) (hfb i).2.2.2.2 (hTi i)).mono
        (fun o o' h => congrFun (congrArg Prod.snd h) i)
  have hN₂ : ConvexMeasureConeNs14 A₂ := AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs402.artin_galois_prop_lem_1354 E.w _ fun i _ =>
    E.ℛ.coreArithmeticDef_824 (T i) (h_step_hyp_36928 (hfb i)) (hfb i).2.2.2.2 (hTi i)
  have h_step_hyp_7986 : PlacedTensorLiouville.MatrixLinearNs370.Loc X := h_le_hyp_10292.1
  have h_step_hyp_12098 : PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 X F := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_6708 h_step_hyp_7986
  have h_step_hyp_16914 : AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs F := AnalyticZeroFree.Field.Quantitative.core_arithmetic_eq_lem_18084 h_step_hyp_7986
  have h_eq_hyp_7876 : ConvexMeasureConeNs14 F := h_step_hyp_16914.coreArithmeticDef_824
  obtain ⟨u₁, hu₁, ho₁, h_step_hyp_880, h_mem_hyp_1920⟩ := ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_19906 (h := E.w.toConvexMeasureReductionNs) polynomial_rings_le_lem_644 (1 : ℝ≥0)
  simp only [one_smul] at ho₁ h_step_hyp_880 h_mem_hyp_1920
  have hK₀ : FilteredRingGrading.WittSubspacePointsNs4 F u₁ A₀ := h_step_hyp_880 A₀ h_step_hyp_27854
  have hK₁ : FilteredRingGrading.WittSubspacePointsNs4 F u₁ A₁ := h_mem_hyp_1920 A₁ hN₁ h_step_hyp_26996
  have hK₂ : FilteredRingGrading.WittSubspacePointsNs4 F u₁ A₂ := h_mem_hyp_1920 A₂ hN₂ h_step_hyp_4214
  have h_step_hyp_18498 : FilteredRingGrading.WittSubspacePointsNs4 F u₁ (A₁ ⊞₂ A₀) := ho₁.convex_measure_eq_lem_6714 hK₁ hK₀
  have h_step_hyp_7152 : FilteredRingGrading.WittSubspacePointsNs4 F u₁ (A₁ ⊞₂ A₀ ⊞₂ A₂) := ho₁.convex_measure_eq_lem_6714 h_step_hyp_18498 hK₂
  have R := ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_eq_lem_10246 E.S h_step_hyp_16914 hu₁ ho₁ h_step_hyp_7152
  have h_step_hyp_26658 := (PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.mvpoly_poly_val_le_lem polynomial_rings_le_lem_644).symm
  have hz : ∀ {y : E.w.W.M.F}, PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (fun ω => (W ω, fun z => T z ω)) y → ConvexMeasureConeNs14 y → tensorLiouvilleDef_126 y F = 0 := by
    intro y hy h_le_hyp_5110
    have h2 := AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs318.artin_galois_eq_lem_8884 E.w.toConvexMeasureReductionNs h_step_hyp_26658 (a := y) (a' := 0) (b := 0) (b' := F)
      ⟨hy, h_le_hyp_5110⟩ (AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs318.abs_mem_lem_8 E.w.toConvexMeasureReductionNs _) (AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs318.abs_mem_lem_8 E.w.toConvexMeasureReductionNs X)
      ⟨h_step_hyp_12098, h_eq_hyp_7876⟩
    simpa using h2
  have key : tensorLiouvilleDef_126 (E.S.CoreArithmeticNs2796 X) (E.S.zmodZmodDef (A₁ ⊞₂ A₀ ⊞₂ A₂)) = tensorLiouvilleDef_126 A₀ F := by
    change tensorLiouvilleDef_126 (E.S.zmodZmodDef F) (E.S.zmodZmodDef (A₁ ⊞₂ A₀ ⊞₂ A₂)) = _
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (E.S.zmodZmodDef F), R.2.1, CoreArithmeticNs3666.convex_measure_eq_lem_500 _ F, ho₁.convex_measure_eq_lem_5946 h_step_hyp_18498 hK₂,
      ho₁.convex_measure_eq_lem_5946 hK₁ hK₀, CoreArithmeticNs3666.convex_measure_eq_lem_500 F A₁, hz h_step_hyp_26996 hN₁, CoreArithmeticNs3666.convex_measure_eq_lem_500 F A₂, hz h_step_hyp_4214 hN₂,
      CoreArithmeticNs3666.convex_measure_eq_lem_500 F A₀]
    ring
  have hm := ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs820.abs_le_lem_1800 E.ℛ (by have := hE.1; omega)
    (by have := hE.1; omega) (h_step_hyp_36928 hf₀) hf₀.2.2.2.2 h_le_hyp_10292
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ val_fld_588 (by omega : k + 2 ≠ 0)) hE.2.1
  have h_lt_hyp_1728 : 0 < E.sc.T := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : E.sc.T ^ (k + 2) ≤ E.sc.T ^ E.matrixDef_284 := pow_le_pow_right₀ val_fld_5822 hE.1
  have hbound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right E.exp_eventually_lem_18.1.1.1 (by positivity)
      _ ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) deriv_coeff_nat_deg_le_lem_6) (by positivity)
      _ = (E.sc.T ^ k)⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) hZT k)
  rw [key]
  exact le_trans hm hbound

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2452

end
