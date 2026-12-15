module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ArtinGalois.ArtinGaloisNs1978ArtinGaloisNe
public import Proofs.ArtinGalois.ArtinGaloisNs184CardLe1228
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.ArtinGalois.ArtinGaloisNs816ArtinGalois2154
public import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1070
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_lem_560 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → ConvexMeasureNs884 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (E.P ^ r))
      (H : ∀ i, towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.ArtinGaloisNs1154 m (b i) (q i)) → (∀ i, E.ArtinGaloisNs1154 m (c i) (q i)) →
      (∀ i, E.SchemesCurvesNs40 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      MatrixLinearNs1134 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 b q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q X)) ≤
        tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun ω (i : ι) => D i ω))) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q X)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs1978.card_le_lem_190 (L := L) κ (2 * k + 2 * κ + 4)
  obtain ⟨c₂, h₂⟩ := ArtinGaloisNs184.card_le_lem_1228 (L := L) κ (k + κ + 2)
  obtain ⟨c₃, h₃⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.card_le_lem_878 (L := L) κ
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE ι _ _ m r b c q _ X D H hι hr hb hc h_step_hyp_57970 htop hU
  have e₁ := h₁ E (hE.mono (le_max_left _ _)) m r b q X D H hι hr hb h_step_hyp_57970 htop hU
  have e₂ := h₂ E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m r b q X D H hι hr hb h_step_hyp_57970 htop hU
  have matrix_eq_zero_lem_168 : MatrixLinearNs1134 (fun ω (i : ι) => X i ω) :=
    (show MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (i : ι) => X i ω) (mvpoly_poly_eq_lem_28 (fun ω (i : ι) => D i ω) (fun ω (i : ι) => H i ω)))
      from hU).computable_eq_lem_10
  have h_step_hyp_38152 : ∀ i, MatrixLinearNs1134 (X i) := fun i => ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := X)).1 matrix_eq_zero_lem_168).1 i
  have e₃ := h₃ E (hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))) m c q X hι hc h_step_hyp_38152
  have h_step_hyp_36928 : ∀ {a : ConvexMeasureNs884 L} {qq : ℕ}, E.ArtinGaloisNs1154 m a qq → ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, hf.2.2.2.1⟩
  haveI := E.w.toExt.artin_galois_eq_lem_1964
  have h_step_hyp_26658 : PlacedTensorLiouville.MatrixLinearNs370.Indep (fun ω (i : ι) => X i ω) (fun ω (i : ι) => D i ω) :=
    (PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.mvpoly_poly_val_le_lem hU).mono (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
      (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _)
  have hfy : PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (fun ω (i : ι) => X i ω) (E.artinGaloisDef_332 b q X) :=
    AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_1974 E.w _ fun i _ =>
      (E.ℛ.fix (X i) (h_step_hyp_36928 (hb i)) (hb i).2.2.2.2 (h_step_hyp_38152 i)).mono (fun o o' h => congrFun h i)
  have hfx : PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (fun ω (i : ι) => X i ω) (E.artinGaloisDef_332 c q X) :=
    AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_1974 E.w _ fun i _ =>
      (E.ℛ.fix (X i) (h_step_hyp_36928 (hc i)) (hc i).2.2.2.2 (h_step_hyp_38152 i)).mono (fun o o' h => congrFun h i)
  have hy0 : tensorLiouvilleDef_126 (E.artinGaloisDef_332 b q X) (IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun ω (i : ι) => D i ω)) = 0 := (convex_measure_eq_zero_lem_106 h_step_hyp_26658 hfy).2
  have hx0 : tensorLiouvilleDef_126 (E.artinGaloisDef_332 c q X) (IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun ω (i : ι) => D i ω)) = 0 := (convex_measure_eq_zero_lem_106 h_step_hyp_26658 hfx).2
  set y := E.artinGaloisDef_332 b q X with h_step_hyp_12596
  set x := E.artinGaloisDef_332 c q X with h_step_hyp_6264
  set F := IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun ω (i : ι) => D i ω) with h_step_hyp_33128
  have h_step_hyp_57098 := ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_826 E.S y F
  have h_step_hyp_56404 := ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_826 E.S F x
  rw [hy0] at h_step_hyp_57098
  rw [convex_measure_eq_lem_500 F x, hx0] at h_step_hyp_56404
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have hZne : E.Z ≠ 0 := h_diff_hyp.ne'
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (E.Z ^ (k + κ + 2))⁻¹ := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have matrix_linear_eq_lem_6442 : (E.Z ^ (2 * k + 2 * κ + 4))⁻¹ = e ^ 2 := by
    rw [he, show 2 * k + 2 * κ + 4 = (k + κ + 2) * 2 by ring, pow_mul, inv_pow]
  rw [matrix_linear_eq_lem_6442] at e₁
  rw [← he] at e₂
  have hd : dist (E.S.zmodZmodDef (y ⊞₂ F)) (E.S.zmodZmodDef y ⊞₂ E.S.zmodZmodDef F) ≤ 2 * e := by
    have h0 : 0 ≤ dist (E.S.zmodZmodDef (y ⊞₂ F)) (E.S.zmodZmodDef y ⊞₂ E.S.zmodZmodDef F) := dist_nonneg
    nlinarith
  have hF0 : 0 ≤ tensorLiouvilleDef_126 (E.S.zmodZmodDef F) (E.S.zmodZmodDef x) := by
    nlinarith [sq_nonneg (dist (E.S.zmodZmodDef (F ⊞₂ x)) (E.S.zmodZmodDef F ⊞₂ E.S.zmodZmodDef x))]
  have h_coeff_eq_hyp_48 : dist (E.S.zmodZmodDef (y ⊞₂ F))
      (E.S.zmodZmodDef (E.artinGaloisDef_332 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ F)) ≤ e :=
    (ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_606 E.S _ _).trans e₂
  have hw : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef x) ≤ E.Z ^ (κ + 1) := by rw [ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544]; exact e₃
  have hw0 : 0 ≤ norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef x) := dist_nonneg
  have core_arithmetic_le_lem_4728 := convex_measure_le_lem_3684 (E.S.zmodZmodDef x) (E.S.zmodZmodDef y) (E.S.zmodZmodDef F)
  have core_arithmetic_le_lem_2850 := (abs_le.1 (abs_le_lem_896 (E.S.zmodZmodDef x) (E.S.zmodZmodDef y ⊞₂ E.S.zmodZmodDef F) (E.S.zmodZmodDef (y ⊞₂ F)))).2
  have core_arithmetic_le_lem_3670 := (abs_le.1 (abs_le_lem_896 (E.S.zmodZmodDef x) (E.S.zmodZmodDef (y ⊞₂ F))
    (E.S.zmodZmodDef (E.artinGaloisDef_332 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ F)))).2
  rw [dist_comm] at core_arithmetic_le_lem_2850
  rw [convex_measure_eq_lem_500 (E.S.zmodZmodDef x), convex_measure_eq_lem_500 (E.S.zmodZmodDef x), convex_measure_eq_lem_500 (E.S.zmodZmodDef x)] at core_arithmetic_le_lem_4728
  rw [convex_measure_eq_lem_500 (E.S.zmodZmodDef x), convex_measure_eq_lem_500 (E.S.zmodZmodDef x)] at core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670
  have hm1 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef x) * dist (E.S.zmodZmodDef (y ⊞₂ F)) (E.S.zmodZmodDef y ⊞₂ E.S.zmodZmodDef F) ≤ E.Z ^ (κ + 1) * (2 * e) :=
    mul_le_mul hw hd dist_nonneg (by positivity)
  have matrix_linear_eq_zero_lem_508 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef x) * dist (E.S.zmodZmodDef (y ⊞₂ F))
      (E.S.zmodZmodDef (E.artinGaloisDef_332 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ F)) ≤
      E.Z ^ (κ + 1) * e := mul_le_mul hw h_coeff_eq_hyp_48 dist_nonneg (by positivity)
  have h_step_hyp_56416 : E.Z ^ (κ + 1) * e = (E.Z ^ (k + 1))⁻¹ := by
    rw [he, show k + κ + 2 = (κ + 1) + (k + 1) by ring, pow_add E.Z (κ + 1) (k + 1)]
    have : E.Z ^ (κ + 1) ≠ 0 := pow_ne_zero _ hZne
    field_simp
  have h_lt_hyp_1880 : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.2 (pow_pos h_diff_hyp k)
  have h_step_hyp_14122 : E.Z⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h3 : 3 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    nlinarith
  nlinarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1070

end

