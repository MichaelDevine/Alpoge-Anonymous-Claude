module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmetic2646
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2436
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart19
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1354
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLe618

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_le_lem_1548 (hH : IsExpGaloisExistsPred L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.ConvexMeasureNs1540 N), (∀ α, K.SchemesCurvesNs40 (N α)) →
    ∀ CoreArithmeticNs428 : ∀ α, towerBound → convexMeasureDef_696 w.D (N α), MatrixLinearNs1134 (fun o α => CoreArithmeticNs428 α o) →
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      ∑ α, (t α : ℝ) * (IsPrimeSumIntegralNeZeroPred 1 (IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p)) - sc.T ^ (-4 : ℤ)) ≤
        tensorLiouvilleDef_126 (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428)) (coreArithmeticDef_1216 (w.A.res p.1.P) (fun α => artinGaloisDef_854 p (CoreArithmeticNs428 α)) t) := by
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs402.artin_galois_prop_lem_492 hH
  refine ⟨c₁, fun c hc cF w sc g val_fld_3224 σ p κ _ _ K N _ hN h_step_hyp_57970 CoreArithmeticNs428 hU t _ => ?_⟩
  have key := h₁ c hc cF w sc g val_fld_3224 σ p κ K N hN h_step_hyp_57970 CoreArithmeticNs428 hU
  calc ∑ α, (t α : ℝ) * (IsPrimeSumIntegralNeZeroPred 1 (IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p)) - sc.T ^ (-4 : ℤ))
      ≤ ∑ α, (t α : ℝ) * tensorLiouvilleDef_126 (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428)) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (artinGaloisDef_854 p (CoreArithmeticNs428 α))) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (key α) (t α).coe_nonneg
    _ = ∑ α, tensorLiouvilleDef_126 (t α • IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (artinGaloisDef_854 p (CoreArithmeticNs428 α))) (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428)) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_500]
    _ ≤ tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun α => t α • IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (artinGaloisDef_854 p (CoreArithmeticNs428 α)))
          (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428)) :=
        AnalyticZeroFree.Cone.ConvexMeasureNs1982.sum_le_lem_618 _ _ _
    _ = tensorLiouvilleDef_126 (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428)) (coreArithmeticDef_1216 (w.A.res p.1.P) (fun α => artinGaloisDef_854 p (CoreArithmeticNs428 α)) t) := by
        rw [convex_measure_eq_lem_500]; rfl

theorem artin_galois_le_lem_3724 (hH : IsExpGaloisExistsPred L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.ConvexMeasureNs1540 N), (∀ α, K.SchemesCurvesNs40 (N α)) →
    ∀ (CoreArithmeticNs428 : ∀ α, towerBound → convexMeasureDef_696 w.D (N α)) (h_step_hyp_33622 : ℕ) [NeZero h_step_hyp_33622] (X : towerBound → convexMeasureDef_696 w.D (N α₀))
      (Y : towerBound → convexMeasureDef_696 w.D h_step_hyp_33622), K.SchemesCurvesNs40 h_step_hyp_33622 → h_step_hyp_33622 * K.Γ ≤ N α₀ →
      MatrixLinearNs1134 (fun o => ((fun α : {α // α ≠ α₀} => CoreArithmeticNs428 α o), X o, Y o)) →
    ∀ u : 𝓞 L, p.1.ι u ≠ 0 → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
      CoreArithmeticNs428 α₀ = w.zmodDef_188 1 X (fun o => u * w.artinGaloisDef_1058 1 Y o) →
      tensorLiouvilleDef_126 (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428)) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) X) ≤ 6 * (4 * sc.T ^ (-9 : ℤ)) * √sc.T := by
  obtain ⟨c₁, hR⟩ := artin_galois_eq_lem_10540 hH
  obtain ⟨c₃, IsConvexMeasureExistsPred82⟩ := ArtinGaloisNs402.artin_galois_le_lem_2958 hH
  refine ⟨max c₁ c₃, fun c hc cF w sc g val_fld_3224 σ p κ _ _ K α₀ N _ hN h_step_hyp_57970 CoreArithmeticNs428 h_step_hyp_33622 _ X Y h_log_hyp_246 _ hU u hu _ h_coeff_eq_hyp_48 => ?_⟩
  obtain ⟨h_step_hyp_53834, h_step_hyp_26658⟩ := ArtinGaloisNs402.artin_galois_prop_lem_64 K α₀ N h_step_hyp_57970 CoreArithmeticNs428 h_step_hyp_33622 X Y h_log_hyp_246 hU u hu h_coeff_eq_hyp_48
  have hXY : MatrixLinearNs1134 (fun o => (X o, Y o)) := MatrixLinearNs1134.snd hU
  have h_le_hyp_10292 : MatrixLinearNs1134 X := MatrixLinearNs1134.computable_eq_lem_10 hXY
  have h_ne_hyp_92 : MatrixLinearNs1134 (fun o => fun α : {α // α ≠ α₀} => CoreArithmeticNs428 α o) := MatrixLinearNs1134.computable_eq_lem_10 hU
  have h_eq_hyp_3738 : Indep (fun o => fun α : {α // α ≠ α₀} => CoreArithmeticNs428 α o) X :=
    (MatrixLinearNs1134.mvpoly_poly_val_le_lem hU).mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  obtain ⟨L₀, h_step_hyp_43404, -, h_step_hyp_23366, hdist⟩ :=
    hR c (le_of_max_le_left hc) cF w sc g val_fld_3224 σ p κ K α₀ N hN h_step_hyp_57970 CoreArithmeticNs428 h_step_hyp_53834 X h_le_hyp_10292.1 h_step_hyp_26658
  have h0 := IsConvexMeasureExistsPred82 c (le_of_max_le_right hc) cF w sc g val_fld_3224 σ p κ K α₀ N hN h_step_hyp_57970 CoreArithmeticNs428 X h_le_hyp_10292 h_ne_hyp_92 h_eq_hyp_3738 L₀ h_step_hyp_43404 h_step_hyp_23366
  set y := w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428)
  set y' := w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN (Function.update CoreArithmeticNs428 α₀ L₀))
  set F := IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) X
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem F ≤ √sc.T := by
    have h1 : norm_integral_eq_of_measurable_lem F ^ 2 = Real.log (Fintype.card (convexMeasureDef_696 w.D (N α₀))) := by
      rw [convex_measure_eq_lem_5852 h_le_hyp_10292.1, h_le_hyp_10292.H]
    have h2 : Real.log (Fintype.card (convexMeasureDef_696 w.D (N α₀))) ≤ sc.T := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      have hs := (h_step_hyp_57970 α₀).2.2.2
      have : val_fld_3224 ≤ sc.T := by
        rw [K.T_eq]; exact le_self_pow₀ (by linarith [K.prop_fld_1224]) (by norm_num)
      linarith
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 F), h1]
    exact Real.sqrt_le_sqrt h2
  have hsub : tensorLiouvilleDef_126 F y - tensorLiouvilleDef_126 F y' ≤ norm_integral_eq_of_measurable_lem F * dist y y' := convex_measure_le_lem_66 F y y'
  have hd : dist y y' ≤ 6 * (4 * sc.T ^ (-9 : ℤ)) := by rw [dist_comm]; exact hdist
  rw [convex_measure_eq_lem_500 F y, convex_measure_eq_lem_500 F y'] at hsub
  calc tensorLiouvilleDef_126 y F ≤ tensorLiouvilleDef_126 y' F + norm_integral_eq_of_measurable_lem F * dist y y' := by linarith
    _ ≤ 0 + √sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) :=
        add_le_add h0 (mul_le_mul h_step_hyp_16176 hd dist_nonneg         (Real.sqrt_nonneg _))
    _ = 6 * (4 * sc.T ^ (-9 : ℤ)) * √sc.T := by ring

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
