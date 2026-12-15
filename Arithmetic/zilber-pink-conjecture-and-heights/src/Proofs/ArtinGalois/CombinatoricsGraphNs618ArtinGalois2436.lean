module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmetic2646
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart3
public import Proofs.CoreArithmetic.ArtinGaloisNs3154CoreArithmetic388
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLtPart6
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart47
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart41
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart13
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardExists86
public import Proofs.ArtinGalois.CombinatoricsGraphNs618IntegralEq210
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs402
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs604

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_2436 {Γ Δ : Type} {B : WittSubspaceNs122} {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : B.IsConvexMeasureLePred66 Z) (h' : IsConvexMeasureEqPred184 Z' Z) :
    B.IsConvexMeasureLePred66 Z' :=
  ⟨h.1.convex_measure_eq_lem_7476 h', fun a b hab => h' a b (h.2 hab)⟩

theorem artin_galois_eq_lem_7916 {Γ Δ : Type} (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 Z' Z) (mvpoly_poly_eq_lem_28 Z Z') := fun a b h => by
  have h1 : Z a = Z b := congrArg Prod.fst h
  have h2 : Z' a = Z' b := congrArg Prod.snd h
  simp only [mvpoly_poly_eq_lem_28, h1, h2]

theorem artin_galois_prop_lem_492 (hH : IsExpGaloisExistsPred L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.ConvexMeasureNs1540 N), (∀ α, K.SchemesCurvesNs40 (N α)) →
    ∀ CoreArithmeticNs428 : ∀ α, towerBound → convexMeasureDef_696 w.D (N α), MatrixLinearNs1134 (fun o α => CoreArithmeticNs428 α o) → ∀ α : κ,
      IsPrimeSumIntegralNeZeroPred 1 (IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p)) - sc.T ^ (-4 : ℤ) ≤
        tensorLiouvilleDef_126 (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428)) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (artinGaloisDef_854 p (CoreArithmeticNs428 α))) := by
  obtain ⟨c₀, hc₀⟩ := artin_galois_eq_lem_10540 hH
  refine ⟨max c₀ 1, fun c hc cF w sc g val_fld_3224 σ p κ _ _ K N _ hN h_step_hyp_57970 CoreArithmeticNs428 hL α => ?_⟩
  classical
  haveI : w.W.IsDense := w.toConvexMeasureReductionNs.artin_galois_eq_lem_1964
  obtain ⟨_, _, _, _, _, hΓ, -⟩ := ArtinGaloisNs3154.card_le_lem_134 K (le_trans (le_max_right _ _) hc) (h_step_hyp_57970 α)
    (by linarith [sc.log_le_lem_1206.1])
  obtain ⟨h_det_hyp_82, hOu, h_step_hyp_8800⟩ := convex_measure_iff_lem_102.mp (ArtinGaloisNs3154.convex_measure_eq_lem_2132 α hL)
  obtain ⟨m, R, h_step_hyp_18228, h_le_hyp_1800, det_exists_lem_30, hm⟩ := card_exists_lem_86 K hΓ (h_step_hyp_57970 α) h_det_hyp_82
  have h_eq_hyp_7576 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (artinGaloisDef_854 p (CoreArithmeticNs428 α)) R) (CoreArithmeticNs428 α) := fun a b h => by
    have h' : Setoid.ker (CoreArithmeticNs428 α) a b := h
    rw [← det_exists_lem_30] at h'
    exact h'
  have h_step_hyp_42726 : IsConvexMeasureEqPred184 (artinGaloisDef_854 p (CoreArithmeticNs428 α)) (CoreArithmeticNs428 α) := fun a b h => congrArg Prod.fst (h_eq_hyp_7576 a b h)
  have h_le_hyp_5738 : IsConvexMeasureEqPred184 R (CoreArithmeticNs428 α) := fun a b h => congrArg Prod.snd (h_eq_hyp_7576 a b h)
  have h_eq_hyp_4406 : Indep (mvpoly_poly_eq_lem_28 (artinGaloisDef_854 p (CoreArithmeticNs428 α)) R) (fun o (β : {β // β ≠ α}) => CoreArithmeticNs428 β o) :=
    h_step_hyp_8800.mono h_eq_hyp_7576 (fun _ _ h => h)
  have h2 := (Indep.convex_measure_eq_lem_18 (h_eq_hyp_4406.symm.mono (fun _ _ h => h) (artin_galois_eq_lem_7916 _ _)) h_le_hyp_1800.symm).1
  have h_step_hyp_36184 : Indep (artinGaloisDef_854 p (CoreArithmeticNs428 α)) (fun o => (R o, fun β : {β // β ≠ α} => CoreArithmeticNs428 β o)) :=
    h2.symm.mono (fun _ _ h => h) (artin_galois_eq_lem_7916 _ _)
  obtain ⟨L₀, h_step_hyp_34388, h_step_hyp_9360, h_step_hyp_7578, hdist⟩ :=
    hc₀ c (le_trans (le_max_left _ _) hc) cF w sc g val_fld_3224 σ p κ K α N hN h_step_hyp_57970 CoreArithmeticNs428 hL R h_step_hyp_18228.1 h_step_hyp_36184
  have h_step_hyp_18912 : Indep R (fun o (β : {β // β ≠ α}) => CoreArithmeticNs428 β o) := h_step_hyp_8800.mono h_le_hyp_5738 (fun _ _ h => h)
  have h_le_hyp_668 := (Indep.convex_measure_eq_lem_18 h_step_hyp_7578 h_step_hyp_18912).2
  obtain ⟨IsMvpolyPolyExistsPred142, h_step_hyp_41856, h_step_hyp_4848⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 h_step_hyp_18228 h_le_hyp_668
  have h_step_hyp_58790 : Indep L₀ (fun o (β : {β // β ≠ α}) => CoreArithmeticNs428 β o) :=
    h_step_hyp_7578.mono (fun _ _ h => h) (fun a b h => congrArg Prod.snd h)
  have hU' : MatrixLinearNs1134 (fun o β => Function.update CoreArithmeticNs428 α L₀ β o) :=
    ArtinGaloisNs3154.matrix_linear_eq_lem_8256 CoreArithmeticNs428 α (convex_measure_iff_lem_102.mpr ⟨h_step_hyp_34388, hOu, h_step_hyp_58790⟩)
  have h_step_hyp_20590 : IsMvpolyPolyExistsPred142.IsConvexMeasureLePred66 (fun o β => Function.update CoreArithmeticNs428 α L₀ β o) := artin_galois_prop_lem_2436 h_step_hyp_4848 (fun a b h => by
    have h1 : L₀ a = L₀ b := congrArg Prod.fst h
    have h2 : ∀ β (hβ : β ≠ α), CoreArithmeticNs428 β a = CoreArithmeticNs428 β b := fun β hβ => congrFun (congrArg Prod.snd h) ⟨β, hβ⟩
    funext β
    by_cases hβ : β = α
    · subst hβ
      simp only [Function.update_self]
      exact h1
    · simp only [Function.update_of_ne hβ]
      exact h2 β hβ)
  obtain ⟨h_step_hyp_43184, h_eq_hyp_7928⟩ := artin_galois_eq_lem_8152 K N hN (Function.update CoreArithmeticNs428 α L₀) hU' IsMvpolyPolyExistsPred142 h_step_hyp_20590
  obtain ⟨MatrixLinearStruct158, h_step_hyp_21216, h_step_hyp_7128⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 h_det_hyp_82 h_step_hyp_8800
  have h_step_hyp_53470 := artin_galois_prop_lem_1876 K N hN CoreArithmeticNs428 hL α MatrixLinearStruct158 h_step_hyp_21216 h_step_hyp_7128
  have h_norm_le_hyp_128 : IsMvpolyPolyExistsPred142.top w.W = IsMvpolyPolyIdealEqZeroPred12 w.W R := by unfold WittSubspaceNs122.top IsMvpolyPolyIdealEqZeroPred12; rw [h_step_hyp_41856]
  have h_step_hyp_16722 : MatrixLinearStruct158.top w.W = IsMvpolyPolyIdealEqZeroPred12 w.W (CoreArithmeticNs428 α) := by unfold WittSubspaceNs122.top IsMvpolyPolyIdealEqZeroPred12; rw [h_step_hyp_21216]
  have h_step_hyp_3880 : Loc (artinGaloisDef_854 p (CoreArithmeticNs428 α)) := h_det_hyp_82.1.convex_measure_eq_lem_7476 h_step_hyp_42726
  have h_step_hyp_13948 : IsMvpolyPolyIdealEqZeroPred12 w.W (CoreArithmeticNs428 α) = IsMvpolyPolyIdealEqZeroPred12 w.W (artinGaloisDef_854 p (CoreArithmeticNs428 α)) ⊞₂ IsMvpolyPolyExistsPred142.top w.W := by
    rw [h_norm_le_hyp_128, ← (convex_measure_eq_zero_lem_1022 (W := w.W) h_le_hyp_1800).1]
    unfold IsMvpolyPolyIdealEqZeroPred12
    rw [det_exists_lem_30]
  have h_step_hyp_4904 : IsConvexMeasureEqPred184 (artinGaloisDef_854 p (CoreArithmeticNs428 α)) (fun o => (L₀ o, fun β : {β // β ≠ α} => CoreArithmeticNs428 β o)) := by
    rw [← h_step_hyp_9360]
    intro a b h
    have h1 : L₀ a = L₀ b := congrArg Prod.fst h
    simp only [artinGaloisDef_854, CombinatoricsGraphNs232.artinGaloisDef_1058, h1]
  have h_step_hyp_15534 : IsMvpolyPolyExistsPred142.IsConvexMeasureLePred66 (artinGaloisDef_854 p (CoreArithmeticNs428 α)) := artin_galois_prop_lem_2436 h_step_hyp_4848 h_step_hyp_4904
  have h_le_hyp_464 : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyExistsPred142.top w.W) (IsMvpolyPolyExistsPred142.mvpoly_poly_eq_lem_14 w.W) (IsMvpolyPolyIdealEqZeroPred12 w.W (artinGaloisDef_854 p (CoreArithmeticNs428 α))) :=
    (convex_measure_eq_lem_5446 w.toConvexMeasureReductionNs IsMvpolyPolyExistsPred142 (CoreArithmeticNs3832.coreArithmeticDef_824 (core_arithmetic_eq_lem_18084 h_step_hyp_3880)) (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (convex_measure_eq_lem_6708 h_step_hyp_3880) h_step_hyp_15534)).1
  have h_le_hyp_14672 : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyExistsPred142.top w.W) (IsMvpolyPolyExistsPred142.mvpoly_poly_eq_lem_14 w.W) (IsMvpolyPolyExistsPred142.top w.W) := by
    have hon := ConvexMeasureNs878.convex_measure_eq_lem_4428 (W := w.W) h_step_hyp_41856 (convex_measure_eq_lem_6708 h_step_hyp_18228.1)
    rw [← h_norm_le_hyp_128] at hon
    exact artin_galois_eq_lem_4182 w.toConvexMeasureReductionNs IsMvpolyPolyExistsPred142 hon
  have h_step_hyp_880 : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyExistsPred142.top w.W) (IsMvpolyPolyExistsPred142.mvpoly_poly_eq_lem_14 w.W) (IsMvpolyPolyIdealEqZeroPred12 w.W (CoreArithmeticNs428 α)) := by
    rw [h_step_hyp_13948]
    exact artin_galois_prop_lem_1184 w.toConvexMeasureReductionNs IsMvpolyPolyExistsPred142 h_le_hyp_464 h_le_hyp_14672
  have h_eq_hyp_3362 := artin_galois_eq_lem_10388 w.toConvexMeasureReductionNs IsMvpolyPolyExistsPred142
  have h_step_hyp_41612 : IsMvpolyPolyIdealEqZeroPred12 w.W (CoreArithmeticNs428 α) ⊞₂ IsMvpolyPolyExistsPred142.mvpoly_poly_eq_lem_14 w.W = IsMvpolyPolyIdealEqZeroPred12 w.W (artinGaloisDef_854 p (CoreArithmeticNs428 α)) := by
    rw [h_step_hyp_13948]
    exact h_eq_hyp_3362.convex_measure_eq_lem_4070 h_le_hyp_464
  have hrR : FilteredRingGrading.ConvexMeasureShiftNs (w.primeDef_126 p (IsMvpolyPolyExistsPred142.mvpoly_poly_eq_lem_14 w.W)) (w.primeDef_126 p (IsMvpolyPolyExistsPred142.top w.W)) := by
    have h := artin_galois_prop_lem_448 w.toConvexMeasureReductionNs p IsMvpolyPolyExistsPred142 1
    simp only [one_smul] at h
    exact h.symm
  have h_step_hyp_25132 : CoreArithmeticNs3832 w.toConvexMeasureReductionNs (IsMvpolyPolyExistsPred142.mvpoly_poly_eq_lem_14 w.W) := core_arithmetic_eq_lem_6630 IsMvpolyPolyExistsPred142
  have h_step_hyp_3856 : CoreArithmeticNs3832 w.toConvexMeasureReductionNs (IsMvpolyPolyExistsPred142.top w.W) := by rw [h_norm_le_hyp_128]; exact core_arithmetic_eq_lem_18084 h_step_hyp_18228.1
  have h_step_hyp_59032 : IsMvpolyPolyExistsPred142.mvpoly_poly_eq_lem_14 w.W ⊞₂ IsMvpolyPolyExistsPred142.top w.W = 0 := ConvexMeasureNs878.convex_measure_eq_zero_lem_12 IsMvpolyPolyExistsPred142
  obtain ⟨-, -, h_step_hyp_49262⟩ := artin_galois_eq_lem_10246 w.toConvexMeasureReductionNs p h_step_hyp_25132 h_step_hyp_3856 h_eq_hyp_3362.symm h_step_hyp_59032 h_step_hyp_880.symm hrR
  have h_step_hyp_62090 : IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (artinGaloisDef_854 p (CoreArithmeticNs428 α)) =
      w.primeDef_126 p (IsMvpolyPolyIdealEqZeroPred12 w.W (CoreArithmeticNs428 α)) ⊞₂ w.primeDef_126 p (IsMvpolyPolyExistsPred142.mvpoly_poly_eq_lem_14 w.W) := by
    rw [← convex_measure_eq_lem_3152 w.toConvexMeasureReductionNs p h_step_hyp_3880, ← h_step_hyp_41612, h_step_hyp_49262]
  have h_mem_hyp_3320 : MatrixLinearStruct158.top w.W ⊞₂ MatrixLinearStruct158.mvpoly_poly_eq_lem_14 w.W = 0 := by rw [convex_measure_eq_lem_5090]; exact ConvexMeasureNs878.convex_measure_eq_zero_lem_12 MatrixLinearStruct158
  have h_step_hyp_12736 : CoreArithmeticNs3832 w.toConvexMeasureReductionNs (MatrixLinearStruct158.top w.W) := by rw [h_step_hyp_16722]; exact core_arithmetic_eq_lem_18084 h_det_hyp_82.1
  have h_finrank_lt_hyp_32 : FilteredRingGrading.ConvexMeasureShiftNs (w.primeDef_126 p (MatrixLinearStruct158.top w.W)) (w.primeDef_126 p (MatrixLinearStruct158.mvpoly_poly_eq_lem_14 w.W)) := by
    have h := artin_galois_prop_lem_448 w.toConvexMeasureReductionNs p MatrixLinearStruct158 1
    simp only [one_smul] at h
    exact h
  obtain ⟨-, h_step_hyp_17746, -⟩ := artin_galois_eq_lem_10246 w.toConvexMeasureReductionNs p h_step_hyp_12736 (core_arithmetic_eq_lem_6630 MatrixLinearStruct158) (artin_galois_eq_lem_10388 w.toConvexMeasureReductionNs MatrixLinearStruct158) h_mem_hyp_3320 h_step_hyp_53470 h_finrank_lt_hyp_32
  have val_fld_5822 : IsPrimeSumIntegralNeZeroPred 1 (IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p)) - (sc.T ^ 5)⁻¹ ≤
      tensorLiouvilleDef_126 (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428)) (w.primeDef_126 p (IsMvpolyPolyIdealEqZeroPred12 w.W (CoreArithmeticNs428 α))) := by
    rw [← h_step_hyp_16722, h_step_hyp_17746, h_step_hyp_16722]
    exact artin_galois_le_lem_3744 K N hN CoreArithmeticNs428 hL α
  obtain ⟨-, h_step_hyp_49200, -⟩ := artin_galois_eq_lem_10246 w.toConvexMeasureReductionNs p h_step_hyp_25132 h_step_hyp_3856 h_eq_hyp_3362.symm h_step_hyp_59032 h_step_hyp_43184.symm hrR
  have h_step_hyp_32976 : tensorLiouvilleDef_126 (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN (Function.update CoreArithmeticNs428 α L₀))) (w.primeDef_126 p (IsMvpolyPolyExistsPred142.mvpoly_poly_eq_lem_14 w.W)) = 0 := by
    rw [h_step_hyp_49200, convex_measure_eq_lem_500]
    exact h_eq_hyp_7928
  have h_le_hyp_13692 : 100 ≤ sc.T := by
    rw [K.T_eq]
    exact le_trans K.prop_fld_1224 (le_self_pow₀ (by linarith [K.prop_fld_1224]) (by norm_num))
  have h_le_hyp_8404 : val_fld_3224 ≤ sc.T := by
    rw [K.T_eq]
    exact le_self_pow₀ (by linarith [K.prop_fld_1224]) (by norm_num)
  have h_log_le_hyp_546 : Real.log m ≤ sc.T := by
    have hN1 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (N α))
    have hd : (Fintype.card w.D : ℝ) * Real.log (N α) ≤ val_fld_3224 := (h_step_hyp_57970 α).2.2.2
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp only [Nat.cast_zero, Real.log_zero]
      linarith
    · have h1 : Real.log m ≤ Real.log ((N α : ℝ) ^ Fintype.card w.D) :=
        Real.log_le_log (by exact_mod_cast hpos) hm
      rw [Real.log_pow] at h1
      linarith
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (w.primeDef_126 p (IsMvpolyPolyExistsPred142.mvpoly_poly_eq_lem_14 w.W)) ≤ sc.T := by
    rw [artin_galois_eq_lem_5518 w.toConvexMeasureReductionNs p IsMvpolyPolyExistsPred142, (convex_measure_eq_lem_916 (WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := w.A.res p.1.P) IsMvpolyPolyExistsPred142)).1]
    have htop : IsMvpolyPolyExistsPred142.top (w.A.res p.1.P) = IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) R := by unfold WittSubspaceNs122.top IsMvpolyPolyIdealEqZeroPred12; rw [h_step_hyp_41856]
    have hsq : norm_integral_eq_of_measurable_lem (IsMvpolyPolyExistsPred142.top (w.A.res p.1.P)) ^ 2 ≤ sc.T := by
      rw [htop, convex_measure_eq_lem_5852 h_step_hyp_18228.1, h_step_hyp_18228.H, Fintype.card_fin]
      exact h_log_le_hyp_546
    have h0 := convex_measure_eq_zero_lem_728 (IsMvpolyPolyExistsPred142.top (w.A.res p.1.P))
    nlinarith
  have hlip := convex_measure_le_lem_66 (w.primeDef_126 p (IsMvpolyPolyExistsPred142.mvpoly_poly_eq_lem_14 w.W)) (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN (Function.update CoreArithmeticNs428 α L₀)))
    (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428))
  rw [convex_measure_eq_lem_500 (w.primeDef_126 p (IsMvpolyPolyExistsPred142.mvpoly_poly_eq_lem_14 w.W)) (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN (Function.update CoreArithmeticNs428 α L₀))), h_step_hyp_32976] at hlip
  have mvpoly_poly_tot_deg_le_lem_206 : norm_integral_eq_of_measurable_lem (w.primeDef_126 p (IsMvpolyPolyExistsPred142.mvpoly_poly_eq_lem_14 w.W)) *
      dist (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN (Function.update CoreArithmeticNs428 α L₀))) (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428)) ≤
      sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) :=
    mul_le_mul h_step_hyp_16176 hdist dist_nonneg (by linarith)
  have hb : -(sc.T * (6 * (4 * sc.T ^ (-9 : ℤ)))) ≤
      tensorLiouvilleDef_126 (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428)) (w.primeDef_126 p (IsMvpolyPolyExistsPred142.mvpoly_poly_eq_lem_14 w.W)) := by
    rw [convex_measure_eq_lem_500]
    linarith
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have polynomialRingsDef_754 : sc.T ^ (-4 : ℤ) = (sc.T ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have h_eq_hyp_4998 : sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) = 24 * (sc.T ^ 8)⁻¹ := by
    rw [zpow_neg]
    norm_cast
    field_simp
    ring
  have key : (sc.T ^ 5)⁻¹ + 24 * (sc.T ^ 8)⁻¹ ≤ (sc.T ^ 4)⁻¹ := by
    have matrix_linear_eq_lem_8308 : (sc.T ^ 5)⁻¹ = sc.T ^ 3 * (sc.T ^ 8)⁻¹ := by field_simp
    have matrix_linear_eq_lem_662 : (sc.T ^ 4)⁻¹ = sc.T ^ 4 * (sc.T ^ 8)⁻¹ := by field_simp
    rw [matrix_linear_eq_lem_8308, matrix_linear_eq_lem_662]
    have hi : 0 < (sc.T ^ 8)⁻¹ := by positivity
    have h3 : 1 ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
    have h4 : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    have hle : sc.T ^ 3 + 24 ≤ sc.T ^ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hle hi.le]
  rw [h_step_hyp_62090]
  calc IsPrimeSumIntegralNeZeroPred 1 (IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p)) - sc.T ^ (-4 : ℤ)
      ≤ (IsPrimeSumIntegralNeZeroPred 1 (IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p)) - (sc.T ^ 5)⁻¹) +
          -(sc.T * (6 * (4 * sc.T ^ (-9 : ℤ)))) := by rw [polynomialRingsDef_754, h_eq_hyp_4998]; linarith
    _ ≤ tensorLiouvilleDef_126 (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428)) (w.primeDef_126 p (IsMvpolyPolyIdealEqZeroPred12 w.W (CoreArithmeticNs428 α))) +
          tensorLiouvilleDef_126 (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428)) (w.primeDef_126 p (IsMvpolyPolyExistsPred142.mvpoly_poly_eq_lem_14 w.W)) := add_le_add val_fld_5822 hb
    _ ≤ _ := convex_measure_le_lem_3684 _ _ _

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs402
