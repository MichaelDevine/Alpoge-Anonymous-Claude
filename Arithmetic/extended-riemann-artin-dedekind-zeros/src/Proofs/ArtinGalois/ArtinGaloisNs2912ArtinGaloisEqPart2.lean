module
public import Proofs.ArtinGalois.ArtinGaloisNs2948ArtinGalois568
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart13
public import Proofs.CombinatoricsGraph.FrameCombinatoricsGraphCard
public import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ArtinGalois.ArtinGaloisNs3014CardEq624
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ArtinGalois.QuantitativeConvexMeasureEqPart7
public import Proofs.ArtinGalois.FieldArtinGaloisEqPart15

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948.ArtinGaloisNs2912
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.Local2.CoreArithmeticNs3248 CombinatoricsGraphNs104

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_zero_lem_390 {E : SchemesCurvesNs564 L} {ι : Type} (s : Finset ι) (u : ι → E.w.W.M.F)
    (hu : ∀ i, (u i).integrable_integral_eq_of_tendsto_lem = 0) : (core_arithmetic_prop_lem_1546 s u).integrable_integral_eq_of_tendsto_lem = 0 := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => simp [FilteredRingGrading.convex_measure_eq_zero_lem_854]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, FilteredRingGrading.convex_measure_eq_lem_1062, ih, hu, add_zero]

theorem artin_galois_eq_lem_2294 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs662) (j : ℕ) :
    Loc (fun ω => (F.X.δ j ω, F.X.H j ω)) ∧ Loc (F.X.H j) := by
  have h_eq_hyp_6070 : Loc (fun ω => (F.X.IsAbsLePred26 ω, F.X.V ω, F.X.A ω, F.X.U ω)) := F.X.deriv_norm_eventually_lem.1
  have key : ∀ ω ω', (F.X.IsAbsLePred26 ω, F.X.V ω, F.X.A ω, F.X.U ω) = (F.X.IsAbsLePred26 ω', F.X.V ω', F.X.A ω', F.X.U ω') →
      (∀ i, F.X.IsAbsEqZeroPred22 i ω = F.X.IsAbsEqZeroPred22 i ω') ∧ ∀ i, F.X.T i ω = F.X.T i ω' := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, -⟩ := h
    have ha : ∀ i, F.X.IsAbsEqZeroPred22 i ω = F.X.IsAbsEqZeroPred22 i ω' := fun i => by
      funext c
      simp only [Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.IsAbsEqZeroPred22, h2, h3]
    refine ⟨ha, fun i => ?_⟩
    induction i with
    | zero => funext c; unfold Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.T; rw [h1]
    | succ i ih =>
      funext c
      unfold Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.T
      rw [ih, ha]
  refine ⟨h_eq_hyp_6070.convex_measure_eq_lem_7476 fun ω ω' h => ?_, h_eq_hyp_6070.convex_measure_eq_lem_7476 fun ω ω' h => ?_⟩
  · obtain ⟨ha, hT⟩ := key ω ω' h
    show (F.X.δ j ω, F.X.H j ω) = (F.X.δ j ω', F.X.H j ω')
    unfold Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.δ Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.H
    simp only [ha, hT]
  · obtain ⟨ha, -⟩ := key ω ω' h
    show F.X.H j ω = F.X.H j ω'
    unfold Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.H
    simp only [ha]

theorem artin_galois_eq_zero_lem_632 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs662) : (artinGaloisDef_568 F).integrable_integral_eq_of_tendsto_lem = 0 := by
  refine artin_galois_eq_zero_lem_390 _ _ fun j => ?_
  have hm : (IsMvpolyPolyIdealEqZeroPred12 E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)).integrable_integral_eq_of_tendsto_lem = 0 := (E.w.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 (artin_galois_eq_lem_2294 F j).1)).1
  rw [FilteredRingGrading.integral_le_lem_12, hm, mul_zero]

theorem artin_galois_eq_zero_lem_46 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs662) {m : ℕ} (C : towerBound → Fin m) (hC : Loc C) :
    (artinGaloisDef_1460 F C).integrable_integral_eq_of_tendsto_lem = 0 := by
  unfold artinGaloisDef_1460
  have hm : (IsMvpolyPolyIdealEqZeroPred12 E.w.W C).integrable_integral_eq_of_tendsto_lem = 0 := (E.w.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 hC)).1
  rw [FilteredRingGrading.convex_measure_eq_lem_1062, artin_galois_eq_zero_lem_390 _ _ fun j => ?_, FilteredRingGrading.integral_le_lem_12, hm, mul_zero, add_zero]
  have hj : (IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.H j)).integrable_integral_eq_of_tendsto_lem = 0 := (E.w.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 (artin_galois_eq_lem_2294 F j).2)).1
  rw [FilteredRingGrading.integral_le_lem_12, hj, mul_zero]

theorem artin_galois_eq_zero_lem_280 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs662) : F.B.integrable_integral_eq_of_tendsto_lem = 0 := by
  have h_step_hyp_61424 : MatrixLinearNs1134 (F.X.X 0) := by
    have h0 := F.X.matrix_linear_eq_of_zmod_lem_106 0 (Nat.zero_le _)
    have h1 := (convex_measure_iff_lem_102.1 (convex_measure_iff_lem_102.1 h0).2.1).1
    exact (convex_measure_iff_lem_316.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have h_eq_hyp_1204 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m (E.convex_measure_ne_zero_lem_166 F.v) :=
    ⟨F.artin_galois_le_lem_3760.1, F.artin_galois_le_lem_3760.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, F.artin_galois_le_lem_3760.2.2.2.1⟩
  exact (E.ℛ.coreArithmeticDef_824 (F.X.X 0) h_eq_hyp_1204 F.artin_galois_le_lem_3760.2.2.2.2 h_step_hyp_61424).integrable_integral_eq_of_tendsto_lem

theorem artin_galois_eq_lem_5476 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs662) {m : ℕ} (C : towerBound → Fin m)
    (hU : MatrixLinearNs1134 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : IsConvexMeasureEqPred184 C (fun ω => (F.X.V ω, F.X.A ω)))
    (h_le_hyp_4984 : IsConvexMeasureEqPred184 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    {ideal_zmod_eventually_lem : ℕ} (hr : F.S.r = ideal_zmod_eventually_lem + 1) :
    MatrixLinearNs1134 (fun ω => ((fun i : Fin (ideal_zmod_eventually_lem + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))) := by
  have hj0 : ideal_zmod_eventually_lem < F.S.r := by omega
  have u1 : MatrixLinearNs1134 (fun ω => (F.X.tensor_liouville_le_lem_2 (ideal_zmod_eventually_lem + 1) ω, F.X.V ω, F.X.A ω)) := by
    refine ArtinGaloisNs3014.artin_galois_prop_of_card_lem_86 (Local2.CoreArithmeticNs3248.TensorRestricts.core_arithmetic_eq_lem_14296 F.X) (fun ω ω' => ?_) ?_
    · simp only [Prod.mk.injEq]
      rw [ArtinGaloisNs254.artin_galois_iff_lem_296, ArtinGaloisNs254.artin_galois_iff_lem_296]
      exact and_congr (forall_congr' fun c => by rw [hr]) Iff.rfl
    · simp only [Fintype.card_prod]
      congr 1
      simp only [Fintype.card_fun, ZMod.card, hr]
  have core_arithmetic_eq_lem_20322 : MatrixLinearNs1134 (fun ω => ((fun i : Fin (ideal_zmod_eventually_lem + 1) => F.X.δ i ω), F.X.V ω, F.X.A ω)) := by
    refine ArtinGaloisNs3014.artin_galois_prop_of_card_lem_86 u1 (fun ω ω' => ⟨fun e => Local2.CoreArithmeticNs3248.ConvexMeasureNs90.core_arithmetic_eq_lem_4686 F.X ideal_zmod_eventually_lem hj0 ω ω' e,
      fun e => Local2.CoreArithmeticNs3248.ConvexMeasureNs90.core_arithmetic_eq_lem_8260 F.X ideal_zmod_eventually_lem hj0 ω ω' e⟩) ?_
    simp only [Fintype.card_prod]
    congr 1
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have h_step_hyp_55856 : MatrixLinearNs1134 (fun ω => (F.X.V ω, F.X.A ω)) :=
    ((convex_measure_iff_lem_102 (E := F.X.tensor_liouville_le_lem_2 (ideal_zmod_eventually_lem + 1)) (E' := fun ω => (F.X.V ω, F.X.A ω))).1 u1).2.1
  have det_exists_lem_30 : ∀ ω ω', (F.X.V ω, F.X.A ω) = (F.X.V ω', F.X.A ω') ↔
      ((fun j : Fin F.S.r => F.X.H j ω), C ω) = ((fun j : Fin F.S.r => F.X.H j ω'), C ω') :=
    fun ω ω' => ⟨fun e => Prod.ext (Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.core_arithmetic_eq_lem_24506 F.X ω ω' e) (hC ω ω' e),
      fun e => h_le_hyp_4984 ω ω' e⟩
  have hcard := ArtinGaloisNs3014.card_eq_lem_624 h_step_hyp_55856 hU det_exists_lem_30
  refine ArtinGaloisNs3014.artin_galois_prop_of_card_lem_86 core_arithmetic_eq_lem_20322 (fun ω ω' => ⟨fun e => ?_, fun e => ?_⟩) ?_
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext e1 ((det_exists_lem_30 ω ω').1 e2)
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext e1 ((det_exists_lem_30 ω ω').2 e2)
  · simp only [Fintype.card_prod] at hcard ⊢
    rw [hcard]

def artinGaloisDef_236 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs662) {m : ℕ} (C : towerBound → Fin m) (j : Fin F.S.r) :=
  mvpoly_poly_eq_lem_28 (fun ω (i : {i : Fin F.S.r // i ≠ j}) => (F.X.δ i ω, F.X.H i ω)) C

theorem artin_galois_eq_lem_5882 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs662) {m : ℕ} (C : towerBound → Fin m) {ideal_zmod_eventually_lem : ℕ}
    (hr : F.S.r = ideal_zmod_eventually_lem + 1)
    (hu3 : MatrixLinearNs1134 (fun ω => ((fun i : Fin (ideal_zmod_eventually_lem + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))))
    (j : Fin F.S.r) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => (F.X.δ j ω, F.X.H j ω)) (artinGaloisDef_236 F C j)) := by
  let e0 : ((Fin (ideal_zmod_eventually_lem + 1) → convexMeasureDef_696 E.w.D F.S.P) × ((k : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.IsSubmoduleIffPred60 k))) ≃
      ((k : Fin F.S.r) → convexMeasureDef_696 E.w.D F.S.P × convexMeasureDef_696 E.w.D (F.S.IsSubmoduleIffPred60 k)) :=
    { toFun := fun p k => (p.1 (Fin.cast hr k), p.2 k)
      invFun := fun g => (fun i => (g (Fin.cast hr.symm i)).1, fun k => (g k).2)
      left_inv := fun p => by
        obtain ⟨a, b⟩ := p
        refine Prod.ext (funext fun i => ?_) rfl
        simp
      right_inv := fun g => by
        funext k
        simp }
  let e1 := e0.trans (Equiv.piSplitAt j fun k : Fin F.S.r => convexMeasureDef_696 E.w.D F.S.P × convexMeasureDef_696 E.w.D (F.S.IsSubmoduleIffPred60 k))
  let e := (Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodCongr e1 (Equiv.refl (Fin m))).trans
    (Equiv.prodAssoc _ _ _))
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hu3 e

abbrev artinGaloisDef_1312 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs662) (j : Fin F.S.r) : E.w.W.M.F :=
  (F.σ j).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)

theorem artin_galois_prop_lem_1234 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs662) {m : ℕ} (C : towerBound → Fin m) {ideal_zmod_eventually_lem : ℕ}
    (hr : F.S.r = ideal_zmod_eventually_lem + 1)
    (hu3 : MatrixLinearNs1134 (fun ω => ((fun i : Fin (ideal_zmod_eventually_lem + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))))
    (h_ne_zero_hyp_538 : Loc C) (j : Fin F.S.r) :
    Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs (artinGaloisDef_1312 F j) ∧ (artinGaloisDef_1312 F j).integrable_integral_eq_of_tendsto_lem = 0 ∧ ∃ u' : E.w.W.M.F, Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs u' ∧
      FilteredRingGrading.ConvexMeasureShiftNs (artinGaloisDef_1312 F j) u' ∧ FilteredRingGrading.WittSubspacePointsNs4 (artinGaloisDef_1312 F j) u' (artinGaloisDef_1460 F C) ∧
        ∀ i, FilteredRingGrading.WittSubspacePointsNs4 (artinGaloisDef_1312 F j) u' (artinGaloisDef_1312 F i) := by
  have hL := artin_galois_eq_lem_2294 F (j : ℕ)
  refine ⟨Quantitative.CoreArithmeticNs3832.smul (Quantitative.core_arithmetic_eq_lem_18084 hL.1) _, ?_, ?_⟩
  · have hm : (IsMvpolyPolyIdealEqZeroPred12 E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)).integrable_integral_eq_of_tendsto_lem = 0 := (E.w.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 hL.1)).1
    rw [FilteredRingGrading.integral_le_lem_12, hm, mul_zero]
  obtain ⟨u', hu', h_eq_hyp_3362, h_step_hyp_48446, h_le_hyp_13218⟩ :=
    ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_19906 (h := E.w.toConvexMeasureReductionNs) (artin_galois_eq_lem_5882 F C hr hu3 j) (F.σ j).toNNReal
  have h_le_hyp_2026 := Ext.convex_measure_prop_lem_88 E.w.toExt
  have h_step_hyp_2094 : ConvexMeasureConeNs22 {x : E.w.W.M.F | ConvexMeasureConeNs14 x} := ⟨by
      have h0 := convex_measure_eq_lem_3042 (W := E.w.W) (Loc.convex_measure_eq_lem_7476 h_ne_zero_hyp_538 (Z' := fun _ : towerBound => ()) (fun _ _ _ => rfl))
      rwa [convex_measure_eq_zero_lem_312] at h0, fun c x hx => h_le_hyp_2026.2.2 c x hx, fun x hx y hy => h_le_hyp_2026.2.1 x y hx hy⟩
  have h_eq_hyp_6646 := (closed_abs_eq_lem_2 (X := E.w.W.M.F) (artinGaloisDef_236 F C j)).1
  have hK : ConvexMeasureConeNs22 {y : E.w.W.M.F | FilteredRingGrading.WittSubspacePointsNs4 (artinGaloisDef_1312 F j) u' y} :=
    ⟨h_le_hyp_13218 0 h_step_hyp_2094.zero h_eq_hyp_6646.zero, fun c x hx => h_eq_hyp_3362.convex_measure_eq_lem_3316 hx c,
      fun x hx y hy => h_eq_hyp_3362.convex_measure_eq_lem_6714 hx hy⟩
  have artinGaloisDef_1580 : ∀ i : Fin F.S.r, i ≠ j → IsConvexMeasureEqPred184 (fun ω => (F.X.δ i ω, F.X.H i ω)) (artinGaloisDef_236 F C j) := by
    intro i hij ω ω' h
    simp only [artinGaloisDef_236, mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    exact congrFun h.1 ⟨i, hij⟩
  have IsAbsSumIffPred2 : ∀ i : Fin F.S.r, i ≠ j → IsConvexMeasureEqPred184 (F.X.H i) (artinGaloisDef_236 F C j) := by
    intro i hij ω ω' h
    exact congrArg Prod.snd (artinGaloisDef_1580 i hij ω ω' h)
  have polynomial_rings_eq_lem_3538 : IsConvexMeasureEqPred184 C (artinGaloisDef_236 F C j) := by
    intro ω ω' h
    simp only [artinGaloisDef_236, mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    exact h.2
  refine ⟨u', hu', h_eq_hyp_3362, ?_, fun i => ?_⟩
  · unfold artinGaloisDef_1460
    refine hK.box _ (hK.core_arithmetic_prop_lem_1546 fun i _ => hK.smul _ _ ?_) _ (hK.smul _ _ ?_)
    · have h_eq_hyp_4546 := (artin_galois_eq_lem_2294 F (i : ℕ)).2
      by_cases hij : i = j
      · subst hij
        exact h_step_hyp_48446 _ (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 h_eq_hyp_4546) fun ω ω' h => congrArg Prod.snd h)
      · exact h_le_hyp_13218 _ (convex_measure_eq_lem_3042 h_eq_hyp_4546) (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 h_eq_hyp_4546) (IsAbsSumIffPred2 i hij))
    · exact h_le_hyp_13218 _ (convex_measure_eq_lem_3042 h_ne_zero_hyp_538) (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 h_ne_zero_hyp_538) polynomial_rings_eq_lem_3538)
  · by_cases hij : i = j
    · subst hij
      exact h_eq_hyp_3362.convex_measure_eq_lem_3640
    · have h_eq_hyp_4546 := (artin_galois_eq_lem_2294 F (i : ℕ)).1
      exact hK.smul _ _ (h_le_hyp_13218 _ (convex_measure_eq_lem_3042 h_eq_hyp_4546) (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 h_eq_hyp_4546) (artinGaloisDef_1580 i hij)))

theorem abs_eq_lem_760 {E : SchemesCurvesNs564 L} (y : E.w.W.M.F) (hy : y.integrable_integral_eq_of_tendsto_lem = 0) {σ : Type} (u : σ → E.w.W.M.F)
    (hg : ∀ i, Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs (u i) ∧ (u i).integrable_integral_eq_of_tendsto_lem = 0 ∧ ∃ u' : E.w.W.M.F, Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs u' ∧
      FilteredRingGrading.ConvexMeasureShiftNs (u i) u' ∧ FilteredRingGrading.WittSubspacePointsNs4 (u i) u' y ∧ ∀ j, FilteredRingGrading.WittSubspacePointsNs4 (u i) u' (u j)) :
    ∀ l : List σ, E.S.b y (E.S.nu_2 ((l.map u).foldr (· ⊞₂ ·) 0)) = tensorLiouvilleDef_126 y ((l.map u).foldr (· ⊞₂ ·) 0)
  | [] => by
      simp only [List.map_nil, List.foldr_nil]
      show E.S.norm_iff_lem.b y (E.S.norm_iff_lem.nu_2 0) = tensorLiouvilleDef_126 y 0
      rw [E.S.norm_iff_lem.convex_measure_mem_lem_26, E.S.norm_iff_lem.convex_measure_eq_zero_lem_268, convex_measure_eq_zero_lem_128]
  | a :: l => by
      obtain ⟨hu, -, u', hu', h_eq_hyp_3362, h_mvpoly_poly_hyp_4, h_le_hyp_916⟩ := hg a
      have ht : FilteredRingGrading.WittSubspacePointsNs4 (u a) u' ((l.map u).foldr (· ⊞₂ ·) 0) := by
        clear hy hg
        induction l with
        | nil => exact h_eq_hyp_3362.convex_measure_eq_lem_7012 0
        | cons b l ih => exact h_eq_hyp_3362.convex_measure_eq_lem_6714 (h_le_hyp_916 b) ih
      have htm : ((l.map u).foldr (· ⊞₂ ·) 0).integrable_integral_eq_of_tendsto_lem = 0 := by
        clear ht
        induction l with
        | nil => exact FilteredRingGrading.convex_measure_eq_zero_lem_854
        | cons b l ih =>
          simp only [List.map_cons, List.foldr_cons, FilteredRingGrading.convex_measure_eq_lem_1062, ih, (hg b).2.1, add_zero]
      simp only [List.map_cons, List.foldr_cons]
      rw [convex_measure_eq_lem_5090, ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_le_lem_2494 E.S hu hu' h_eq_hyp_3362 ht h_mvpoly_poly_hyp_4 htm hy, h_eq_hyp_3362.convex_measure_le_lem_3684 ht h_mvpoly_poly_hyp_4, abs_eq_lem_760 y hy u hg l]

theorem artin_galois_eq_zero_lem_214 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs662) {m : ℕ} (C : towerBound → Fin m)
    (hU : MatrixLinearNs1134 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : IsConvexMeasureEqPred184 C (fun ω => (F.X.V ω, F.X.A ω)))
    (h_le_hyp_4984 : IsConvexMeasureEqPred184 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    AnalyticZeroFree.defect E.S.norm_iff_lem (artinGaloisDef_1460 F C) (artinGaloisDef_568 F) = 0 := by
  classical
  obtain ⟨ideal_zmod_eventually_lem, hr⟩ : ∃ ideal_zmod_eventually_lem, F.S.r = ideal_zmod_eventually_lem + 1 := ⟨F.S.r - 1, by have := F.S.prop_fld_2116; omega⟩
  have hu3 := artin_galois_eq_lem_5476 F C hU hC h_le_hyp_4984 hr
  have h_ne_zero_hyp_538 : Loc C := hU.1.convex_measure_eq_lem_7476 fun ω ω' e => congrArg Prod.snd e
  have h_step_hyp_56996 := artin_galois_eq_zero_lem_46 F C h_ne_zero_hyp_538
  have key := abs_eq_lem_760 (artinGaloisDef_1460 F C) h_step_hyp_56996 (artinGaloisDef_1312 F) (artin_galois_prop_lem_1234 F C hr hu3 h_ne_zero_hyp_538) Finset.univ.toList
  unfold AnalyticZeroFree.defect
  rw [sub_eq_zero]
  exact key

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948.ArtinGaloisNs2912

end
