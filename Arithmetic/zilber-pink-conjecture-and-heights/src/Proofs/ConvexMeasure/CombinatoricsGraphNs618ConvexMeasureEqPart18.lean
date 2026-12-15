module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart31
public import Proofs.ConvexMeasure.IndepFramesSurjective

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

section HasHasseSchmidtDerivationKernel
variable {N : ℕ} {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {Y : towerBound → Γ} {MatrixLinearNs2518 : towerBound → Fin N → Γ}

omit [AddCommGroup Γ] in
theorem convex_measure_eq_lem_7028 {T : towerBound → Fin N → Γ} (hT : MatrixLinearNs1134 T) (k : Fin N) :
    Indep (fun ω => T ω k) (fun ω (j : {j : Fin N // j ≠ k}) => T ω j) :=
  ((convex_measure_iff_lem_102 (E := fun ω => T ω k) (E' := fun ω (j : {j : Fin N // j ≠ k}) => T ω j)).1
    (convex_measure_eq_lem_4042 hT (Equiv.piSplitAt k fun _ => Γ))).2.2

theorem convex_measure_eq_lem_1418 (hYW : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y MatrixLinearNs2518)) :
    MatrixLinearNs1134 (fun ω j => Y ω + MatrixLinearNs2518 ω j) ∧ Indep (fun ω j => Y ω + MatrixLinearNs2518 ω j) Y := by
  obtain ⟨-, hW, hi⟩ := convex_measure_iff_lem_102.1 hYW
  exact Indep.wittSubspaceDef_454 hW hi.symm fun y => Equiv.addLeft fun _ => y

theorem convex_measure_eq_lem_5738 (hYW : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y MatrixLinearNs2518)) (k : Fin N) :
    MatrixLinearNs1134 (fun ω => Y ω + MatrixLinearNs2518 ω k) ∧ Indep (fun ω => Y ω + MatrixLinearNs2518 ω k) MatrixLinearNs2518 := by
  obtain ⟨hY, -, hi⟩ := convex_measure_iff_lem_102.1 hYW
  exact Indep.wittSubspaceDef_454 hY hi fun w => Equiv.addRight (w k)

end HasHasseSchmidtDerivationKernel

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] (η : CurveReduction p W.M) (s : OnePoint (AlgClosureLoc6 p))

theorem convex_measure_prop_lem_1598 {N : ℕ} (hN : 1 ≤ N) {Γ Γ' : Type} [Fintype Γ] [AddCommGroup Γ] {L : towerBound → Γ'} {Y : towerBound → Γ}
    {MatrixLinearNs2518 : towerBound → Fin N → Γ} (hYW : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y MatrixLinearNs2518)) (h_eq_hyp_4546 : Indep L (mvpoly_poly_eq_lem_28 Y MatrixLinearNs2518)) {z : W.M.F} (hz : ConvexMeasureConeNs14 z)
    (h_mem_hyp_3538 : ConvexMeasureConeNs2 L z) {e : (towerBound → Γ) → W.M.F} (he : ConvexMeasureStruct116 e) (c : ℝ≥0) (σ : Fin N → convexMeasureDef_312)
    (h_step_hyp_33240 : ∀ j, convex_measure_eq_lem_1760 (σ j) L = L) (h_step_hyp_60038 : ∀ j, convex_measure_eq_lem_1760 (σ j) Y = fun ω => Y ω + MatrixLinearNs2518 ω j)
    (h_step_hyp_5032 : ∀ j s', σ j • η.convex_measure_eq_lem_120 s' = η.convex_measure_eq_lem_120 s') :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s (z ⊞₂ e Y) η - c * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Y) (e Y) - norm_integral_eq_of_measurable_lem (e Y) * dist η (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (c • IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs2518)) / √(N : ℝ) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 s z η := by
  classical
  obtain ⟨hY, hW, h_step_hyp_23940⟩ := convex_measure_iff_lem_102.1 hYW
  have h_step_hyp_18210 : Loc Y := hY.1
  have h_step_hyp_3660 : Loc MatrixLinearNs2518 := hW.1
  have hT : MatrixLinearNs1134 (fun ω j => Y ω + MatrixLinearNs2518 ω j) := (convex_measure_eq_lem_1418 hYW).1
  have h_step_hyp_47604 : ∀ k : Fin N, Indep (fun ω => Y ω + MatrixLinearNs2518 ω k) Y := fun k =>
    (convex_measure_eq_lem_1418 hYW).2.mono (fun ω ω' h => congrFun h k) (core_arithmetic_eq_lem_17244 Y)
  have h_step_hyp_48374 : ∀ k : Fin N, Indep (fun ω => Y ω + MatrixLinearNs2518 ω k) MatrixLinearNs2518 := fun k => (convex_measure_eq_lem_5738 hYW k).2
  have hU : ∀ k (h : k < N), Indep (fun ω => Y ω + MatrixLinearNs2518 ω ⟨k, h⟩)
      (fun ω (j : {j : Fin N // (j : ℕ) < k}) => Y ω + MatrixLinearNs2518 ω j.1) := fun k h =>
    (convex_measure_eq_lem_7028 hT ⟨k, h⟩).mono (core_arithmetic_eq_lem_17244 _) fun ω ω' h' => funext fun j =>
      congrFun h' ⟨j.1, fun hj => by have hj2 := j.2; rw [hj] at hj2; exact lt_irrefl _ hj2⟩
  have h_eq_hyp_9468 : ∀ k : Fin N, IsConvexMeasureEqPred184 (fun ω => Y ω + MatrixLinearNs2518 ω k) (mvpoly_poly_eq_lem_28 Y MatrixLinearNs2518) := fun k ω ω' h => by
    have h1 : Y ω = Y ω' := congrArg Prod.fst h
    have h2 : MatrixLinearNs2518 ω = MatrixLinearNs2518 ω' := congrArg Prod.snd h
    show Y ω + MatrixLinearNs2518 ω k = Y ω' + MatrixLinearNs2518 ω' k
    rw [h1, h2]
  have h_zmod_eq_hyp_50 : ∀ k, σ k • e Y = e (fun ω => Y ω + MatrixLinearNs2518 ω k) := fun k => by
    rw [he.eqv (σ k) Y hY, h_step_hyp_60038 k]
  have h_step_hyp_12962 : ∀ k, ConvexMeasureConeNs14 (σ k • e Y) := fun k => by
    rw [h_zmod_eq_hyp_50 k]; exact he.coreArithmeticDef_824 _ (convex_measure_eq_lem_5738 hYW k).1
  have h_step_hyp_41992 : ∀ k, ConvexMeasureConeNs2 (fun ω => Y ω + MatrixLinearNs2518 ω k) (σ k • e Y) := fun k => by
    have h := (he.eqv.polynomial_rings_exists_lem hY).smul (σ k)
    rwa [h_step_hyp_60038 k] at h
  have h_step_hyp_38980 : ∀ k, norm_integral_eq_of_measurable_lem (σ k • e Y) = norm_integral_eq_of_measurable_lem (e Y) := fun k => by
    have h := convex_measure_eq_lem_3466 (σ k) (e Y) (e Y)
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, CoreArithmeticNs3666.convex_measure_eq_zero_lem_266] at h
    exact (pow_left_inj₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) two_ne_zero).1 h
  have h_step_hyp_6204 : ∀ k, tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 Y MatrixLinearNs2518)) (σ k • e Y) = tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Y) (e Y) := fun k => by
    have hc : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 Y MatrixLinearNs2518) = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => Y ω + MatrixLinearNs2518 ω k) MatrixLinearNs2518) := by
      refine convex_measure_eq_lem_5488 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
      · have h1 : Y ω + MatrixLinearNs2518 ω k = Y ω' + MatrixLinearNs2518 ω' k := congrArg Prod.fst h
        have h2 : MatrixLinearNs2518 ω = MatrixLinearNs2518 ω' := congrArg Prod.snd h
        rw [h2] at h1
        exact Prod.ext (add_right_cancel h1) h2
      · have h1 : Y ω = Y ω' := congrArg Prod.fst h
        have h2 : MatrixLinearNs2518 ω = MatrixLinearNs2518 ω' := congrArg Prod.snd h
        exact Prod.ext (show Y ω + MatrixLinearNs2518 ω k = Y ω' + MatrixLinearNs2518 ω' k by rw [h1, h2]) h2
    rw [hc, CoreArithmeticNs3666.convex_measure_eq_lem_500, (convex_measure_eq_zero_lem_106 (W := W) (h_step_hyp_48374 k) (h_step_hyp_41992 k)).1, ← h_step_hyp_60038 k, ← convex_measure_eq_lem_5350 (σ k) h_step_hyp_18210, convex_measure_eq_lem_3466,
      CoreArithmeticNs3666.convex_measure_eq_lem_500]
  have h_step_hyp_39890 : ∀ (a : ℝ≥0) {y : W.M.F}, ConvexMeasureConeNs14 y → ConvexMeasureConeNs14 (a • y) := fun a y hy q hq => by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_1146]; exact mul_nonpos_of_nonneg_of_nonpos a.coe_nonneg (hy q hq)
  have h_le_hyp_7226 : ConvexMeasureConeNs14 (0 : W.M.F) := fun q _ => by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_578]
  have h_step_hyp_57526 : ∀ {Δ : Type} (Z : towerBound → Δ), ConvexMeasureConeNs2 Z (0 : W.M.F) := fun Z g _ => convex_measure_eq_zero_lem_972 g
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ : ∃ f : ℕ → W.M.F, ∀ k (h : k < N), f k = σ ⟨k, h⟩ • e Y :=
    ⟨fun k => if h : k < N then σ ⟨k, h⟩ • e Y else 0, fun k h => by simp [h]⟩
  have key : ∀ k, k ≤ N →
      ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Y MatrixLinearNs2518) (CoreArithmeticNs3666.abs_eq_zero_lem_246 e' k) ∧
      ConvexMeasureConeNs2 (fun ω (j : {j : Fin N // (j : ℕ) < k}) => Y ω + MatrixLinearNs2518 ω j.1) (CoreArithmeticNs3666.abs_eq_zero_lem_246 e' k) ∧
      norm_integral_eq_of_measurable_lem (CoreArithmeticNs3666.abs_eq_zero_lem_246 e' k) ^ 2 = k * norm_integral_eq_of_measurable_lem (e Y) ^ 2 ∧
      tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 Y MatrixLinearNs2518)) (CoreArithmeticNs3666.abs_eq_zero_lem_246 e' k) = k * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Y) (e Y) ∧
      CoreArithmeticNs3666.abs_eq_zero_lem_246 (fun i => z ⊞₂ e' i) k = (k : ℝ≥0) • z ⊞₂ CoreArithmeticNs3666.abs_eq_zero_lem_246 e' k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [CoreArithmeticNs3666.abs_eq_zero_lem_246, Nat.cast_zero, zero_mul, CoreArithmeticNs3666.convex_measure_iff_lem_362, CoreArithmeticNs3666.convex_measure_eq_zero_lem_128, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22,
        CoreArithmeticNs3666.convex_measure_eq_lem_2852]
      exact ⟨h_step_hyp_57526 _, h_step_hyp_57526 _, by norm_num, trivial, trivial⟩
    | succ k ih =>
      intro hk
      have h : k < N := hk
      obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, core_arithmetic_le_lem_5312⟩ := ih h.le
      have h_le_hyp_12408 : e' k = σ ⟨k, h⟩ • e Y := matrix_linear_eq_zero_lem_1192 k h
      have h_step_hyp_20658 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Y MatrixLinearNs2518) (e' k) := h_le_hyp_12408 ▸ (h_step_hyp_41992 _).mono (h_eq_hyp_9468 _)
      show ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Y MatrixLinearNs2518) (CoreArithmeticNs3666.abs_eq_zero_lem_246 e' k ⊞₂ e' k) ∧
        ConvexMeasureConeNs2 (fun ω (j : {j : Fin N // (j : ℕ) < k + 1}) => Y ω + MatrixLinearNs2518 ω j.1) (CoreArithmeticNs3666.abs_eq_zero_lem_246 e' k ⊞₂ e' k) ∧
        norm_integral_eq_of_measurable_lem (CoreArithmeticNs3666.abs_eq_zero_lem_246 e' k ⊞₂ e' k) ^ 2 = ((k + 1 : ℕ) : ℝ) * norm_integral_eq_of_measurable_lem (e Y) ^ 2 ∧
        tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 Y MatrixLinearNs2518)) (CoreArithmeticNs3666.abs_eq_zero_lem_246 e' k ⊞₂ e' k) = ((k + 1 : ℕ) : ℝ) * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Y) (e Y) ∧
        CoreArithmeticNs3666.abs_eq_zero_lem_246 (fun i => z ⊞₂ e' i) k ⊞₂ (z ⊞₂ e' k) = ((k + 1 : ℕ) : ℝ≥0) • z ⊞₂ (CoreArithmeticNs3666.abs_eq_zero_lem_246 e' k ⊞₂ e' k)
      refine ⟨(closed_abs_eq_lem_2 _).1.box _ core_arithmetic_le_lem_4728 _ h_step_hyp_20658, ?_, ?_, ?_, ?_⟩
      · refine (closed_abs_eq_lem_2 _).1.box _ (core_arithmetic_le_lem_2850.mono fun ω ω' h' => funext fun j => ?_) _ ?_
        · exact congrFun h' ⟨j.1, Nat.lt_succ_of_lt j.2⟩
        · rw [h_le_hyp_12408]
          exact (h_step_hyp_41992 _).mono fun ω ω' h' => congrFun h' ⟨⟨k, h⟩, Nat.lt_succ_self k⟩
      · have h0 : tensorLiouvilleDef_126 (CoreArithmeticNs3666.abs_eq_zero_lem_246 e' k) (e' k) = 0 := by
          rw [CoreArithmeticNs3666.convex_measure_eq_lem_500, h_le_hyp_12408]
          exact convex_measure_eq_zero_lem_192 (hU k h) (h_step_hyp_12962 _) (h_step_hyp_41992 _) core_arithmetic_le_lem_2850
        rw [CoreArithmeticNs3666.convex_measure_le_lem_3988, core_arithmetic_le_lem_3670, h0, h_le_hyp_12408, h_step_hyp_38980]
        push_cast; ring
      · rw [convex_measure_eq_lem_2624 (W := W) hYW core_arithmetic_le_lem_4728 h_step_hyp_20658, core_arithmetic_le_lem_3792, h_le_hyp_12408, h_step_hyp_6204]
        push_cast; ring
      · have hb := CoreArithmeticNs3666.convex_measure_mem_lem_142 (k : ℝ≥0) 1 z
        rw [one_smul] at hb
        have hN2 : ConvexMeasureConeNs14 ((k : ℝ≥0) • z ⊞₂ z) := by rw [hb]; exact h_step_hyp_39890 _ hz
        have hp := (convex_measure_eq_lem_7626 h_eq_hyp_4546 (h_step_hyp_39890 k hz) hz hN2 ((closed_abs_eq_lem_2 L).1.smul _ _ h_mem_hyp_3538) h_mem_hyp_3538 core_arithmetic_le_lem_4728 h_step_hyp_20658).2.2
        rw [core_arithmetic_le_lem_5312, hp, hb]
        push_cast; rfl
  obtain ⟨h_finite_hyp_88, -, hSn, h_step_hyp_57186, hbx⟩ := key N le_rfl
  have val_fld_4070 : (N : ℝ≥0) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have log_le_fld_16 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hm : IsAbsPropPred60 (fun k => z ⊞₂ e' k) (N - 1) = z ⊞₂ (N : ℝ≥0)⁻¹ • CoreArithmeticNs3666.abs_eq_zero_lem_246 e' N := by
    rw [CoreArithmeticNs3666.sum_le_lem_972, show ((N - 1 : ℕ) : ℝ≥0) + 1 = N by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hN],
      Nat.sub_add_cancel hN, hbx, CoreArithmeticNs3666.convex_measure_eq_lem_5054, smul_smul, inv_mul_cancel₀ val_fld_4070, one_smul]
  have hcon : ConvexMeasureNs1422.convex_measure_le_lem_46 s (z ⊞₂ e Y) η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s (z ⊞₂ (N : ℝ≥0)⁻¹ • CoreArithmeticNs3666.abs_eq_zero_lem_246 e' N) η := by
    rw [← hm]
    have hK : ConvexMeasureNs668 {w : W.M.F | ConvexMeasureNs1422.convex_measure_le_lem_46 s (z ⊞₂ e Y) η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s w η} := by
      intro a ha b hb t ht
      have ha' : ConvexMeasureNs1422.convex_measure_le_lem_46 s (z ⊞₂ e Y) η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s a η := ha
      have hb' : ConvexMeasureNs1422.convex_measure_le_lem_46 s (z ⊞₂ e Y) η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s b η := hb
      show ConvexMeasureNs1422.convex_measure_le_lem_46 s (z ⊞₂ e Y) η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s (polynomial_rings_eq_lem_2166 a b t) η
      refine le_trans ?_ (ConvexMeasureNs1422.matrix_linear_eq_lem_7412 η s a b t ht)
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 ha'), mul_nonneg ht.1 (sub_nonneg.2 hb')]
    refine convex_measure_mem_lem_100 hK (N - 1) fun i hi => ?_
    have hi' : i < N := by omega
    show ConvexMeasureNs1422.convex_measure_le_lem_46 s (z ⊞₂ e Y) η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s (z ⊞₂ e' i) η
    have hx : z ⊞₂ e' i = σ ⟨i, hi'⟩ • (z ⊞₂ e Y) := by rw [convex_measure_eq_lem_3814, h_mem_hyp_3538 _ (h_step_hyp_33240 _), matrix_linear_eq_zero_lem_1192 i hi']
    rw [hx, convex_measure_eq_lem_3628 η s (h_step_hyp_5032 _)]
  have h_step_hyp_24926 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Y MatrixLinearNs2518) ((N : ℝ≥0)⁻¹ • CoreArithmeticNs3666.abs_eq_zero_lem_246 e' N) := (closed_abs_eq_lem_2 _).1.smul _ _ h_finite_hyp_88
  have h_le_hyp_1532 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Y MatrixLinearNs2518) (IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs2518) := (convex_measure_eq_lem_6708 h_step_hyp_3660).mono (inj_eq_lem_156 Y MatrixLinearNs2518)
  have hdist : dist (z ⊞₂ (N : ℝ≥0)⁻¹ • CoreArithmeticNs3666.abs_eq_zero_lem_246 e' N) z = norm_integral_eq_of_measurable_lem (e Y) / √(N : ℝ) := by
    have h1 := (convex_measure_eq_lem_3186 h_eq_hyp_4546 hz h_mem_hyp_3538 h_step_hyp_24926 (h_step_hyp_57526 _)).1
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_2852] at h1
    rw [h1]
    show norm_integral_eq_of_measurable_lem ((N : ℝ≥0)⁻¹ • CoreArithmeticNs3666.abs_eq_zero_lem_246 e' N) = _
    have hs : norm_integral_eq_of_measurable_lem (CoreArithmeticNs3666.abs_eq_zero_lem_246 e' N) = √(N : ℝ) * norm_integral_eq_of_measurable_lem (e Y) := by
      rw [← Real.sqrt_sq (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (CoreArithmeticNs3666.abs_eq_zero_lem_246 e' N)), hSn, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _)]
    have h_eq_hyp_2206 : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hr0 : √(N : ℝ) ≠ 0 := fun h0 => log_le_fld_16 (by rw [← h_eq_hyp_2206, h0, zero_mul])
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, hs, NNReal.coe_inv, NNReal.coe_natCast]
    generalize √(N : ℝ) = r at h_eq_hyp_2206 hr0 ⊢
    rw [← h_eq_hyp_2206]
    field_simp
  have h_prod_ne_zero_hyp_6 : tensorLiouvilleDef_126 z (IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs2518) = 0 := convex_measure_eq_zero_lem_192 h_eq_hyp_4546 hz h_mem_hyp_3538 h_le_hyp_1532
  have h_step_hyp_24672 : tensorLiouvilleDef_126 (z ⊞₂ (N : ℝ≥0)⁻¹ • CoreArithmeticNs3666.abs_eq_zero_lem_246 e' N) (IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs2518) = tensorLiouvilleDef_126 ((N : ℝ≥0)⁻¹ • CoreArithmeticNs3666.abs_eq_zero_lem_246 e' N) (IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs2518) := by
    have hp := (convex_measure_eq_lem_7626 h_eq_hyp_4546 hz h_le_hyp_7226 (by rwa [CoreArithmeticNs3666.convex_measure_eq_lem_2852]) h_mem_hyp_3538 (h_step_hyp_57526 _) h_step_hyp_24926 h_le_hyp_1532).2.1
    rwa [CoreArithmeticNs3666.convex_measure_eq_lem_2438, CoreArithmeticNs3666.convex_measure_eq_zero_lem_128, zero_add] at hp
  have h_le_hyp_7772 : 0 ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Y) (CoreArithmeticNs3666.abs_eq_zero_lem_246 e' N) := by
    refine le_trans (le_of_eq ?_) (CoreArithmeticNs3666.sum_le_lem_286 (IsMvpolyPolyIdealEqZeroPred12 W Y) e' N)
    refine (Finset.sum_eq_zero fun i hi => ?_).symm
    have hi' := Finset.mem_range.1 hi
    rw [matrix_linear_eq_zero_lem_1192 i hi', CoreArithmeticNs3666.convex_measure_eq_lem_500]
    exact convex_measure_eq_zero_lem_192 (h_step_hyp_47604 _) (h_step_hyp_12962 _) (h_step_hyp_41992 _) (convex_measure_eq_lem_6708 h_step_hyp_18210)
  have h_eq_hyp_8354 : tensorLiouvilleDef_126 ((N : ℝ≥0)⁻¹ • CoreArithmeticNs3666.abs_eq_zero_lem_246 e' N) (IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs2518) ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Y) (e Y) := by
    have hb := CoreArithmeticNs3666.convex_measure_le_lem_3684 ((N : ℝ≥0)⁻¹ • CoreArithmeticNs3666.abs_eq_zero_lem_246 e' N) (IsMvpolyPolyIdealEqZeroPred12 W Y) (IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs2518)
    rw [← (convex_measure_eq_zero_lem_1022 (W := W) h_step_hyp_23940).1, CoreArithmeticNs3666.convex_measure_eq_lem_500 _ (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 Y MatrixLinearNs2518)), CoreArithmeticNs3666.convex_measure_eq_lem_500 _ (IsMvpolyPolyIdealEqZeroPred12 W Y),
      CoreArithmeticNs3666.convex_measure_eq_lem_5064, CoreArithmeticNs3666.convex_measure_eq_lem_5064, h_step_hyp_57186, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_cancel_left₀ log_le_fld_16] at hb
    have : 0 ≤ (N : ℝ)⁻¹ * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Y) (CoreArithmeticNs3666.abs_eq_zero_lem_246 e' N) := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) h_le_hyp_7772
    linarith
  have hq := ConvexMeasureNs1422.matrix_linear_le_lem_486 η (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (c • IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs2518)) s (z ⊞₂ (N : ℝ≥0)⁻¹ • CoreArithmeticNs3666.abs_eq_zero_lem_246 e' N) z
  rw [ConvexMeasureNs1422.convex_measure_eq_zero_lem_108, ConvexMeasureNs1422.convex_measure_eq_zero_lem_108, CoreArithmeticNs3666.convex_measure_eq_lem_5064, CoreArithmeticNs3666.convex_measure_eq_lem_5064, h_step_hyp_24672, h_prod_ne_zero_hyp_6, hdist] at hq
  have hc : (c : ℝ) * tensorLiouvilleDef_126 ((N : ℝ≥0)⁻¹ • CoreArithmeticNs3666.abs_eq_zero_lem_246 e' N) (IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs2518) ≤ c * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Y) (e Y) :=
    mul_le_mul_of_nonneg_left h_eq_hyp_8354 c.coe_nonneg
  have hr : norm_integral_eq_of_measurable_lem (e Y) / √(N : ℝ) * dist η (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (c • IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs2518)) =
      norm_integral_eq_of_measurable_lem (e Y) * dist η (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (c • IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs2518)) / √(N : ℝ) := by ring
  linarith

end AnalyticZeroFree.Cone
