module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {a g : ℕ → ℝ → ℝ≥0}


theorem convex_measure_prop_of_zmod_lem_196 (hT : IsTendstoEqPred20 sc) {CoreArithmeticNs1070 : ℝ} (h_le_hyp_4398 : 1 ≤ CoreArithmeticNs1070) (h_le_hyp_10760 : CoreArithmeticNs1070 ≤ sc.T ^ (1 / 1000 : ℝ))
    (hga : sumIntegralDef sc.n a a ≤ CoreArithmeticNs1070 ^ 2) (hgg : sumIntegralDef sc.n g g ≤ CoreArithmeticNs1070 ^ 2) {Δ : Type} [Fintype Δ]
    {q' Q : ℕ} [NeZero q'] [NeZero Q] (χ : Δ → ZMod q') (hχ : CoreArithmeticNs118 χ) (CoreArithmeticNs896 : w.ConvexMeasureNs1206 sc Q a)
    (y : ConvexMeasureNs1988 w Δ)
    (hy : ∀ X : towerBound → Δ, MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) {δ : ℝ} (h : Le (fun (b : ZMod Q) (d : Δ) => b + ((χ d).val : ZMod Q)) CoreArithmeticNs896.toArtinGaloisNs814.toConvexMeasureNs1988 y δ)
    (hQ : (q' : ℝ) * sc.T ^ 10 ≤ Q) (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_hyp_11926 : w.ConvexMeasureNs1206 sc Q g)
    {ζ : ZmodLogZmodStruct w sc q' g} (hζ : AbsZmodStruct2 ζ) {X : towerBound → Δ} (hX : MatrixLinearNs1134 X) :
    sumIntegralDef sc.n a g - tendstoDef sc 1 - 10 * δ * CoreArithmeticNs1070 ≤ tensorLiouvilleDef_126 (y.Y X) (ζ.Y fun o => χ (X o)) := by
  classical
  obtain ⟨h_le_hyp_264, -, h_ideal_eq_hyp_18⟩ := hT
  obtain ⟨h_eq_hyp_7920, h_step_hyp_45354⟩ := ConvexMeasureNs1524.small sc.T sc.e h_le_hyp_264 h_ideal_eq_hyp_18
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_le_hyp_264
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  clear h_le_hyp_264
  have log_height_finrank_eq_zero_of_mvpoly_poly_lem : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := ConvexMeasureNs1524.convex_measure_le_lem_1734 h_le_hyp_13692
  have h_log_le_hyp_1100 : Real.log Q ≤ sc.T / 2 := h_step_hyp_55370.trans log_height_finrank_eq_zero_of_mvpoly_poly_lem
  set X' : towerBound → ZMod q' := fun o => χ (X o) with hX'
  have h_eq_hyp_9734 : IsConvexMeasureEqPred184 X' X := fun ω ω' hω => by simp only [hX', hω]
  have h_step_hyp_15522 : MatrixLinearNs1134 X' := MatrixLinearNs1134.comp hX hχ
  obtain ⟨B, h_ne_zero_hyp_2002, hBX⟩ := MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem (ZMod Q) hX.1
  have h_step_hyp_44596 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X) := convex_measure_iff_lem_102.2 ⟨h_ne_zero_hyp_2002, hX, hBX⟩
  have h_step_hyp_14488 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X') :=
    convex_measure_iff_lem_102.2 ⟨h_ne_zero_hyp_2002, h_step_hyp_15522, hBX.mono (fun _ _ hω => hω) h_eq_hyp_9734⟩
  set B' : towerBound → ZMod Q := fun o => B o + ((χ (X o)).val : ZMod Q) with hB'
  have h_step_hyp_22652 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' X) := by
    let e : ZMod Q × Δ ≃ ZMod Q × Δ :=
      { toFun := fun p => (p.1 + ((χ p.2).val : ZMod Q), p.2)
        invFun := fun p => (p.1 - ((χ p.2).val : ZMod Q), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact MatrixLinearNs1134.comp h_step_hyp_44596 (MatrixLinearNs370.convex_measure_eq_lem_4216 e)
  have h_step_hyp_13554 : MatrixLinearNs1134 B' := (convex_measure_iff_lem_102.1 h_step_hyp_22652).1
  have hB'X : Indep B' X := (convex_measure_iff_lem_102.1 h_step_hyp_22652).2.2
  have h_step_hyp_41426 : dist (CoreArithmeticNs896.Y B ⊞₂ y.Y X) (CoreArithmeticNs896.Y B' ⊞₂ y.Y X) ≤ δ := h.2 B X h_step_hyp_44596
  have hδ : 0 ≤ δ := le_trans dist_nonneg h_step_hyp_41426
  have h_coeff_eq_hyp_48 : mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X') = B' := by
    funext o
    simp [mvpolyPolyDef_12, core_arithmetic_iff_lem_206, hB', hX']
  have hc := ζ.cell Q hQ h_log_le_hyp_1100 h_step_hyp_11926 B X' h_step_hyp_14488
  rw [h_coeff_eq_hyp_48] at hc
  set F : w.A.M.F := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B with hF
  have h_eq_hyp_7876 : ConvexMeasureConeNs14 F := convex_measure_eq_lem_3042 h_ne_zero_hyp_2002.1
  have h_step_hyp_12098 : ConvexMeasureConeNs2 B F := convex_measure_eq_lem_6708 h_ne_zero_hyp_2002.1
  have h_step_hyp_26060 : ConvexMeasureConeNs14 (CoreArithmeticNs896.Y B) := convex_measure_eq_lem_3976 (A := w.A) (CoreArithmeticNs896.mean B h_ne_zero_hyp_2002)
  have h_step_hyp_55536 : ConvexMeasureConeNs14 (CoreArithmeticNs896.Y B ⊞₂ F) := by
    refine convex_measure_eq_lem_3976 (A := w.A) ?_
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, CoreArithmeticNs896.mean B h_ne_zero_hyp_2002, h_eq_hyp_7876.integrable_integral_eq_of_tendsto_lem, add_zero]
  have h_mem_hyp_4238 : ConvexMeasureConeNs2 X (ζ.Y X') := ConvexMeasureNs1524.convex_measure_prop_lem_1572 h_eq_hyp_9734 (ζ.fix X' h_step_hyp_15522)
  have PolynomialRingsNs244 := (convex_measure_eq_lem_7626 hBX h_step_hyp_26060 h_eq_hyp_7876 h_step_hyp_55536 (CoreArithmeticNs896.fix B h_ne_zero_hyp_2002) h_step_hyp_12098 (y.fix X hX) h_mem_hyp_4238).2.1
  have BinaryPolynomial := (convex_measure_eq_lem_7626 hBX h_step_hyp_26060 h_eq_hyp_7876 h_step_hyp_55536 (CoreArithmeticNs896.fix B h_ne_zero_hyp_2002) h_step_hyp_12098 (y.fix X hX) (ConvexMeasureNs1524.zmod_eventually_lem_12 X)).2.1
  rw [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_128, add_zero] at BinaryPolynomial
  have h_step_hyp_45266 : ConvexMeasureConeNs14 (CoreArithmeticNs896.Y B') := convex_measure_eq_lem_3976 (A := w.A) (CoreArithmeticNs896.mean B' h_step_hyp_13554)
  have h_step_hyp_43112 : ConvexMeasureConeNs14 (h_step_hyp_11926.Y B') := convex_measure_eq_lem_3976 (A := w.A) (h_step_hyp_11926.mean B' h_step_hyp_13554)
  have h_step_hyp_5592 : ConvexMeasureConeNs14 (CoreArithmeticNs896.Y B' ⊞₂ h_step_hyp_11926.Y B') := by
    refine convex_measure_eq_lem_3976 (A := w.A) ?_
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, CoreArithmeticNs896.mean B' h_step_hyp_13554, h_step_hyp_11926.mean B' h_step_hyp_13554, add_zero]
  have MatrixLinearNs1854 := (convex_measure_eq_lem_7626 hB'X h_step_hyp_45266 h_step_hyp_43112 h_step_hyp_5592 (CoreArithmeticNs896.fix B' h_step_hyp_13554) (h_step_hyp_11926.fix B' h_step_hyp_13554) (y.fix X hX)
    (ConvexMeasureNs1524.zmod_eventually_lem_12 X)).2.1
  rw [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_128, add_zero] at MatrixLinearNs1854
  set Y := CoreArithmeticNs896.Y B ⊞₂ y.Y X with hY
  have core_arithmetic_le_lem_4728 := abs_le_lem_896 Y (h_step_hyp_11926.Y B' ⊞₂ F) (ζ.Y X' ⊞₂ F)
  have core_arithmetic_le_lem_2850 := convex_measure_le_lem_3684 Y (h_step_hyp_11926.Y B') F
  have core_arithmetic_le_lem_3670 := abs_le_lem_896 (h_step_hyp_11926.Y B') Y (CoreArithmeticNs896.Y B' ⊞₂ y.Y X)
  rw [convex_measure_eq_lem_500 (h_step_hyp_11926.Y B') Y, convex_measure_eq_lem_500 (h_step_hyp_11926.Y B') (CoreArithmeticNs896.Y B' ⊞₂ y.Y X), MatrixLinearNs1854] at core_arithmetic_le_lem_3670
  have core_arithmetic_le_lem_3792 := CoreArithmeticNs896.abs_le_lem_896 w h_step_hyp_11926 h_step_hyp_13554
  have core_arithmetic_le_lem_5312 := h_step_hyp_11926.abs_le_of_zmod_lem w h_step_hyp_13554
  have h_step_hyp_57134 : norm_integral_eq_of_measurable_lem (h_step_hyp_11926.Y B') ≤ 2 * CoreArithmeticNs1070 := by
    have h0 := convex_measure_eq_zero_lem_728 (h_step_hyp_11926.Y B')
    have h1 := (abs_le.1 core_arithmetic_le_lem_5312).2
    nlinarith
  have h_le_hyp_15186 : norm_integral_eq_of_measurable_lem Y ≤ 3 * √sc.T := by
    have h1 := ConvexMeasureNs1524.convex_measure_le_lem_1508 (CoreArithmeticNs896.Y B) (y.Y X)
    have h2 := CoreArithmeticNs896.abs_le_lem_2132 w h_ne_zero_hyp_2002
    have h3 := hy X hX
    rw [← Real.sqrt_eq_rpow] at h3
    rw [hY]
    linarith
  have P1' : tensorLiouvilleDef_126 Y (ζ.Y X' ⊞₂ F) = tensorLiouvilleDef_126 (CoreArithmeticNs896.Y B) F + tensorLiouvilleDef_126 (y.Y X) (ζ.Y X') := by
    rw [convex_measure_eq_lem_5090 (ζ.Y X') F]
    exact PolynomialRingsNs244
  rw [P1'] at core_arithmetic_le_lem_4728
  have core_arithmetic_eq_lem_3242 : norm_integral_eq_of_measurable_lem Y * dist (h_step_hyp_11926.Y B' ⊞₂ F) (ζ.Y X' ⊞₂ F) ≤ 3 * √sc.T / sc.T := by
    calc norm_integral_eq_of_measurable_lem Y * dist (h_step_hyp_11926.Y B' ⊞₂ F) (ζ.Y X' ⊞₂ F) ≤ 3 * √sc.T * (1 / sc.T) :=
          mul_le_mul h_le_hyp_15186 hc dist_nonneg (by positivity)
      _ = 3 * √sc.T / sc.T := by ring
  have has_deriv_eq_lem_62 : norm_integral_eq_of_measurable_lem (h_step_hyp_11926.Y B') * dist Y (CoreArithmeticNs896.Y B' ⊞₂ y.Y X) ≤ 2 * CoreArithmeticNs1070 * δ :=
    mul_le_mul h_step_hyp_57134 h_step_hyp_41426 dist_nonneg (by linarith)
  have h_sum_hyp_8 : tendstoDef sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  rw [h_sum_hyp_8]
  have a1 := abs_le.1 core_arithmetic_le_lem_4728
  have a3 := abs_le.1 core_arithmetic_le_lem_3670
  have polynomial_rings_le_lem_1128 := abs_le.1 core_arithmetic_le_lem_3792
  have h_step_hyp_44218 : 0 ≤ δ * CoreArithmeticNs1070 := mul_nonneg hδ (by linarith)
  linarith [a1.1, a1.2, a3.1, a3.2, polynomial_rings_le_lem_1128.1, polynomial_rings_le_lem_1128.2]

variable {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 400000 in
theorem convex_measure_prop_of_card_zmod_lem_58 (hT : IsTendstoEqPred20 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {CoreArithmeticNs1070 : ℝ} (h_le_hyp_4398 : 1 ≤ CoreArithmeticNs1070)
    (h_le_hyp_10760 : CoreArithmeticNs1070 ≤ sc.T ^ (1 / 1000 : ℝ)) {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)]
    {as subsetLogPrice : σ → ℕ → ℝ → ℝ≥0} (hga : ∀ α, sumIntegralDef sc.n (as α) (as α) ≤ CoreArithmeticNs1070 ^ 2)
    (hgg : ∀ α, sumIntegralDef sc.n (subsetLogPrice α) (subsetLogPrice α) ≤ CoreArithmeticNs1070 ^ 2)
    (CoreArithmeticNs896 : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (as α)) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))
    (hy : ∀ X : towerBound → ∀ α, ZMod (q α), MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) {δ : ℝ}
    (h : Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988) y (δ * √(Fintype.card σ)))
    (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) (h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_hyp_11926 : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (subsetLogPrice α)) {ζ : ∀ α, ZmodLogZmodStruct w sc (q α) (subsetLogPrice α)}
    (hζ : ∀ α, AbsZmodStruct2 (ζ α)) {X : towerBound → ∀ α, ZMod (q α)} (hX : MatrixLinearNs1134 X) :
    ∑ α, sumIntegralDef sc.n (as α) (subsetLogPrice α) - (tendstoDef sc 1 + 10 * δ * CoreArithmeticNs1070) * Fintype.card σ ≤
      tensorLiouvilleDef_126 (y.Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X) := by
  classical
  obtain ⟨h_le_hyp_264, -, h_ideal_eq_hyp_18⟩ := hT
  obtain ⟨h_eq_hyp_7920, h_step_hyp_45354⟩ := ConvexMeasureNs1524.small sc.T sc.e h_le_hyp_264 h_ideal_eq_hyp_18
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_le_hyp_264
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  clear h_le_hyp_264
  have log_height_finrank_eq_zero_of_mvpoly_poly_lem : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := ConvexMeasureNs1524.convex_measure_le_lem_1734 h_le_hyp_13692
  set N : ℝ := (Fintype.card σ : ℝ) with hN
  have val_fld_4070 : 0 ≤ N := Nat.cast_nonneg _
  have hsN : √N ≤ N := ConvexMeasureNs1524.abs_le_lem_438 _
  have h_step_hyp_22566 : √N * √N = N := Real.mul_self_sqrt val_fld_4070
  have h_le_hyp_12578 : 0 ≤ √N := Real.sqrt_nonneg N
  have h_sum_hyp_338 : 0 ≤ √sc.T := Real.sqrt_nonneg _
  obtain ⟨B, h_ne_zero_hyp_2002, hBX⟩ := MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem (∀ α, ZMod (Q α)) hX.1
  have h_step_hyp_44596 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X) := convex_measure_iff_lem_102.2 ⟨h_ne_zero_hyp_2002, hX, hBX⟩
  set B' : towerBound → ∀ α, ZMod (Q α) := fun o => IsZmodZmodEqPred20 (B o) (X o) with hB'
  have h_step_hyp_22652 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' X) := by
    let e : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun p => (IsZmodZmodEqPred20 p.1 p.2, p.2)
        invFun := fun p => (fun α => p.1 α - ((p.2 α).val : ZMod (Q α)), p.2)
        left_inv := fun p => by ext α <;> simp [IsZmodZmodEqPred20]
        right_inv := fun p => by ext α <;> simp [IsZmodZmodEqPred20] }
    exact MatrixLinearNs1134.comp h_step_hyp_44596 (MatrixLinearNs370.convex_measure_eq_lem_4216 e)
  have h_step_hyp_13554 : MatrixLinearNs1134 B' := (convex_measure_iff_lem_102.1 h_step_hyp_22652).1
  have hB'X : Indep B' X := (convex_measure_iff_lem_102.1 h_step_hyp_22652).2.2
  have hBc := (convex_measure_iff_lem_316 (E := fun α ω => B ω α)).1 h_ne_zero_hyp_2002
  have h_val_hyp_114 := (convex_measure_iff_lem_316 (E := fun α ω => B' ω α)).1 h_step_hyp_13554
  have h_le_hyp_6386 : MatrixLinearNs1134 (fun ω α => (B ω α, X ω α)) :=
    MatrixLinearNs1134.comp h_step_hyp_44596 (MatrixLinearNs370.convex_measure_eq_lem_4216
      ({ toFun := fun p α => (p.1 α, p.2 α)
         invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } :
        (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ ∀ α, ZMod (Q α) × ZMod (q α)))
  obtain ⟨h_step_hyp_53682, h_witt_ne_hyp⟩ := (convex_measure_iff_lem_316 (E := fun α ω => (B ω α, X ω α))).1 h_le_hyp_6386
  have h_card_eq_hyp_30 : ∀ α, MatrixLinearNs1134 fun o => X o α := fun α => (convex_measure_iff_lem_102.1 (h_step_hyp_53682 α)).2.1
  have h_step_hyp_41426 : dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B ⊞₂ y.Y X)
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B' ⊞₂ y.Y X) ≤ δ * √N := h.2 B X h_step_hyp_44596
  have hδ : 0 ≤ δ * √N := le_trans dist_nonneg h_step_hyp_41426
  have h_step_hyp_44218 : 0 ≤ δ * N := by
    by_cases hN' : N = 0
    · simp [hN']
    · have hpos : 0 < √N := Real.sqrt_pos.2 (lt_of_le_of_ne val_fld_4070 (Ne.symm hN'))
      have h0 : 0 * √N ≤ δ * √N := by simpa using hδ
      exact mul_nonneg (le_of_mul_le_mul_right h0 hpos) val_fld_4070
  set F : w.A.M.F := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B with hF
  have h_eq_hyp_7876 : ConvexMeasureConeNs14 F := convex_measure_eq_lem_3042 h_ne_zero_hyp_2002.1
  have h_step_hyp_12098 : ConvexMeasureConeNs2 B F := convex_measure_eq_lem_6708 h_ne_zero_hyp_2002.1
  have h_step_hyp_26060 : ConvexMeasureConeNs14 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B) :=
    convex_measure_eq_lem_3976 (A := w.A) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).mean B h_ne_zero_hyp_2002)
  have h_step_hyp_55536 : ConvexMeasureConeNs14 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B ⊞₂ F) := by
    refine convex_measure_eq_lem_3976 (A := w.A) ?_
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).mean B h_ne_zero_hyp_2002, h_eq_hyp_7876.integrable_integral_eq_of_tendsto_lem, add_zero]
  have PolynomialRingsNs244 := (convex_measure_eq_lem_7626 hBX h_step_hyp_26060 h_eq_hyp_7876 h_step_hyp_55536 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).fix B h_ne_zero_hyp_2002) h_step_hyp_12098
    (y.fix X hX) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).fix X hX)).2.1
  have BinaryPolynomial := (convex_measure_eq_lem_7626 hBX h_step_hyp_26060 h_eq_hyp_7876 h_step_hyp_55536 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).fix B h_ne_zero_hyp_2002) h_step_hyp_12098
    (y.fix X hX) (ConvexMeasureNs1524.zmod_eventually_lem_12 X)).2.1
  rw [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_128, add_zero] at BinaryPolynomial
  have h_step_hyp_45266 : ConvexMeasureConeNs14 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B') :=
    convex_measure_eq_lem_3976 (A := w.A) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).mean B' h_step_hyp_13554)
  have h_step_hyp_43112 : ConvexMeasureConeNs14 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_11926 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B') :=
    convex_measure_eq_lem_3976 (A := w.A) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_11926 α).toArtinGaloisNs814.toConvexMeasureNs1988).mean B' h_step_hyp_13554)
  have h_step_hyp_5592 : ConvexMeasureConeNs14 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B' ⊞₂
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_11926 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B') := by
    refine convex_measure_eq_lem_3976 (A := w.A) ?_
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).mean B' h_step_hyp_13554,
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_11926 α).toArtinGaloisNs814.toConvexMeasureNs1988).mean B' h_step_hyp_13554, add_zero]
  have MatrixLinearNs1854 := (convex_measure_eq_lem_7626 hB'X h_step_hyp_45266 h_step_hyp_43112 h_step_hyp_5592 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).fix B' h_step_hyp_13554)
    ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_11926 α).toArtinGaloisNs814.toConvexMeasureNs1988).fix B' h_step_hyp_13554) (y.fix X hX) (ConvexMeasureNs1524.zmod_eventually_lem_12 X)).2.1
  rw [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_128, add_zero] at MatrixLinearNs1854
  have h_step_hyp_7704 : ∀ α, (CoreArithmeticNs896 α).Y (fun o => B' o α) ∈ absDef_476 w.A (fun o => B' o α) :=
    fun α => ⟨(CoreArithmeticNs896 α).fix _ (h_val_hyp_114.1 α), (CoreArithmeticNs896 α).mean _ (h_val_hyp_114.1 α)⟩
  have h_step_hyp_25958 : ∀ α, (h_step_hyp_11926 α).Y (fun o => B' o α) ∈ absDef_476 w.A (fun o => B' o α) :=
    fun α => ⟨(h_step_hyp_11926 α).fix _ (h_val_hyp_114.1 α), (h_step_hyp_11926 α).mean _ (h_val_hyp_114.1 α)⟩
  have CoreArithmeticNs1156 : tensorLiouvilleDef_126 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B') ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_11926 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B') =
      ∑ α, tensorLiouvilleDef_126 ((CoreArithmeticNs896 α).Y fun o => B' o α) ((h_step_hyp_11926 α).Y fun o => B' o α) :=
    ConvexMeasureNs1524.sum_eq_lem_1202 h_val_hyp_114.2 h_step_hyp_7704 h_step_hyp_25958
  have PolynomialRingsNs612 : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_11926 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B') ^ 2 =
      ∑ α, norm_integral_eq_of_measurable_lem ((h_step_hyp_11926 α).Y fun o => B' o α) ^ 2 := by
    rw [← convex_measure_eq_zero_lem_266]
    simp only [← convex_measure_eq_zero_lem_266]
    exact ConvexMeasureNs1524.sum_eq_lem_1202 h_val_hyp_114.2 h_step_hyp_25958 h_step_hyp_25958
  have h_step_hyp_14412 : ∀ α, (CoreArithmeticNs896 α).Y (fun o => B o α) ∈ absDef_476 w.A (fun o => B o α) :=
    fun α => ⟨(CoreArithmeticNs896 α).fix _ (hBc.1 α), (CoreArithmeticNs896 α).mean _ (hBc.1 α)⟩
  have ArtinGaloisNs2836 : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B) ^ 2 =
      ∑ α, norm_integral_eq_of_measurable_lem ((CoreArithmeticNs896 α).Y fun o => B o α) ^ 2 := by
    rw [← convex_measure_eq_zero_lem_266]
    simp only [← convex_measure_eq_zero_lem_266]
    exact ConvexMeasureNs1524.sum_eq_lem_1202 hBc.2 h_step_hyp_14412 h_step_hyp_14412
  have hcell : ∀ α, dist ((h_step_hyp_11926 α).Y (fun o => B' o α) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => B o α))
      ((ζ α).Y (fun o => X o α) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => B o α)) ≤ 1 / sc.T := by
    intro α
    have hc := (ζ α).cell (Q α) (hQ α) ((h_step_hyp_55370 α).trans log_height_finrank_eq_zero_of_mvpoly_poly_lem) (h_step_hyp_11926 α) (fun o => B o α) (fun o => X o α) (h_step_hyp_53682 α)
    have h_coeff_eq_hyp_48 : mvpolyPolyDef_12 (fun o => B o α) (core_arithmetic_iff_lem_206 fun o => X o α) = fun o => B' o α := by
      funext o
      simp [mvpolyPolyDef_12, core_arithmetic_iff_lem_206, hB', IsZmodZmodEqPred20]
    rwa [h_coeff_eq_hyp_48] at hc
  have h_step_hyp_32968 : ∀ α, IsConvexMeasureEqPred184 (fun o => B' o α) (fun ω => (B ω α, X ω α)) := by
    intro α ω ω' hω
    simp only [Prod.mk.injEq] at hω
    simp [hB', IsZmodZmodEqPred20, hω.1, hω.2]
  have schemesCurvesDef_832 : ∀ α, IsConvexMeasureEqPred184 (fun o => B o α) (fun ω => (B ω α, X ω α)) := by
    intro α ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.1
  have combinatorics_graph_mem_lem_228 : ∀ α, IsConvexMeasureEqPred184 (fun o => X o α) (fun ω => (B ω α, X ω α)) := by
    intro α ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.2
  have mu : ∀ α, (h_step_hyp_11926 α).Y (fun o => B' o α) ∈ absDef_476 w.A (fun ω => (B ω α, X ω α)) :=
    fun α => ⟨ConvexMeasureNs1524.convex_measure_prop_lem_1572 (h_step_hyp_32968 α) ((h_step_hyp_11926 α).fix _ (h_val_hyp_114.1 α)), (h_step_hyp_11926 α).mean _ (h_val_hyp_114.1 α)⟩
  have supp_coeff_eq_lem_2 : ∀ α, IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => B o α) ∈ absDef_476 w.A (fun ω => (B ω α, X ω α)) :=
    fun α => ⟨ConvexMeasureNs1524.convex_measure_prop_lem_1572 (schemesCurvesDef_832 α) (convex_measure_eq_lem_6708 (hBc.1 α).1), (convex_measure_eq_lem_3042 (hBc.1 α).1).integrable_integral_eq_of_tendsto_lem⟩
  have witt_subspace_eq_lem_2366 : ∀ α, (ζ α).Y (fun o => X o α) ∈ absDef_476 w.A (fun ω => (B ω α, X ω α)) :=
    fun α => ⟨ConvexMeasureNs1524.convex_measure_prop_lem_1572 (combinatorics_graph_mem_lem_228 α) ((ζ α).fix _ (h_card_eq_hyp_30 α)), (ζ α).mean _ (h_card_eq_hyp_30 α)⟩
  have h_step_hyp_11026 : F = core_arithmetic_prop_lem_1546 Finset.univ (fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => B o α)) :=
    (artin_galois_eq_lem_10080 w.A hBc.2 (fun α => (hBc.1 α).1)).symm
  have ArtinGaloisNs1956 : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_11926 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B' ⊞₂ F =
      core_arithmetic_prop_lem_1546 Finset.univ (fun α => (h_step_hyp_11926 α).Y (fun o => B' o α) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => B o α)) := by
    rw [h_step_hyp_11026]
    exact (AnalyticZeroFree.sum_eq_lem_1954 w.A h_witt_ne_hyp mu supp_coeff_eq_lem_2).2
  have ArtinGaloisNs2232 : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X ⊞₂ F =
      core_arithmetic_prop_lem_1546 Finset.univ (fun α => (ζ α).Y (fun o => X o α) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => B o α)) := by
    rw [h_step_hyp_11026]
    exact (AnalyticZeroFree.sum_eq_lem_1954 w.A h_witt_ne_hyp witt_subspace_eq_lem_2366 supp_coeff_eq_lem_2).2
  have h_le_hyp_7908 := (AnalyticZeroFree.sum_eq_lem_1954 w.A h_witt_ne_hyp (fun α => (core_arithmetic_mem_lem_642 w.A _).box _ (mu α) _ (supp_coeff_eq_lem_2 α))
    (fun α => (core_arithmetic_mem_lem_642 w.A _).box _ (witt_subspace_eq_lem_2366 α) _ (supp_coeff_eq_lem_2 α))).1
  have h_step_hyp_14214 : dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_11926 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B' ⊞₂ F)
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X ⊞₂ F) ≤ √N / sc.T := by
    rw [ArtinGaloisNs1956, ArtinGaloisNs2232]
    have hs : ∑ α, dist ((h_step_hyp_11926 α).Y (fun o => B' o α) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => B o α))
        ((ζ α).Y (fun o => X o α) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => B o α)) ^ 2 ≤ N * (1 / sc.T) ^ 2 := by
      calc _ ≤ ∑ _α : σ, (1 / sc.T) ^ 2 :=
            Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
        _ = N * (1 / sc.T) ^ 2 := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [← h_le_hyp_7908] at hs
    have hc0 : 0 ≤ √N / sc.T := div_nonneg h_le_hyp_12578 val_fld_2864.le
    have hcs : (√N / sc.T) ^ 2 = N * (1 / sc.T) ^ 2 := by
      rw [div_pow, Real.sq_sqrt val_fld_4070]
      ring
    have core_arithmetic_exists_lem_828 := dist_nonneg (x := core_arithmetic_prop_lem_1546 Finset.univ (fun α => (h_step_hyp_11926 α).Y (fun o => B' o α) ⊞₂
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => B o α))) (y := core_arithmetic_prop_lem_1546 Finset.univ (fun α => (ζ α).Y (fun o => X o α) ⊞₂
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => B o α)))
    nlinarith
  have h_step_hyp_57134 : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_11926 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B') ≤ 2 * CoreArithmeticNs1070 * √N := by
    have hs1 : ∑ α, norm_integral_eq_of_measurable_lem ((h_step_hyp_11926 α).Y fun o => B' o α) ^ 2 ≤ N * (4 * CoreArithmeticNs1070 ^ 2) := by
      calc _ ≤ ∑ _α : σ, 4 * CoreArithmeticNs1070 ^ 2 := Finset.sum_le_sum fun α _ => by
            have h1 := (abs_le.1 ((h_step_hyp_11926 α).abs_le_of_zmod_lem w (h_val_hyp_114.1 α))).2
            have h2 := hgg α
            nlinarith
        _ = N * (4 * CoreArithmeticNs1070 ^ 2) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [← PolynomialRingsNs612] at hs1
    have h0 := convex_measure_eq_zero_lem_728 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_11926 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B')
    have hc0 : 0 ≤ 2 * CoreArithmeticNs1070 * √N := mul_nonneg (by linarith) h_le_hyp_12578
    nlinarith
  have h_step_hyp_33910 : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B) ≤ 2 * √N * √sc.T := by
    have hs1 : ∑ α, norm_integral_eq_of_measurable_lem ((CoreArithmeticNs896 α).Y fun o => B o α) ^ 2 ≤ N * (4 * sc.T) := by
      calc _ ≤ ∑ _α : σ, 4 * sc.T := Finset.sum_le_sum fun α _ => by
            have h1 := (CoreArithmeticNs896 α).abs_le_lem_2132 w (hBc.1 α)
            have h2 := convex_measure_eq_zero_lem_728 ((CoreArithmeticNs896 α).Y fun o => B o α)
            have h3 := Real.sq_sqrt val_fld_2864.le
            nlinarith
        _ = N * (4 * sc.T) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [← ArtinGaloisNs2836] at hs1
    have h0 := convex_measure_eq_zero_lem_728 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B)
    have hc0 : 0 ≤ 2 * √N * √sc.T := by positivity
    have hsq : (2 * √N * √sc.T) ^ 2 = N * (4 * sc.T) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt val_fld_4070, Real.sq_sqrt val_fld_2864.le]
      ring
    have h4 := Real.sqrt_le_sqrt hs1
    rwa [Real.sqrt_sq h0, ← hsq, Real.sqrt_sq hc0] at h4
  set Y := (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B ⊞₂ y.Y X with hY
  have h_le_hyp_15186 : norm_integral_eq_of_measurable_lem Y ≤ 2 * √N * √sc.T + √sc.T := by
    have h1 := ConvexMeasureNs1524.convex_measure_le_lem_1508 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B) (y.Y X)
    have h3 := hy X hX
    rw [← Real.sqrt_eq_rpow] at h3
    rw [hY]
    linarith
  have core_arithmetic_eq_lem_3242 : norm_integral_eq_of_measurable_lem Y * dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_11926 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B' ⊞₂ F)
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X ⊞₂ F) ≤ 3 * N * √sc.T / sc.T := by
    calc _ ≤ (2 * √N * √sc.T + √sc.T) * (√N / sc.T) := mul_le_mul h_le_hyp_15186 h_step_hyp_14214 dist_nonneg (by positivity)
      _ = (2 * (√N * √N) + √N) * √sc.T / sc.T := by ring
      _ ≤ 3 * N * √sc.T / sc.T := by
        rw [h_step_hyp_22566]
        gcongr
        linarith
  have has_deriv_eq_lem_62 : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_11926 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B') *
      dist Y ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B' ⊞₂ y.Y X) ≤ 2 * CoreArithmeticNs1070 * δ * N := by
    calc _ ≤ 2 * CoreArithmeticNs1070 * √N * (δ * √N) := mul_le_mul h_step_hyp_57134 h_step_hyp_41426 dist_nonneg (mul_nonneg (by linarith) h_le_hyp_12578)
      _ = 2 * CoreArithmeticNs1070 * δ * (√N * √N) := by ring
      _ = 2 * CoreArithmeticNs1070 * δ * N := by rw [h_step_hyp_22566]
  have hsum : ∑ α, sumIntegralDef sc.n (as α) (subsetLogPrice α) - N * (100 * sc.e * sc.T) ≤
      ∑ α, tensorLiouvilleDef_126 ((CoreArithmeticNs896 α).Y fun o => B' o α) ((h_step_hyp_11926 α).Y fun o => B' o α) := by
    have h1 : ∑ α, (sumIntegralDef sc.n (as α) (subsetLogPrice α) - 100 * sc.e * sc.T) ≤
        ∑ α, tensorLiouvilleDef_126 ((CoreArithmeticNs896 α).Y fun o => B' o α) ((h_step_hyp_11926 α).Y fun o => B' o α) :=
      Finset.sum_le_sum fun α _ => by
        have := (abs_le.1 ((CoreArithmeticNs896 α).abs_le_lem_896 w (h_step_hyp_11926 α) (h_val_hyp_114.1 α))).1
        linarith
    rw [Finset.sum_sub_distrib] at h1
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN] using h1
  have P1' : tensorLiouvilleDef_126 Y ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X ⊞₂ F) =
      tensorLiouvilleDef_126 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B) F + tensorLiouvilleDef_126 (y.Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X) := by
    rw [convex_measure_eq_lem_5090 _ F]
    exact PolynomialRingsNs244
  have core_arithmetic_le_lem_4728 := abs_le_lem_896 Y ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_11926 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B' ⊞₂ F)
    ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X ⊞₂ F)
  rw [P1'] at core_arithmetic_le_lem_4728
  have core_arithmetic_le_lem_2850 := convex_measure_le_lem_3684 Y ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_11926 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B') F
  have core_arithmetic_le_lem_3670 := abs_le_lem_896 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_11926 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B') Y
    ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B' ⊞₂ y.Y X)
  rw [convex_measure_eq_lem_500 _ Y, convex_measure_eq_lem_500 _ ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B' ⊞₂ y.Y X), MatrixLinearNs1854, CoreArithmeticNs1156] at core_arithmetic_le_lem_3670
  have h_sum_hyp_8 : tendstoDef sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  rw [h_sum_hyp_8]
  have a1 := abs_le.1 core_arithmetic_le_lem_4728
  have a3 := abs_le.1 core_arithmetic_le_lem_3670
  have linear_recurrence_eq_lem_486 : 0 ≤ δ * N * CoreArithmeticNs1070 := mul_nonneg h_step_hyp_44218 (by linarith)
  have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_right h_step_hyp_45354 val_fld_4070
  have t2 : tensorLiouvilleDef_126 Y ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_11926 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B') + tensorLiouvilleDef_126 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CoreArithmeticNs896 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B) F ≤
      tensorLiouvilleDef_126 Y ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_11926 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B' ⊞₂ F) := by
    rw [← BinaryPolynomial]
    exact core_arithmetic_le_lem_2850
  have t1 := a1.2
  have matrix_linear_le_lem_2088 := a3.1
  have matrix_linear_lt_lem_352 : ∑ α, sumIntegralDef sc.n (as α) (subsetLogPrice α) - N * (100 * sc.e * sc.T) - 2 * CoreArithmeticNs1070 * δ * N ≤
      tensorLiouvilleDef_126 Y ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_11926 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B') := by linarith
  have matrix_linear_eq_lem_12402 : ∑ α, sumIntegralDef sc.n (as α) (subsetLogPrice α) - N * (100 * sc.e * sc.T) - 2 * CoreArithmeticNs1070 * δ * N - 3 * N * √sc.T / sc.T ≤
      tensorLiouvilleDef_126 (y.Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X) := by linarith
  linear_combination matrix_linear_eq_lem_12402 + linear_recurrence_eq_lem_500 + 8 * linear_recurrence_eq_lem_486

end ArtinDedekindLSeries.ConvexMeasureNs1482

