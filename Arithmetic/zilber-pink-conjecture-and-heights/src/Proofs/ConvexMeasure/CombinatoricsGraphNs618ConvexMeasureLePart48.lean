module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CardZmodLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart6
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

theorem convex_measure_le_of_log_zmod_lem_4 {m : ℕ} [NeZero m] {D : towerBound → ZMod m} (hD : Loc D) {τ₀ τ T : ℝ}
    (hpr : card_abs_prod_le_lem (fun ω => D ω ≠ 0) ≤ τ₀ + 2 * τ) (h_le_hyp_10232 : 0 ≤ τ₀) (h_step_hyp_15398 : τ₀ ≤ 1 / 4) (h_le_hyp_8702 : 0 ≤ τ)
    (hτ : τ ≤ 1 / 100) (hm : Real.log m ≤ T) : √(H D) ≤ coreArithmeticDef_620 (2 * τ₀ + 2 * τ) T := by
  unfold coreArithmeticDef_620
  apply Real.sqrt_le_sqrt
  have hF := log_card_ne_lem_2 hD (0 : ZMod m)
  rw [ZMod.card] at hF
  set t := card_abs_prod_le_lem fun ω => D ω ≠ 0 with ht
  have matrix_linear_exists_lem_1318 : 0 ≤ t := ConvexMeasureNs72.convex_measure_le_lem_3616 _
  have hm0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m))
  have h_step_hyp_27254 : Real.binEntropy t ≤ Real.binEntropy (2 * τ₀ + 2 * τ) := by
    by_cases h : 2 * τ₀ + 2 * τ ≤ 1 / 2
    · exact Real.binEntropy_strictMonoOn.monotoneOn ⟨matrix_linear_exists_lem_1318, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩
        (by linarith)
    · rw [← Real.binEntropy_one_sub (2 * τ₀ + 2 * τ)]
      exact Real.binEntropy_strictMonoOn.monotoneOn ⟨matrix_linear_exists_lem_1318, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩
        (by linarith)
  have diff_on_diff_exists_lem_8 : t * Real.log m ≤ (2 * τ₀ + 2 * τ) * T := by
    have h1 : t * Real.log m ≤ (2 * τ₀ + 2 * τ) * Real.log m := mul_le_mul_of_nonneg_right (by linarith) hm0
    have h2 : (2 * τ₀ + 2 * τ) * Real.log m ≤ (2 * τ₀ + 2 * τ) * T := mul_le_mul_of_nonneg_left hm (by linarith)
    linarith
  linarith

theorem convex_measure_le_lem_66 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (x x' y : X) :
    tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x' y ≤ dist x x' * norm_integral_eq_of_measurable_lem y := by
  have h := CoreArithmeticNs2318.convex_measure_le_lem_486 x x' y 0
  rw [CoreArithmeticNs2318.convex_measure_eq_zero_lem_128, CoreArithmeticNs2318.convex_measure_eq_zero_lem_128] at h
  unfold norm_integral_eq_of_measurable_lem
  linarith

variable (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364}

theorem CombinatoricsGraphNs232.artin_galois_prop_lem_2756 {q val_fld_1148 : ℕ} [NeZero q] [NeZero val_fld_1148] {b a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q b)
    (CoreArithmeticNs896 : w.ConvexMeasureNs1206 sc val_fld_1148 a) {Z X : towerBound → ZMod q} {U₀ : towerBound → ZMod val_fld_1148} (hZU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z U₀)) (hX : MatrixLinearNs1134 X)
    {τ₀ : ℝ} (h_le_hyp_10232 : 0 ≤ τ₀) (h_step_hyp_15398 : τ₀ ≤ 1 / 4) (h_step_hyp_10780 : card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 X ω ≠ core_arithmetic_iff_lem_206 Z ω + core_arithmetic_iff_lem_206 U₀ ω) ≤ τ₀)
    {wittSubspaceDef_750 core_arithmetic_prop_lem_288 wz : w.A.M.F} (hda : dist wittSubspaceDef_750 (CoreArithmeticNs896.Y U₀) ≤ sc.e)
    (h_step_hyp_41720 : dist wz (CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ≤ 3 * sc.e) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (h1 : ∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), ConvexMeasureNs634 sc.τ E (core_arithmetic_iff_lem_206 X) →
      dist (w.A.primeDef_126 P (J.Y X)) (w.cone_2 P sc.n b E) ≤ sc.e)
    (h2 : ∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), ConvexMeasureNs634 sc.τ E (core_arithmetic_iff_lem_206 U₀) →
      dist (w.A.primeDef_126 P (CoreArithmeticNs896.Y U₀)) (w.cone_2 P sc.n a E) ≤ sc.e)
    (h3 : dist (w.A.primeDef_126 P wz) (w.A.primeDef_126 P wittSubspaceDef_750 ⊞₂ w.A.primeDef_126 P core_arithmetic_prop_lem_288) ≤ sc.e)
    (h4 : dist (w.A.primeDef_126 P core_arithmetic_prop_lem_288) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ≤ sc.e) :
    dist (w.A.primeDef_126 P (J.Y X)) (w.A.primeDef_126 P (CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z)) ^ 2 ≤
      norm_integral_eq_of_measurable_lem (J.Y X) ^ 2 + norm_integral_eq_of_measurable_lem (CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ^ 2 - 2 * sumIntegralDef sc.n b a +
        2 * (sc.e * norm_integral_eq_of_measurable_lem (CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) +
          (7 * sc.e + 4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T) * (norm_integral_eq_of_measurable_lem (J.Y X) + sc.e)) := by
  obtain ⟨h_step_hyp_21332, h_eq_hyp_734, h_step_hyp_5136⟩ := convex_measure_iff_lem_102.1 hZU
  have IsConvexMeasureExistsPred82 : Loc Z := h_step_hyp_21332.1
  have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h7 := sc.ω.prop_fld_2172 P hP
  have hlo : sc.lo ≤ (P : ℝ) := (sc.computable_exists_lem_38 P hP).1
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_mem_hyp_3346 : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 h_step_hyp_49020 _
  have hτ := sc.core_arithmetic_lt_lem_244
  have h_mem_hyp_2608 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_mem_hyp_3346
  obtain ⟨IsArtinGaloisExistsPred496, h_step_hyp_42726⟩ := prime_exists_lem_16 (m := (P : ℕ) ^ sc.n) hX
  have h_le_hyp_11712 : ConvexMeasureNs634 sc.τ IsArtinGaloisExistsPred496 (core_arithmetic_iff_lem_206 X) := h_step_hyp_42726.mono (by
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ hq]
    have := J.hat
    nlinarith)
  obtain ⟨mvpolyPolySuppDef_14, h_le_hyp_642, h_step_hyp_21798⟩ := convex_measure_ne_lem_66 (m := (P : ℕ) ^ sc.n) hZU
  have h_step_hyp_27048 : ConvexMeasureNs634 sc.τ mvpolyPolySuppDef_14 (core_arithmetic_iff_lem_206 U₀) := h_le_hyp_642.mono (by
    have hq : (0 : ℝ) < val_fld_1148 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne val_fld_1148)
    rw [div_le_iff₀ hq]
    have := CoreArithmeticNs896.hat
    nlinarith)
  set κ : ZMod q → ZMod ((P : ℕ) ^ sc.n) := fun c => ((c.val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) with hκ
  have h_eq_hyp_9734 : IsConvexMeasureEqPred184 (fun ω => κ (Z ω)) Z := fun ω ω' h => by simp only [h]
  have h_step_hyp_15436 : MatrixLinearNs1134 fun ω => mvpolyPolySuppDef_14 ω + κ (Z ω) := (ConvexMeasureNs506.shift h_step_hyp_27048.1 h_step_hyp_21798 h_eq_hyp_9734).1
  have h_coeff_eq_hyp_48 := w.convex_measure_le_of_prime_zmod_lem P h7 CoreArithmeticNs896.convex_measure_eq_lem_2594 CoreArithmeticNs896.le_one IsConvexMeasureExistsPred82 κ h_step_hyp_27048.1 h_step_hyp_21798 h_le_hyp_11712.1 h_step_hyp_15436
  have h_step_hyp_19608 : Loc fun ω => mvpolyPolySuppDef_14 ω + κ (Z ω) - IsArtinGaloisExistsPred496 ω :=
    ConvexMeasureNs72.convex_measure_eq_lem_6678 (ConvexMeasureNs72.convex_measure_eq_lem_6678 h_step_hyp_27048.1.1 IsConvexMeasureExistsPred82 fun u z => u + κ z) h_le_hyp_11712.1.1 fun u v => u - v
  have hpr : card_abs_prod_le_lem (fun ω => mvpolyPolySuppDef_14 ω + κ (Z ω) - IsArtinGaloisExistsPred496 ω ≠ 0) ≤ τ₀ + 2 * sc.τ := by
    have hA : card_abs_prod_le_lem (fun ω => mvpolyPolySuppDef_14 ω + κ (Z ω) - IsArtinGaloisExistsPred496 ω ≠ 0) ≤ card_abs_prod_le_lem (fun ω => mvpolyPolySuppDef_14 ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 U₀) ω) +
        card_abs_prod_le_lem (fun ω => IsArtinGaloisExistsPred496 ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X) ω ∨ core_arithmetic_iff_lem_206 X ω ≠ core_arithmetic_iff_lem_206 Z ω + core_arithmetic_iff_lem_206 U₀ ω) := by
      apply ConvexMeasureNs72.convex_measure_le_lem_1206
      intro ω hB hC
      push Not at hB hC ⊢
      rw [hB, hC.1]
      simp only [matrixLinearDef_666, hκ, core_arithmetic_iff_lem_206] at hC ⊢
      rw [hC.2]
      push_cast
      ring
    have hC : card_abs_prod_le_lem (fun ω => IsArtinGaloisExistsPred496 ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X) ω ∨ core_arithmetic_iff_lem_206 X ω ≠ core_arithmetic_iff_lem_206 Z ω + core_arithmetic_iff_lem_206 U₀ ω) ≤
        card_abs_prod_le_lem (fun ω => IsArtinGaloisExistsPred496 ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X) ω) + card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 X ω ≠ core_arithmetic_iff_lem_206 Z ω + core_arithmetic_iff_lem_206 U₀ ω) := by
      apply ConvexMeasureNs72.convex_measure_le_lem_1206
      intro ω hB hC' h
      rcases h with h | h
      · exact hB h
      · exact hC' h
    linarith [h_step_hyp_27048.2, h_le_hyp_11712.2]
  have h_log_le_hyp_546 : Real.log (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.T := by
    push_cast
    rw [Real.log_pow]
    have h_eq_hyp_1020 : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by exact_mod_cast P.2.pos) h_step_hyp_49020
    have := sc.log_le_fld_60
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have he1 : sc.e ≤ 1 / 100 := sc.tot_deg_le_lem_36.trans (one_div_le_one_div_of_le (by norm_num) sc.artin_galois_le_lem_1846)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.prop_fld_2020
    have he0 := sc.polynomial_rings_lt_lem_40
    have hT := sc.artin_galois_le_lem_1846
    have h_eq_hyp_8490 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_eq_hyp_8490 (by norm_num)
    have h_eq_hyp_9622 : sc.e / sc.T ≤ sc.e := div_le_self he0.le (by linarith)
    linarith
  have h_step_hyp_30140 := convex_measure_le_of_log_zmod_lem_4 h_step_hyp_19608 hpr h_le_hyp_10232 h_step_hyp_15398 hτ.le hτ1 h_log_le_hyp_546
  set IsCoreArithmeticLtPred24 := w.cone_2 P sc.n b IsArtinGaloisExistsPred496
  set mvpolyPolyMatrixDef_106 := w.cone_2 P sc.n a IsArtinGaloisExistsPred496 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z
  have hG : sumIntegralDef sc.n b a ≤ tensorLiouvilleDef_126 IsCoreArithmeticLtPred24 mvpolyPolyMatrixDef_106 :=
    w.convex_measure_le_of_prime_zmod_lem_6 P h7 (by exact_mod_cast hlo) CoreArithmeticNs896.convex_measure_eq_lem_2594 J.convex_measure_eq_lem_2594 CoreArithmeticNs896.supp J.supp h_le_hyp_11712.1 IsConvexMeasureExistsPred82
  set u := w.A.primeDef_126 P (J.Y X)
  set v := w.A.primeDef_126 P (CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z)
  have hu : dist u IsCoreArithmeticLtPred24 ≤ sc.e := h1 IsArtinGaloisExistsPred496 h_le_hyp_11712
  have core_arithmetic_eq_lem_15176 : dist v mvpolyPolyMatrixDef_106 ≤ 7 * sc.e + 4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have d1 : dist v (w.A.primeDef_126 P wz) ≤ 3 * sc.e := (w.core_arithmetic_le_of_prime_lem_46 P _ _).trans (by rw [dist_comm]; exact h_step_hyp_41720)
    have d2 : dist (w.A.primeDef_126 P wittSubspaceDef_750) (w.cone_2 P sc.n a mvpolyPolySuppDef_14) ≤ 2 * sc.e := by
      have := (w.core_arithmetic_le_of_prime_lem_46 P wittSubspaceDef_750 (CoreArithmeticNs896.Y U₀)).trans hda
      have := h2 mvpolyPolySuppDef_14 h_step_hyp_27048
      linarith [dist_triangle (w.A.primeDef_126 P wittSubspaceDef_750) (w.A.primeDef_126 P (CoreArithmeticNs896.Y U₀)) (w.cone_2 P sc.n a mvpolyPolySuppDef_14)]
    have d3 : dist (w.A.primeDef_126 P wittSubspaceDef_750 ⊞₂ w.A.primeDef_126 P core_arithmetic_prop_lem_288) (w.cone_2 P sc.n a mvpolyPolySuppDef_14 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ≤ 3 * sc.e := by
      have := CoreArithmeticNs2318.convex_measure_eq_lem_7224 (w.A.primeDef_126 P wittSubspaceDef_750) (w.A.primeDef_126 P core_arithmetic_prop_lem_288) (w.cone_2 P sc.n a mvpolyPolySuppDef_14) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
      linarith
    have core_arithmetic_le_lem_3474 : dist (w.cone_2 P sc.n a mvpolyPolySuppDef_14 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) mvpolyPolyMatrixDef_106 ≤ 4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
      linarith
    linarith [dist_triangle v (w.A.primeDef_126 P wz) (w.A.primeDef_126 P wittSubspaceDef_750 ⊞₂ w.A.primeDef_126 P core_arithmetic_prop_lem_288),
      dist_triangle v (w.A.primeDef_126 P wittSubspaceDef_750 ⊞₂ w.A.primeDef_126 P core_arithmetic_prop_lem_288) (w.cone_2 P sc.n a mvpolyPolySuppDef_14 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z),
      dist_triangle v (w.cone_2 P sc.n a mvpolyPolySuppDef_14 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) mvpolyPolyMatrixDef_106]
  have h_eq_hyp_2426 : norm_integral_eq_of_measurable_lem u = norm_integral_eq_of_measurable_lem (J.Y X) := MatrixLinearNs110.convex_measure_eq_lem_3584 P _
  have h_eq_hyp_8556 : norm_integral_eq_of_measurable_lem v = norm_integral_eq_of_measurable_lem (CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) := MatrixLinearNs110.convex_measure_eq_lem_3584 P _
  have h_le_hyp_7564 : norm_integral_eq_of_measurable_lem IsCoreArithmeticLtPred24 ≤ norm_integral_eq_of_measurable_lem (J.Y X) + sc.e := by
    have := dist_triangle IsCoreArithmeticLtPred24 u 0
    unfold norm_integral_eq_of_measurable_lem at h_eq_hyp_2426 ⊢
    rw [dist_comm] at hu
    linarith
  have core_arithmetic_le_lem_4728 : tensorLiouvilleDef_126 IsCoreArithmeticLtPred24 v - tensorLiouvilleDef_126 u v ≤ dist IsCoreArithmeticLtPred24 u * norm_integral_eq_of_measurable_lem v := convex_measure_le_lem_66 IsCoreArithmeticLtPred24 u v
  have core_arithmetic_le_lem_2850 : tensorLiouvilleDef_126 mvpolyPolyMatrixDef_106 IsCoreArithmeticLtPred24 - tensorLiouvilleDef_126 v IsCoreArithmeticLtPred24 ≤ dist mvpolyPolyMatrixDef_106 v * norm_integral_eq_of_measurable_lem IsCoreArithmeticLtPred24 := convex_measure_le_lem_66 mvpolyPolyMatrixDef_106 v IsCoreArithmeticLtPred24
  rw [CoreArithmeticNs2318.convex_measure_eq_lem_500 mvpolyPolyMatrixDef_106 IsCoreArithmeticLtPred24, CoreArithmeticNs2318.convex_measure_eq_lem_500 v IsCoreArithmeticLtPred24] at core_arithmetic_le_lem_2850
  have p1 : dist IsCoreArithmeticLtPred24 u * norm_integral_eq_of_measurable_lem v ≤ sc.e * norm_integral_eq_of_measurable_lem (CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) := by
    rw [h_eq_hyp_8556, dist_comm]
    exact mul_le_mul_of_nonneg_right hu (by unfold norm_integral_eq_of_measurable_lem; exact dist_nonneg)
  have p2 : dist mvpolyPolyMatrixDef_106 v * norm_integral_eq_of_measurable_lem IsCoreArithmeticLtPred24 ≤ (7 * sc.e + 4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T) * (norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) := by
    rw [dist_comm]
    exact mul_le_mul core_arithmetic_eq_lem_15176 h_le_hyp_7564 (by unfold norm_integral_eq_of_measurable_lem; exact dist_nonneg) (by linarith [dist_nonneg (x := v) (y := mvpolyPolyMatrixDef_106)])
  have hd : dist u v ^ 2 = norm_integral_eq_of_measurable_lem u ^ 2 + norm_integral_eq_of_measurable_lem v ^ 2 - 2 * tensorLiouvilleDef_126 u v := by unfold tensorLiouvilleDef_126; ring
  rw [hd, h_eq_hyp_2426, h_eq_hyp_8556]
  linarith

end AnalyticZeroFree
