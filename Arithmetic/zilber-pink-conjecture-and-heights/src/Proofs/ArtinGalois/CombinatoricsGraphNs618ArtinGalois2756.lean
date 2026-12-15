module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart7
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardZmodNe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArtinGaloisExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart48

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364}

theorem artin_galois_prop_lem_2756 {β : L ≃ₐ[ℚ] L} {q val_fld_1148 : ℕ} [NeZero q] [NeZero val_fld_1148] {b a : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc β q b) (CoreArithmeticNs896 : w.ConvexMeasureNs1206 sc β val_fld_1148 a) {Z X : towerBound → convexMeasureDef_696 w.D q} {U₀ : towerBound → convexMeasureDef_696 w.D val_fld_1148}
    (hZU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z U₀)) (hX : MatrixLinearNs1134 X) {τ₀ : ℝ} (h_le_hyp_10232 : 0 ≤ τ₀) (h_step_hyp_15398 : τ₀ ≤ 1 / 4)
    (h_step_hyp_10780 : card_abs_prod_le_lem (fun ω => w.artinGaloisDef_1058 β X ω ≠ w.artinGaloisDef_1058 β Z ω + w.artinGaloisDef_1058 β U₀ ω) ≤ τ₀)
    {wittSubspaceDef_750 core_arithmetic_prop_lem_288 wz : w.W.M.F} (hda : dist wittSubspaceDef_750 (CoreArithmeticNs896.Y U₀) ≤ sc.e)
    (h_step_hyp_41720 : dist wz (CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ 3 * sc.e) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (h1 : ∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), w.ConvexMeasureNs1418 P sc.n sc.τ E (w.artinGaloisDef_1058 β X) →
      dist (w.zmodZmodDef P (J.Y X)) (w.combinatoricsGraphDef_32.cone_2 P sc.n b E) ≤ sc.e)
    (h2 : ∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), w.ConvexMeasureNs1418 P sc.n sc.τ E (w.artinGaloisDef_1058 β U₀) →
      dist (w.zmodZmodDef P (CoreArithmeticNs896.Y U₀)) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) ≤ sc.e)
    (h3 : dist (w.zmodZmodDef P wz) (w.zmodZmodDef P wittSubspaceDef_750 ⊞₂ w.zmodZmodDef P core_arithmetic_prop_lem_288) ≤ sc.e)
    (h4 : dist (w.zmodZmodDef P core_arithmetic_prop_lem_288) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ≤ sc.e) :
    dist (w.zmodZmodDef P (J.Y X)) (w.zmodZmodDef P (CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z)) ^ 2 ≤
      norm_integral_eq_of_measurable_lem (J.Y X) ^ 2 + norm_integral_eq_of_measurable_lem (CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) ^ 2 - 2 * sumIntegralDef sc.n b a +
        2 * (sc.e * norm_integral_eq_of_measurable_lem (CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) +
          (7 * sc.e + 4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T) * (norm_integral_eq_of_measurable_lem (J.Y X) + sc.e)) := by
  obtain ⟨h_step_hyp_21332, h_eq_hyp_734, h_step_hyp_5136⟩ := convex_measure_iff_lem_102.1 hZU
  have IsConvexMeasureExistsPred82 : Loc Z := h_step_hyp_21332.1
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := J.artin_galois_le_lem_506 hP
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
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hrd : ∀ a, w.matrix_linear_exists_lem_470 P sc.n a = w.prime_zmod_mem_fld P hSp sc.n a := fun a => w.matrix_eq_lem_658 hSp sc.n a
  obtain ⟨IsArtinGaloisExistsPred496, h_step_hyp_42726⟩ := w.prime_exists_lem_16 hSp (n := sc.n) (β := β) hX
  have h_le_hyp_11712 : w.ConvexMeasureNs1418 P sc.n sc.τ IsArtinGaloisExistsPred496 (w.artinGaloisDef_1058 β X) := h_step_hyp_42726.mono (by
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ hq]
    have := J.hat
    nlinarith)
  have hρ : ∃ j, IsUnit (w.prime_zmod_mem_fld P hSp sc.n (w.matrix_linear_eq_of_mvpoly_poly_lem β j)) := by
    obtain ⟨j, hj⟩ := w.artin_galois_exists_of_prime_zmod_lem hSp β sc.n
    exact ⟨j, by rwa [hrd] at hj⟩
  have he1 : sc.e ≤ 1 / 100 := sc.tot_deg_le_lem_36.trans (one_div_le_one_div_of_le (by norm_num) sc.artin_galois_le_lem_1846)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.prop_fld_2020
    have he0 := sc.polynomial_rings_lt_lem_40
    have hT := sc.artin_galois_le_lem_1846
    have h_eq_hyp_8490 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_eq_hyp_8490 (by norm_num)
    have h_eq_hyp_9622 : sc.e / sc.T ≤ sc.e := div_le_self he0.le (by linarith)
    linarith
  have h_mem_hyp_3974 : (0 : ℝ) < val_fld_1148 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne val_fld_1148)
  have h_le_hyp_8534 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * val_fld_1148 := by
    have := CoreArithmeticNs896.hat
    nlinarith
  have matrix_linear_iff_lem_194 : (P : ℕ) ^ sc.n ≤ val_fld_1148 := by
    have h_le_hyp_11068 : sc.τ ≤ 1 := by linarith
    have : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ val_fld_1148 := by nlinarith
    exact_mod_cast this
  obtain ⟨mvpolyPolySuppDef_14, h_step_hyp_19180, h_step_hyp_21798, h_step_hyp_8876⟩ :=
    AnalyticZeroFree.Field.zmod_ne_lem_74 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (w.prime_zmod_mem_fld P hSp sc.n) hρ h_eq_hyp_734 IsConvexMeasureExistsPred82 h_step_hyp_5136.symm matrix_linear_iff_lem_194
  have h_step_hyp_27048 : w.ConvexMeasureNs1418 P sc.n sc.τ mvpolyPolySuppDef_14 (w.artinGaloisDef_1058 β U₀) := by
    refine ⟨h_step_hyp_19180, ?_⟩
    simp only [hrd]
    refine h_step_hyp_8876.trans ?_
    rw [div_le_iff₀ h_mem_hyp_3974]
    exact h_le_hyp_8534
  set κ : convexMeasureDef_696 w.D q → ZMod ((P : ℕ) ^ sc.n) := fun c => w.matrix_linear_exists_lem_470 P sc.n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) c) with hκ
  have h_eq_hyp_9734 : IsConvexMeasureEqPred184 (fun ω => κ (Z ω)) Z := fun ω ω' h => by simp only [h]
  have h_step_hyp_15436 : MatrixLinearNs1134 fun ω => mvpolyPolySuppDef_14 ω + κ (Z ω) := (ConvexMeasureNs506.shift h_step_hyp_27048.1 h_step_hyp_21798 h_eq_hyp_9734).1
  have h_coeff_eq_hyp_48 := w.combinatoricsGraphDef_32.convex_measure_le_of_prime_zmod_lem P h7 CoreArithmeticNs896.convex_measure_eq_lem_2594 CoreArithmeticNs896.le_one IsConvexMeasureExistsPred82 κ h_step_hyp_27048.1 h_step_hyp_21798 h_le_hyp_11712.1 h_step_hyp_15436
  have h_step_hyp_19608 : Loc fun ω => mvpolyPolySuppDef_14 ω + κ (Z ω) - IsArtinGaloisExistsPred496 ω :=
    ConvexMeasureNs72.convex_measure_eq_lem_6678 (ConvexMeasureNs72.convex_measure_eq_lem_6678 h_step_hyp_27048.1.1 IsConvexMeasureExistsPred82 fun u z => u + κ z) h_le_hyp_11712.1.1 fun u v => u - v
  have hpr : card_abs_prod_le_lem (fun ω => mvpolyPolySuppDef_14 ω + κ (Z ω) - IsArtinGaloisExistsPred496 ω ≠ 0) ≤ τ₀ + 2 * sc.τ := by
    have hA : card_abs_prod_le_lem (fun ω => mvpolyPolySuppDef_14 ω + κ (Z ω) - IsArtinGaloisExistsPred496 ω ≠ 0) ≤ card_abs_prod_le_lem (fun ω => mvpolyPolySuppDef_14 ω ≠ w.matrix_linear_exists_lem_470 P sc.n (w.artinGaloisDef_1058 β U₀ ω)) +
        card_abs_prod_le_lem (fun ω => IsArtinGaloisExistsPred496 ω ≠ w.matrix_linear_exists_lem_470 P sc.n (w.artinGaloisDef_1058 β X ω) ∨ w.artinGaloisDef_1058 β X ω ≠ w.artinGaloisDef_1058 β Z ω + w.artinGaloisDef_1058 β U₀ ω) := by
      apply ConvexMeasureNs72.convex_measure_le_lem_1206
      intro ω hB hC
      push Not at hB hC ⊢
      rw [hB, hC.1, hC.2, map_add]
      simp only [hκ, CombinatoricsGraphNs232.artinGaloisDef_1058]
      abel
    have hC : card_abs_prod_le_lem (fun ω => IsArtinGaloisExistsPred496 ω ≠ w.matrix_linear_exists_lem_470 P sc.n (w.artinGaloisDef_1058 β X ω) ∨ w.artinGaloisDef_1058 β X ω ≠ w.artinGaloisDef_1058 β Z ω + w.artinGaloisDef_1058 β U₀ ω) ≤
        card_abs_prod_le_lem (fun ω => IsArtinGaloisExistsPred496 ω ≠ w.matrix_linear_exists_lem_470 P sc.n (w.artinGaloisDef_1058 β X ω)) + card_abs_prod_le_lem (fun ω => w.artinGaloisDef_1058 β X ω ≠ w.artinGaloisDef_1058 β Z ω + w.artinGaloisDef_1058 β U₀ ω) := by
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
  have h_step_hyp_30140 := convex_measure_le_of_log_zmod_lem_4 h_step_hyp_19608 hpr h_le_hyp_10232 h_step_hyp_15398 hτ.le hτ1 h_log_le_hyp_546
  set IsCoreArithmeticLtPred24 : (w.A.res P).M.F := w.combinatoricsGraphDef_32.cone_2 P sc.n b IsArtinGaloisExistsPred496
  set mvpolyPolyMatrixDef_106 : (w.A.res P).M.F := w.combinatoricsGraphDef_32.cone_2 P sc.n a IsArtinGaloisExistsPred496 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z
  set h_le_hyp_6934 : (w.A.res P).M.F := w.combinatoricsGraphDef_32.cone_2 P sc.n a mvpolyPolySuppDef_14
  have hG : sumIntegralDef sc.n b a ≤ tensorLiouvilleDef_126 IsCoreArithmeticLtPred24 mvpolyPolyMatrixDef_106 :=
    w.combinatoricsGraphDef_32.convex_measure_le_of_prime_zmod_lem_6 P h7 (by exact_mod_cast hlo) CoreArithmeticNs896.convex_measure_eq_lem_2594 J.convex_measure_eq_lem_2594 CoreArithmeticNs896.supp J.supp h_le_hyp_11712.1 IsConvexMeasureExistsPred82
  set u := w.zmodZmodDef P (J.Y X)
  set v := w.zmodZmodDef P (CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z)
  have hu : dist u IsCoreArithmeticLtPred24 ≤ sc.e := h1 IsArtinGaloisExistsPred496 h_le_hyp_11712
  have core_arithmetic_eq_lem_15176 : dist v mvpolyPolyMatrixDef_106 ≤ 7 * sc.e + 4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have d1 : dist v (w.zmodZmodDef P wz) ≤ 3 * sc.e := (w.prime_le_lem_62 P _ _).trans (by rw [dist_comm]; exact h_step_hyp_41720)
    have d2 : dist (w.zmodZmodDef P wittSubspaceDef_750) (h_le_hyp_6934) ≤ 2 * sc.e := by
      have := (w.prime_le_lem_62 P wittSubspaceDef_750 (CoreArithmeticNs896.Y U₀)).trans hda
      have := h2 mvpolyPolySuppDef_14 h_step_hyp_27048
      linarith [dist_triangle (w.zmodZmodDef P wittSubspaceDef_750) (w.zmodZmodDef P (CoreArithmeticNs896.Y U₀)) (h_le_hyp_6934)]
    have d3 : dist (w.zmodZmodDef P wittSubspaceDef_750 ⊞₂ w.zmodZmodDef P core_arithmetic_prop_lem_288) (h_le_hyp_6934 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ≤ 3 * sc.e := by
      have := CoreArithmeticNs2318.convex_measure_eq_lem_7224 (w.zmodZmodDef P wittSubspaceDef_750) (w.zmodZmodDef P core_arithmetic_prop_lem_288) (h_le_hyp_6934) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
      linarith
    have core_arithmetic_le_lem_3474 : dist (h_le_hyp_6934 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) mvpolyPolyMatrixDef_106 ≤ 4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T :=
      h_coeff_eq_hyp_48.trans (by linarith [h_step_hyp_30140])
    have t1 := dist_triangle v (w.zmodZmodDef P wz) (w.zmodZmodDef P wittSubspaceDef_750 ⊞₂ w.zmodZmodDef P core_arithmetic_prop_lem_288)
    have t2 := dist_triangle v (w.zmodZmodDef P wittSubspaceDef_750 ⊞₂ w.zmodZmodDef P core_arithmetic_prop_lem_288) (h_le_hyp_6934 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
    have matrix_linear_le_lem_2088 : dist v mvpolyPolyMatrixDef_106 ≤ dist v (h_le_hyp_6934 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) +
        dist (h_le_hyp_6934 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) mvpolyPolyMatrixDef_106 := dist_triangle _ _ _
    linarith
  have h_eq_hyp_2426 : norm_integral_eq_of_measurable_lem u = norm_integral_eq_of_measurable_lem (J.Y X) := (w.artin_galois_eq_lem_10470 hSp _).2
  have h_eq_hyp_8556 : norm_integral_eq_of_measurable_lem v = norm_integral_eq_of_measurable_lem (CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) := (w.artin_galois_eq_lem_10470 hSp _).2
  have h_le_hyp_7564 : norm_integral_eq_of_measurable_lem IsCoreArithmeticLtPred24 ≤ norm_integral_eq_of_measurable_lem (J.Y X) + sc.e := by
    have := dist_triangle IsCoreArithmeticLtPred24 u 0
    unfold norm_integral_eq_of_measurable_lem at h_eq_hyp_2426 ⊢
    rw [dist_comm] at hu
    linarith
  have core_arithmetic_le_lem_4728 : tensorLiouvilleDef_126 IsCoreArithmeticLtPred24 v - tensorLiouvilleDef_126 u v ≤ dist IsCoreArithmeticLtPred24 u * norm_integral_eq_of_measurable_lem v := convex_measure_le_lem_66 IsCoreArithmeticLtPred24 u v
  have core_arithmetic_le_lem_2850 : tensorLiouvilleDef_126 mvpolyPolyMatrixDef_106 IsCoreArithmeticLtPred24 - tensorLiouvilleDef_126 v IsCoreArithmeticLtPred24 ≤ dist mvpolyPolyMatrixDef_106 v * norm_integral_eq_of_measurable_lem IsCoreArithmeticLtPred24 := convex_measure_le_lem_66 mvpolyPolyMatrixDef_106 v IsCoreArithmeticLtPred24
  rw [CoreArithmeticNs2318.convex_measure_eq_lem_500 mvpolyPolyMatrixDef_106 IsCoreArithmeticLtPred24, CoreArithmeticNs2318.convex_measure_eq_lem_500 v IsCoreArithmeticLtPred24] at core_arithmetic_le_lem_2850
  have p1 : dist IsCoreArithmeticLtPred24 u * norm_integral_eq_of_measurable_lem v ≤ sc.e * norm_integral_eq_of_measurable_lem (CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) := by
    rw [h_eq_hyp_8556, dist_comm]
    exact mul_le_mul_of_nonneg_right hu (by unfold norm_integral_eq_of_measurable_lem; exact dist_nonneg)
  have p2 : dist mvpolyPolyMatrixDef_106 v * norm_integral_eq_of_measurable_lem IsCoreArithmeticLtPred24 ≤ (7 * sc.e + 4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T) * (norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) := by
    rw [dist_comm]
    exact mul_le_mul core_arithmetic_eq_lem_15176 h_le_hyp_7564 (by unfold norm_integral_eq_of_measurable_lem; exact dist_nonneg) (by linarith [dist_nonneg (x := v) (y := mvpolyPolyMatrixDef_106)])
  have hd : dist u v ^ 2 = norm_integral_eq_of_measurable_lem u ^ 2 + norm_integral_eq_of_measurable_lem v ^ 2 - 2 * tensorLiouvilleDef_126 u v := by unfold tensorLiouvilleDef_126; ring
  rw [hd, h_eq_hyp_2426, h_eq_hyp_8556]
  linarith

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
