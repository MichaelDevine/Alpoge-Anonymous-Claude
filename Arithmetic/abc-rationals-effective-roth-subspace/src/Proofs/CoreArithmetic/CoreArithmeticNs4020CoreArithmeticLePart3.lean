import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

namespace CoreArithmeticNs722

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense]

theorem core_arithmetic_le_of_log_zmod_lem_2 {n Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : CoreArithmeticNs2644 p n l θ R t J)
    (hQ : Real.log Q ≤ J) {A B : towerBound → ZMod Q} (hA : MatrixLinearNs1134 A) (hB : MatrixLinearNs1134 B)
    (hAB : card_abs_prod_le_lem (fun ω => A ω ≠ B ω) ≤ 2 * J⁻¹ ^ 3) : dist (l • IsMvpolyPolyIdealEqZeroPred12 W A) (l • IsMvpolyPolyIdealEqZeroPred12 W B) ≤ 1 := by
  have matrix_eq_zero_lem_168 : 16 ≤ J := by nlinarith [hN.artinGaloisDef_934.2.1, hN.artinGaloisDef_934.2.2]
  have val_fld_5744 : J⁻¹ ^ 3 ≤ 1 / 4 := by
    rw [inv_pow]
    have h4 : (4 : ℝ) ≤ J ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) matrix_eq_zero_lem_168 3)
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact h4)
  have h_le_hyp_8702 : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have h := log_card_le_lem_302 (x := fun E : towerBound → ZMod Q => l • IsMvpolyPolyIdealEqZeroPred12 W E) (convex_measure_eq_lem_2526 convex_measure_eq_zero_lem_496 l) (val_iff_lem.1 (convex_measure_eq_lem_2336.smul l)) hA hB hAB (by linarith)
  rw [ZMod.card] at h
  have hs : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log Q) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
    gcongr
  have hl : 0 ≤ (l : ℝ) := l.coe_nonneg
  nlinarith [hN.coreArithmeticDef_620, mul_le_mul_of_nonneg_left hs hl]

end CoreArithmeticNs722

open CoreArithmeticNs722 in
theorem core_arithmetic_eq_lem_2102 (h_step_hyp_25558 : CoreArithmeticStruct290) : CoreArithmeticNs722 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN _ hS hY hP V idealDef_208 hV E submoduleDef_44 hat
  obtain ⟨g, h_step_hyp_49058, h_step_hyp_49034⟩ := h_step_hyp_25558 idealDef_208 submoduleDef_44.1
  have h_step_hyp_9118 : MatrixLinearNs1134 (convex_measure_eq_lem_1760 g E) := submoduleDef_44.convex_measure_eq_lem_1760 g
  have h_step_hyp_47218 : card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g E ω ≠ matrixLinearDef_666 _ V ω) ≤ J⁻¹ ^ 4 := by
    have loc : Loc fun ω => E ω ≠ matrixLinearDef_666 (p ^ j) V ω := (submoduleDef_44.1.mvpoly_poly_eq_lem_28 idealDef_208.1).convex_measure_eq_lem_7476 (by tac_step_22)
    rw [← h_step_hyp_49058]
    exact (convex_measure_eq_lem_3330 g loc).trans_le hat
  have red : dist (coreArithmeticDef_2774 Z x a l V) (Y E) = dist (coreArithmeticDef_2774 Z x a l V) (Y (convex_measure_eq_lem_1760 g E)) := by
    have combinatoricsGraphDef_404 : g • coreArithmeticDef_2774 Z x a l V = coreArithmeticDef_2774 Z x a l V := convex_measure_le_lem_1530 V _ g h_step_hyp_49058
    rw [← hY.1 g E submoduleDef_44, ← _root_.dist_smul g, combinatoricsGraphDef_404]
  rw [red, hY.2 _ h_step_hyp_9118 (ConvexMeasureNs506.convex_measure_eq_lem_6492 h_step_hyp_49034 (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _))]
  clear red hat
  generalize convex_measure_eq_lem_1760 g E = E' at h_step_hyp_9118 h_step_hyp_47218 h_step_hyp_49034
  let S : ZMod (p ^ j) × ℤ → ℤ := fun e => if e.1 = (e.2 : ZMod (p ^ j)) then e.2 - ((e.1.val : ℕ) : ℤ) else 0
  have hS' : ∀ ω, E' ω = matrixLinearDef_666 _ V ω → S (mvpoly_poly_eq_lem_28 E' V ω) = V ω - core_arithmetic_iff_lem_206 E' ω := fun ω e => ite_eq_left e
  obtain ⟨h, ⟨hT, h_coeff_eq_hyp_48⟩, ha⟩ := hP (mvpoly_poly_eq_lem_28 E' V) S h_step_hyp_49034 fun ω => by
    have hm := hS.size.1
    have core_arithmetic_eq_lem_15176 := abs_le.1 (show |(V ω : ℝ)| ≤ m / 2 by linarith [hV ω])
    have h₁ : ((E' ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast (ZMod.val_lt (E' ω)).le
    by_cases e : E' ω = matrixLinearDef_666 _ V ω
    · rw [hS' ω e]
      refine ⟨?_, ?_⟩
      · simp only [core_arithmetic_iff_lem_206]
        push_cast
        rw [abs_le]
        constructor <;> linarith [(E' ω).val.cast_nonneg (α := ℝ)]
      · have c : ((V ω - core_arithmetic_iff_lem_206 E' ω : ℤ) : ZMod (p ^ j)) = 0 := by
          rw [Int.cast_sub, ConvexMeasureNs506.zmod_le_lem_2, e, matrixLinearDef_666, sub_self]
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ j)).1 c
    · have : S (mvpoly_poly_eq_lem_28 E' V ω) = 0 := ite_eq_right e
      rw [this]
      exact ⟨by rw [Int.cast_zero, abs_zero]; linarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j], dvd_zero _⟩
  have h_exp_le_hyp_114 : convex_measure_eq_lem_1760 h E' = E' := convex_measure_eq_lem_7710 hT (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _)
  have iX : Indep (x ∘ Z) (mvpoly_poly_eq_lem_28 E' V) := ConvexMeasureNs506.convex_measure_eq_lem_6492 h_step_hyp_49034.symm fun _ _ e => congrArg x e
  obtain ⟨core_arithmetic_mem_lem_1174, -⟩ := ConvexMeasureNs506.convex_measure_prop_of_zmod_lem_138 (V := core_arithmetic_iff_lem_206 E') hS.deriv_norm_eventually_lem iX (by tac_step_22)
  obtain ⟨h_eq_hyp_9048, -⟩ := ConvexMeasureNs506.convex_measure_prop_of_zmod_lem_138 (V := V) hS.deriv_norm_eventually_lem iX (by tac_step_22)
  have matrix_linear_mem_of_ideal_lem_42 : convex_measure_eq_lem_1760 h (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E')) = mvpolyPolyDef_12 (convex_measure_eq_lem_1760 h (x ∘ Z)) (core_arithmetic_iff_lem_206 E') := by
    conv_rhs => rw [← h_exp_le_hyp_114]
    rfl
  have log_eventually_lem_8 : card_abs_prod_le_lem (fun ω => mvpolyPolyDef_12 (convex_measure_eq_lem_1760 h (x ∘ Z)) (core_arithmetic_iff_lem_206 E') ω ≠ mvpolyPolyDef_12 (x ∘ Z) V ω) ≤ 2 * J⁻¹ ^ 3 := by
    have matrix_eq_zero_lem_168 : 1 ≤ J := by nlinarith [hN.artinGaloisDef_934.2.1, hN.artinGaloisDef_934.2.2]
    have h_eq_hyp_9418 : J⁻¹ ^ 4 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ matrix_eq_zero_lem_168) (by norm_num)
    refine (ConvexMeasureNs506.convex_measure_le_lem_1206 h_coeff_eq_hyp_48 h_step_hyp_47218 fun ω h₁ h₂ => ?_).trans (by linarith)
    push Not at h₁ h₂ ⊢
    simp only [mvpolyPolyDef_12] at h₁ ⊢
    rw [h₁]
    simp only [Function.comp_apply]
    rw [hS' ω h₂]
    push_cast
    ring
  have hu : dist (h • (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E')))) (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 (x ∘ Z) V)) ≤ d + 1 := by
    rw [convex_measure_eq_lem_3814, smul_comm h l, convex_measure_eq_zero_lem_496 h _ core_arithmetic_mem_lem_1174, matrix_linear_mem_of_ideal_lem_42]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add ha
      (core_arithmetic_le_of_log_zmod_lem_2 hN hS.size.2.2 (matrix_linear_mem_of_ideal_lem_42 ▸ core_arithmetic_mem_lem_1174.convex_measure_eq_lem_1760 h) h_eq_hyp_9048 log_eventually_lem_8))
  have f₁ : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z E') (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E'))) :=
    convex_measure_eq_lem_178 (hS.fix.mono (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _)) (convex_measure_eq_lem_7566 ((convex_measure_eq_zero_lem_496.polynomial_rings_exists_lem core_arithmetic_mem_lem_1174).mono (by tac_step_22)) l)
  have f₂ : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z V) (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 (x ∘ Z) V)) :=
    convex_measure_eq_lem_178 (hS.fix.mono (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _)) (convex_measure_eq_lem_7566 ((convex_measure_eq_zero_lem_496.polynomial_rings_exists_lem h_eq_hyp_9048).mono (by tac_step_22)) l)
  have p₁ := convex_measure_eq_lem_3882 h_step_hyp_49034.symm (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _) f₁
  rw [convex_measure_eq_lem_4194 (ConvexMeasureNs506.zmod_eq_lem_1072 E') (by tac_step_22)] at p₁
  have p₂ := convex_measure_eq_lem_3882 h_step_hyp_49034.symm (ConvexMeasureNs506.inj_eq_lem_156 _ _) f₂
  have p₃ := convex_measure_eq_lem_4778 h (mvpoly_poly_eq_lem_28 E' V) (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E')))
  rw [hT, convex_measure_le_lem_1530 _ _ h hT] at p₃
  unfold coreArithmeticDef_2774
  rw [← p₁, ← p₂, p₃, dist_comm]
  exact (convex_measure_le_lem_992 _ _ _).trans hu

end Arithmetic2.E.CoreArithmeticNs4020
