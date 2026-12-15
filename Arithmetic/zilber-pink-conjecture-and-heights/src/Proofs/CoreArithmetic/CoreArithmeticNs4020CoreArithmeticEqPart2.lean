import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506 CoreArithmeticNs3666

namespace CoreArithmeticNs516

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {Q : ℕ} [NeZero Q] {Δ Γ Θ : Type}

omit [NeZero p] in
theorem core_arithmetic_eq_lem_22256 {D : towerBound → Γ} {T : towerBound → Θ} {V : towerBound → Δ} (h : Indep D T) (hV : IsConvexMeasureEqPred184 V T) {a : W.M.F}
    (ha : MatrixLinearNs370.ConvexMeasureConeNs2 T a) (l : ℝ≥0) : l • IsMvpolyPolyIdealEqZeroPred12 W D ⊞₂ (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V) = a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 D V) := by
  have polynomialRingsDef_480 := (convex_measure_eq_lem_3042 (W := W) h.1).smul l
  have mvpolyPolyDerivDef_68 : MatrixLinearNs370.ConvexMeasureConeNs2 D (l • IsMvpolyPolyIdealEqZeroPred12 W D) := convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 h.1) l
  have polynomial_rings_eq_lem_1896 : MatrixLinearNs370.ConvexMeasureConeNs2 T (l • IsMvpolyPolyIdealEqZeroPred12 W V) := (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 (h.2.1.convex_measure_eq_lem_7476 hV)) l).mono hV
  rw [(convex_measure_eq_zero_lem_1022 (convex_measure_eq_lem_5114 h hV)).1, convex_measure_eq_lem_5054, convex_measure_eq_lem_5090 a, (convex_measure_eq_lem_3186 h polynomialRingsDef_480 mvpolyPolyDerivDef_68 polynomial_rings_eq_lem_1896 ha).2]
  exact convex_measure_eq_lem_5090 _ _

omit [NeZero Q] in
theorem core_arithmetic_eq_of_zmod_lem_236 {j : ℕ} {Z : towerBound → Δ} {x : Δ → ZMod Q} {a : W.M.F} {l : ℝ≥0} {Y : ConvexMeasureNs1340 W j}
    (hY : IsCoreArithmeticEqPred1442 Z x a l Y) (ha : MatrixLinearNs370.ConvexMeasureConeNs2 Z a) {D E : towerBound → ZMod (p ^ j)} (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 D E))
    (hi : Indep (mvpoly_poly_eq_lem_28 D E) Z) :
    l • IsMvpolyPolyIdealEqZeroPred12 W D ⊞₂ Y E = absDef_484 (mvpoly_poly_eq_lem_28 D E) (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 D (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E)))) := by
  obtain ⟨-, submoduleDef_44, h_step_hyp_1240⟩ := convex_measure_iff_lem_102.1 hu
  have tensorLiouvilleDef_188 : Indep D (mvpoly_poly_eq_lem_28 Z E) := convex_measure_eq_lem_5114 (convex_measure_ne_lem_56 h_step_hyp_1240 hi) (core_arithmetic_eq_lem_21136 (inj_eq_lem_156 _ _) (convex_measure_eq_lem_7102 _ _))
  have polynomial_rings_eq_lem_1896 : IsConvexMeasureEqPred184 (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E)) (mvpoly_poly_eq_lem_28 Z E) := by tac_step_22
  have matrixLinearDef_580 : MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z E) (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E))) :=
    convex_measure_eq_lem_178 (ha.mono (convex_measure_eq_lem_7102 _ _)) (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 ((tensorLiouvilleDef_188.2.1).convex_measure_eq_lem_7476 polynomial_rings_eq_lem_1896)) l |>.mono polynomial_rings_eq_lem_1896)
  rw [hY.2 E submoduleDef_44 (convex_measure_eq_lem_6492 hi (inj_eq_lem_156 _ _)), coreArithmeticDef_2774, convex_measure_eq_lem_4194 (by tac_step_22) (zmod_eq_lem_1072 E),
    ← convex_measure_eq_lem_5218 tensorLiouvilleDef_188 (inj_eq_lem_156 _ _) ((convex_measure_eq_lem_3042 (W := W) tensorLiouvilleDef_188.1).smul l) (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 tensorLiouvilleDef_188.1) l) matrixLinearDef_580,
    core_arithmetic_eq_lem_22256 tensorLiouvilleDef_188 polynomial_rings_eq_lem_1896 (ha.mono (convex_measure_eq_lem_7102 _ _))]

theorem log_card_zmod_le_lem_10 {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : CoreArithmeticNs2644 p n l θ R t J) (hj : j ≤ n) (hQ : Real.log Q ≤ J) :
    J⁻¹ ^ 3 ≤ 1 / 2 ∧
      4 * l * √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤ 1 := by
  obtain ⟨hn, ht, htJ⟩ := hN.artinGaloisDef_934
  have matrix_eq_zero_lem_168 : 16 ≤ J := by nlinarith
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by exact_mod_cast NeZero.ne Q), Real.log_pow]
    have : (j : ℝ) * Real.log p ≤ n * Real.log p := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) lp
    linarith
  have h_lt_hyp_930 : 0 < J⁻¹ ^ 3 := by positivity
  have h_le_hyp_8912 : 2 * J⁻¹ ^ 3 ≤ 2⁻¹ := by
    have : J⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) matrix_eq_zero_lem_168
    have : J⁻¹ ^ 3 ≤ 16⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    norm_num at this ⊢
    linarith
  have mono : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h_lt_hyp_930.le, by linarith⟩ ⟨by linarith, h_le_hyp_8912⟩ (by linarith)
  have inner : J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J⁻¹ ^ 3 * J := by
    nlinarith
  have root := Real.sqrt_le_sqrt (add_le_add mono inner)
  have := hN.coreArithmeticDef_620
  have convexMeasureDef_642 : (0 : ℝ) ≤ l := l.2
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left root convexMeasureDef_642]⟩

end CoreArithmeticNs516

open CoreArithmeticNs516 in
theorem core_arithmetic_eq_lem_22496 : CoreArithmeticNs516 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN hj hs hY hP
  obtain ⟨E, submoduleDef_44, h_step_hyp_43428⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ j)) hs.loc
  obtain ⟨D, uD, tensorLiouvilleDef_188⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ j)) (submoduleDef_44.1.mvpoly_poly_eq_lem_28 hs.loc)
  have h_step_hyp_1240 : Indep D E := convex_measure_eq_lem_5114 tensorLiouvilleDef_188 (convex_measure_eq_lem_7102 _ _)
  have h_step_hyp_49034 : Indep (mvpoly_poly_eq_lem_28 D E) Z := (convex_measure_prop_lem_478 tensorLiouvilleDef_188 h_step_hyp_43428).symm
  set E' : towerBound → ZMod (p ^ j) := fun ω => E ω + D ω with h_exp_le_hyp_114
  have h_step_hyp_48936 : IsConvexMeasureEqPred184 E' (mvpoly_poly_eq_lem_28 D E) := by rw [h_exp_le_hyp_114]; tac_step_22
  obtain ⟨h_step_hyp_9118, h_step_hyp_49964⟩ := shift submoduleDef_44 h_step_hyp_1240.symm (core_arithmetic_eq_lem_17244 D)
  have part : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 D E) (mvpoly_poly_eq_lem_28 D E') := fun ω ω' e => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, h_exp_le_hyp_114] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have h_step_hyp_25514 : Indep (mvpoly_poly_eq_lem_28 D E') Z := convex_measure_eq_lem_6492 h_step_hyp_49034 (core_arithmetic_eq_lem_21136 (convex_measure_eq_lem_7102 _ _) h_step_hyp_48936)
  refine convex_measure_prop_lem_398 hY.1 (convex_measure_eq_lem_2526 convex_measure_eq_zero_lem_496 l) (matrix_linear_prop_of_lin_indep_zmod_lem_2 submoduleDef_44 uD h_step_hyp_1240.symm) ?_
  rw [convex_measure_eq_lem_5090 (Y _), convex_measure_eq_lem_5090 (Y E), core_arithmetic_eq_of_zmod_lem_236 hY hs.fix (matrix_linear_prop_of_lin_indep_zmod_lem_2 uD h_step_hyp_9118 h_step_hyp_49964.symm) h_step_hyp_25514,
    core_arithmetic_eq_of_zmod_lem_236 hY hs.fix (matrix_linear_prop_of_lin_indep_zmod_lem_2 uD submoduleDef_44 h_step_hyp_1240) h_step_hyp_49034, convex_measure_eq_lem_4194 (core_arithmetic_eq_lem_21136 (convex_measure_eq_lem_7102 _ _) h_step_hyp_48936) part]
  set S : ZMod (p ^ j) × ZMod (p ^ j) → ℤ := fun c => (c.1.val : ℤ) + c.2.val - ((c.2 + c.1).val : ℤ) with hS
  have size : ∀ ω, |(S (mvpoly_poly_eq_lem_28 D E ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (mvpoly_poly_eq_lem_28 D E ω) := fun ω => by
    refine ⟨?_, ?_⟩
    · have h₁ := (ZMod.val_lt (D ω)); have h₂ := ZMod.val_lt (E ω); have h₃ := ZMod.val_lt (E ω + D ω)
      have b₁ : ((D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₁.le
      have b₂ : ((E ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₂.le
      have b₃ : ((E ω + D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₃.le
      simp only [hS, mvpoly_poly_eq_lem_28]
      push_cast
      rw [abs_le]
      constructor <;> linarith [hs.size.1, (Nat.cast_nonneg (D ω).val : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (E ω).val : (0 : ℝ) ≤ _), (Nat.cast_nonneg (E ω + D ω).val : (0 : ℝ) ≤ _)]
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [hS, mvpoly_poly_eq_lem_28]
      push_cast
      simp
      abel
  obtain ⟨g, ⟨artinGaloisDef_1138, mvpolyPolyDef_502⟩, ga⟩ := hP (mvpoly_poly_eq_lem_28 D E) S h_step_hyp_49034 size
  have coreArithmeticDef_2922 : convex_measure_eq_lem_1760 g D = D := convex_measure_eq_lem_7710 artinGaloisDef_1138 (convex_measure_eq_lem_7102 _ _)
  have h_step_hyp_31630 : convex_measure_eq_lem_1760 g E' = E' := convex_measure_eq_lem_7710 artinGaloisDef_1138 h_step_hyp_48936
  set V := mvpoly_poly_eq_lem_28 D (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E')) with hV
  have polynomial_rings_eq_lem_1896 : IsConvexMeasureEqPred184 V (mvpoly_poly_eq_lem_28 Z (mvpoly_poly_eq_lem_28 D E)) := by rw [hV, h_exp_le_hyp_114]; tac_step_22
  have h_step_hyp_14250 : Loc V := (hs.loc.mvpoly_poly_eq_lem_28 h_step_hyp_49034.1).convex_measure_eq_lem_7476 polynomial_rings_eq_lem_1896
  rw [← convex_measure_le_lem_1530 (mvpoly_poly_eq_lem_28 D E) _ g artinGaloisDef_1138, convex_measure_eq_lem_4778, artinGaloisDef_1138]
  refine (convex_measure_le_lem_992 _ _ _).trans ?_
  have h_step_hyp_49058 : convex_measure_eq_lem_1760 g V = mvpoly_poly_eq_lem_28 D (mvpolyPolyDef_12 (convex_measure_eq_lem_1760 g (x ∘ Z)) (core_arithmetic_iff_lem_206 E')) := by
    show mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g D) (mvpolyPolyDef_12 (convex_measure_eq_lem_1760 g (x ∘ Z)) (core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 g E'))) = _
    rw [coreArithmeticDef_2922, h_step_hyp_31630]
  rw [convex_measure_eq_lem_3814, smul_comm, convex_measure_eq_lem_5350 g h_step_hyp_14250, h_step_hyp_49058]
  refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  have iX : Indep (x ∘ Z) (mvpoly_poly_eq_lem_28 D E) := convex_measure_eq_lem_6492 h_step_hyp_49034.symm fun ω ω' e => by simp only [Function.comp, e]
  obtain ⟨u₁, i₁⟩ := convex_measure_prop_of_zmod_lem_138 (V := core_arithmetic_iff_lem_206 E') hs.deriv_norm_eventually_lem iX (by rw [h_exp_le_hyp_114]; tac_step_22)
  obtain ⟨tensorLiouvilleDef_56, i₂⟩ := convex_measure_prop_of_zmod_lem_138 (V := core_arithmetic_iff_lem_206 E) hs.deriv_norm_eventually_lem iX (by tac_step_22)
  obtain ⟨u₃, i₃⟩ := convex_measure_prop_of_zmod_lem_138 (V := core_arithmetic_iff_lem_206 D) tensorLiouvilleDef_56 i₂ (by tac_step_22)
  have h_step_hyp_23610 : MatrixLinearNs1134 V := matrix_linear_prop_of_lin_indep_zmod_lem_2 uD u₁ (convex_measure_eq_lem_5114 i₁ (convex_measure_eq_lem_7102 _ _)).symm
  have h_eq_hyp_1106 := h_step_hyp_23610.convex_measure_eq_lem_1760 g
  rw [h_step_hyp_49058] at h_eq_hyp_1106
  have h_eq_hyp_4052 := matrix_linear_prop_of_lin_indep_zmod_lem_2 uD u₃ (convex_measure_eq_lem_5114 i₃ (convex_measure_eq_lem_7102 _ _)).symm
  have statement_type_bridge : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 D (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E))) = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 D (mvpolyPolyDef_12 (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E)) (core_arithmetic_iff_lem_206 D))) := by
    refine convex_measure_eq_lem_5488 (fun ω ω' e => ?_) fun ω ω' e => ?_ <;> simp only [mvpoly_poly_eq_lem_28, mvpolyPolyDef_12, core_arithmetic_iff_lem_206, Prod.mk.injEq] at e ⊢ <;>
      obtain ⟨e₁, e₂⟩ := e
    · rw [e₁] at e₂
      exact ⟨e₁, add_right_cancel e₂⟩
    · exact ⟨e₁, by rw [e₂, e₁]⟩
  have hpr : card_abs_prod_le_lem (fun ω => mvpoly_poly_eq_lem_28 D (mvpolyPolyDef_12 (convex_measure_eq_lem_1760 g (x ∘ Z)) (core_arithmetic_iff_lem_206 E')) ω ≠ mvpoly_poly_eq_lem_28 D (mvpolyPolyDef_12 (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E)) (core_arithmetic_iff_lem_206 D)) ω) ≤
      J⁻¹ ^ 3 := by
    refine (convex_measure_iff_lem_124 fun ω coeff_ne_zero_of_val_lem => ?_).trans mvpolyPolyDef_502
    intro heq
    apply coeff_ne_zero_of_val_lem
    simp only [mvpoly_poly_eq_lem_28, mvpolyPolyDef_12, Prod.mk.injEq, true_and]
    rw [heq]
    simp only [mvpolyPolyDef_12, hS, core_arithmetic_iff_lem_206, h_exp_le_hyp_114, mvpoly_poly_eq_lem_28, Function.comp]
    push_cast
    ring
  obtain ⟨det_eq_lem_278, sumDef_256⟩ := log_card_zmod_le_lem_10 hN hj hs.size.2.2
  have sum_ne_zero_of_abs_lem := log_card_le_lem_302 (convex_measure_eq_lem_2526 (convex_measure_eq_zero_lem_496 (W := W)) l) (val_iff_lem.1 ((convex_measure_eq_lem_2336 (W := W)).smul l)) h_eq_hyp_1106 h_eq_hyp_4052 hpr det_eq_lem_278
  rw [statement_type_bridge]
  linarith

end Arithmetic2.E.CoreArithmeticNs4020
