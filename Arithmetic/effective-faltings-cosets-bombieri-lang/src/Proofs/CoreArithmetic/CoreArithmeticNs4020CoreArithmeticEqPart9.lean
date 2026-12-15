import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

theorem core_arithmetic_eq_lem_13640 : IsPrimeZmodLePred4 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y r hN hj hS hY hr hle hlo
  obtain ⟨P, h_le_hyp_10246, val_fld_2604⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ j) × ZMod (p ^ j)) hS.loc
  set A : towerBound → ZMod (p ^ j) := fun ω => (P ω).1
  set E : towerBound → ZMod (p ^ j) := fun ω => (P ω).2
  have hP : mvpoly_poly_eq_lem_28 A E = P := rfl
  rw [← hP] at h_le_hyp_10246 val_fld_2604
  refine convex_measure_prop_lem_398 hr.eqv hY.1 h_le_hyp_10246 ?_
  obtain ⟨core_arithmetic_mem_lem_1174, submoduleDef_44, h_step_hyp_26738⟩ := convex_measure_iff_lem_102.1 h_le_hyp_10246
  have iA : Indep A (mvpoly_poly_eq_lem_28 E Z) := convex_measure_ne_lem_56 h_step_hyp_26738 val_fld_2604
  have artinGaloisDef_1418 : IsConvexMeasureEqPred184 E (mvpoly_poly_eq_lem_28 E Z) := ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _
  have h_step_hyp_7534 : IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 E Z) := ConvexMeasureNs506.inj_eq_lem_156 _ _
  set X : towerBound → ZMod Q := x ∘ Z with hX
  set MatrixLinearNs2518 : towerBound → ZMod Q := mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 E) with h_step_hyp_8462
  set F : W.M.F := l • IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs2518 with hF
  have h_step_hyp_30838 : IsConvexMeasureEqPred184 MatrixLinearNs2518 (mvpoly_poly_eq_lem_28 E Z) := fun ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    simp [h_step_hyp_8462, hX, mvpolyPolyDef_12, core_arithmetic_iff_lem_206, h.1, h.2]
  have fa : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E Z) a := hS.fix.mono h_step_hyp_7534
  have IsArtinGaloisExistsPred252 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E Z) F := convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 ((submoduleDef_44.1.mvpoly_poly_eq_lem_28 hS.loc).convex_measure_eq_lem_7476 h_step_hyp_30838)).mono h_step_hyp_30838) l
  have matrixLinearDef_580 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E Z) (a ⊞₂ F) := convex_measure_eq_lem_178 fa IsArtinGaloisExistsPred252
  have hYE : Y E = absDef_484 E (a ⊞₂ F) := by
    rw [hY.2 E submoduleDef_44 (ConvexMeasureNs506.convex_measure_eq_lem_6492 val_fld_2604 (ConvexMeasureNs506.inj_eq_lem_156 A E)), coreArithmeticDef_2774]
    refine convex_measure_eq_lem_4194 (fun ω ω' h => by simp [core_arithmetic_iff_lem_206, h]) (fun ω ω' h => ?_) _
    have := congrArg (Int.cast : ℤ → ZMod (p ^ j)) h
    rwa [ConvexMeasureNs506.zmod_le_lem_2, ConvexMeasureNs506.zmod_le_lem_2] at this
  have proj : ∀ S : towerBound → ZMod (p ^ j), MatrixLinearNs1134 S → Indep S (mvpoly_poly_eq_lem_28 E Z) →
      absDef_484 (mvpoly_poly_eq_lem_28 S E) (r S ⊞₂ (a ⊞₂ F)) = r S ⊞₂ Y E := fun S uS matrixLinearDef_988 => by
    rw [hYE]
    exact convex_measure_eq_lem_5218 matrixLinearDef_988 artinGaloisDef_1418 (hr.coreArithmeticDef_824 S uS) (hr.eqv.polynomial_rings_exists_lem uS) matrixLinearDef_580
  obtain ⟨-, -, -, ⟨diff_on_diff_exists_lem_8, ht, htJ⟩, h_step_hyp_30140⟩ := hN
  have matrix_eq_zero_lem_168 : 16 ≤ J := by nlinarith
  have h_lt_hyp_1466 : 0 < J := by linarith
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hinv : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) matrix_eq_zero_lem_168
  have h_eq_hyp_1090 : 0 ≤ J⁻¹ := inv_nonneg.2 h_lt_hyp_1466.le
  have h3 : J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one h_eq_hyp_1090 (by linarith) (by norm_num)
  have h_le_hyp_6508 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one h_eq_hyp_1090 (by linarith) (by norm_num)
  have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := by positivity
  obtain ⟨h_step_hyp_62106, h_step_hyp_45808⟩ := ConvexMeasureNs506.shift core_arithmetic_mem_lem_1174 iA artinGaloisDef_1418
  set Rx : towerBound → ZMod (p ^ j) := fun ω => ((x (Z ω)).val : ZMod (p ^ j)) with h_step_hyp_37832
  obtain ⟨uD, tensorLiouvilleDef_188⟩ := ConvexMeasureNs506.shift (f := fun ω => -Rx ω) core_arithmetic_mem_lem_1174 iA fun ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    simp [h_step_hyp_37832, h.2]
  set D : towerBound → ZMod (p ^ j) := fun ω => A ω + -Rx ω with hD
  set κ : ZMod Q → ZMod (p ^ j) := fun w => (w.val : ZMod (p ^ j)) with hκ
  obtain ⟨h_step_hyp_33786, h_step_hyp_31784⟩ := ConvexMeasureNs506.shift (f := fun ω => κ (MatrixLinearNs2518 ω)) uD tensorLiouvilleDef_188 fun ω ω' h => congrArg κ (h_step_hyp_30838 ω ω' h)
  have wrap : card_abs_prod_le_lem (fun ω => A ω + E ω ≠ D ω + κ (MatrixLinearNs2518 ω)) ≤ 2 * J⁻¹ ^ 3 := by
    have sub : ∀ ω, core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 E)) ω = core_arithmetic_iff_lem_206 X ω + core_arithmetic_iff_lem_206 E ω → A ω + E ω = D ω + κ (MatrixLinearNs2518 ω) := fun ω hw => by
      have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ j)) hw
      simp only [core_arithmetic_iff_lem_206, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
      simp only [hD, hκ, h_step_hyp_37832, h_step_hyp_8462, hX]
      rw [show ((mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E) ω).val : ZMod (p ^ j)) = ((x (Z ω)).val : ZMod (p ^ j)) + E ω from h2]
      ring
    refine (ConvexMeasureNs506.convex_measure_iff_lem_124 (B := fun ω => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 E)) ω ≠ core_arithmetic_iff_lem_206 X ω + core_arithmetic_iff_lem_206 E ω)
      fun ω coeff_ne_zero_of_val_lem hw => coeff_ne_zero_of_val_lem (sub ω hw)).trans ?_
    have iX : Indep X (core_arithmetic_iff_lem_206 E) := ConvexMeasureNs506.convex_measure_eq_lem_5114 (ConvexMeasureNs506.convex_measure_eq_lem_6492 val_fld_2604.symm fun ω ω' h => by simp [hX, h])
      fun ω ω' h => by simp [mvpoly_poly_eq_lem_28, core_arithmetic_iff_lem_206] at h ⊢; rw [h.2]
    refine (convex_measure_ne_lem_50 hS.deriv_norm_eventually_lem iX (m := m) fun ω => (ConvexMeasureNs506.abs_zmod_le_lem_14 E ω).trans ?_).trans ?_
    · push_cast; linarith [hS.size.1]
    · rw [div_le_iff₀ hQ]
      have e : J⁻¹ ^ 5 * J ^ 5 = 1 := by rw [← mul_pow, inv_mul_cancel₀ h_lt_hyp_1466.ne', one_pow]
      have m0 : 0 ≤ m := by linarith [hS.size.1]
      nlinarith [hS.size.2.1, pow_nonneg h_eq_hyp_1090 5, pow_nonneg h_eq_hyp_1090 3]
  have c1 : dist (r (fun ω => A ω + E ω)) (r fun ω => D ω + κ (MatrixLinearNs2518 ω)) ≤ 1 := by
    refine (log_card_le_lem_302 hr.eqv (val_iff_lem.1 hle) h_step_hyp_62106 h_step_hyp_33786 wrap (by linarith)).trans ?_
    have card : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have := Real.log_nonneg (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
      calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
        _ ≤ J := diff_on_diff_exists_lem_8.trans htJ
    have le : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j)))) ≤
        √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
      gcongr
    have convexMeasureDef_642 : (0 : ℝ) ≤ l := l.coe_nonneg
    nlinarith [Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)]
  have polynomialRingsDef_480 := hr.coreArithmeticDef_824 D uD
  have c2 : r (fun ω => D ω + κ (MatrixLinearNs2518 ω)) ⊞₂ (a ⊞₂ F) = (r D ⊞₂ a) ⊞₂ F := by
    calc r (fun ω => D ω + κ (MatrixLinearNs2518 ω)) ⊞₂ (a ⊞₂ F) = r (fun ω => D ω + κ (MatrixLinearNs2518 ω)) ⊞₂ (F ⊞₂ a) := by rw [convex_measure_eq_lem_5090 a F]
      _ = (r (fun ω => D ω + κ (MatrixLinearNs2518 ω)) ⊞₂ F) ⊞₂ a :=
          (convex_measure_eq_lem_3186 h_step_hyp_31784 (hr.coreArithmeticDef_824 _ h_step_hyp_33786) (hr.eqv.polynomial_rings_exists_lem h_step_hyp_33786) IsArtinGaloisExistsPred252 fa).2
      _ = (r D ⊞₂ F) ⊞₂ a := by rw [hF, convex_measure_eq_lem_4232 hr.eqv hle uD (ConvexMeasureNs506.convex_measure_eq_lem_5114 tensorLiouvilleDef_188 h_step_hyp_30838)             κ]
      _ = r D ⊞₂ (a ⊞₂ F) := by rw [← (convex_measure_eq_lem_3186 tensorLiouvilleDef_188 polynomialRingsDef_480 (hr.eqv.polynomial_rings_exists_lem uD) IsArtinGaloisExistsPred252 fa).2, convex_measure_eq_lem_5090 F a]
      _ = (r D ⊞₂ a) ⊞₂ F := (convex_measure_eq_lem_3186 tensorLiouvilleDef_188 polynomialRingsDef_480 (hr.eqv.polynomial_rings_exists_lem uD) fa IsArtinGaloisExistsPred252).2
  have matrix_linear_eq_lem_12938 : dist ((r D ⊞₂ a) ⊞₂ F) (r A ⊞₂ (a ⊞₂ F)) ≤ d := by
    rw [(convex_measure_eq_lem_3186 iA (hr.coreArithmeticDef_824 A core_arithmetic_mem_lem_1174) (hr.eqv.polynomial_rings_exists_lem core_arithmetic_mem_lem_1174) fa IsArtinGaloisExistsPred252).2]
    refine (convex_measure_le_lem_2110 _ _ _).trans ?_
    have back : (fun ω => D ω + ((x (Z ω)).val : ZMod (p ^ j))) = A := funext fun ω => by simp [hD, h_step_hyp_37832]
    have := hlo D uD (ConvexMeasureNs506.convex_measure_eq_lem_5114 tensorLiouvilleDef_188 h_step_hyp_7534)
    beta_reduce at this
    rw [back] at this
    rwa [dist_comm]
  rw [← proj _ h_step_hyp_62106 h_step_hyp_45808, ← proj _ core_arithmetic_mem_lem_1174 iA, convex_measure_eq_lem_4194 (Z' := mvpoly_poly_eq_lem_28 A E) (fun ω ω' h => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1, h.2], h.2⟩) (fun ω ω' h => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢; exact ⟨by simpa [h.2] using h.1, h.2⟩)]
  refine (convex_measure_le_lem_992 _ _ _).trans ((dist_triangle _ (r (fun ω => D ω + κ (MatrixLinearNs2518 ω)) ⊞₂ (a ⊞₂ F)) _).trans ?_)
  have h_eq_hyp_2988 := (convex_measure_le_lem_2110 _ _ (a ⊞₂ F)).trans c1
  rw [c2] at h_eq_hyp_2988 ⊢
  linarith

end Arithmetic2.E.CoreArithmeticNs4020
