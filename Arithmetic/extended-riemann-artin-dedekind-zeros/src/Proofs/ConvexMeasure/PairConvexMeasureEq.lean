module

public import Proofs.CoreArithmetic.PairAbsZmodZmod
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogSum12
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyArtinGalois72
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureLe
public import Proofs.CoreArithmetic.AnalyticZeroFreePrimeSumLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart2
public import Proofs.CoreArithmetic.AnalyticZeroFreeSmul
public import Proofs.ConvexMeasure.AnalyticZeroFreePrimeZmodLe
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct
public import Proofs.CoreArithmetic.PairCoreArithmeticLe
public import Proofs.ConvexMeasure.PairSumLe522

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Pair

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32 ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1846

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem convex_measure_eq_of_zmod_lem_494 (v : Node2) (X : towerBound → ∀ α, ZMod (Q' α)) (A : towerBound → ∀ α, ZMod (Q α))
    (h_step_hyp_31534 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A)) (α : Φ × Fin (r + 1)) :
    MatrixLinearNs1134 (fun o => IsZmodZmodEqPred2 (A o) (polynomial_rings_eq_lem_6924 v (lift (X o))) α) := by
  obtain ⟨-, hA, h_step_hyp_21142⟩ := convex_measure_iff_lem_102.1 h_step_hyp_31534
  have h_step_hyp_15150 : MatrixLinearNs1134 fun o => A o α := ((convex_measure_iff_lem_316 (E := fun α o => A o α)).1 hA).1 α
  have hi : Indep (fun o => A o α) X :=
    ConvexMeasureNs72.convex_measure_eq_lem_6492 (Y := fun o => A o α) h_step_hyp_21142.symm (fun ω ω' h => congrFun h α)
  exact (Indep.wittSubspaceDef_454 h_step_hyp_15150 hi fun x => Equiv.addRight (((polynomial_rings_eq_lem_6924 v (lift x) α : ℤ)) : ZMod (Q α))).1

private theorem convex_measure_le_lem_1692 {T : ℝ} (hT : 100 ≤ T) : artinGaloisDef_72 (2 * (3 * (T ^ 4)⁻¹)) T ≤ T⁻¹ / 2 := by
  have val_fld_2864 : 0 < T := by linarith
  unfold artinGaloisDef_72
  have r : (2 * (3 * (T ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (T ^ 3)⁻¹ := by
    rw [show 2 * (3 * (T ^ 4)⁻¹) = 6 * (T ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul val_fld_2864.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have matrix_linear_eq_lem_9940 : 2 * (3 * (T ^ 4)⁻¹) * T = 6 * (T ^ 3)⁻¹ := by field_simp; ring
  have matrix_linear_eq_lem_662 : (T⁻¹ / 2) ^ 2 = (T ^ 3)⁻¹ * (T / 4) := by field_simp; ring
  rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]
  have h3 : 0 < (T ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ T / 4 by linarith) h3.le
  linarith

private theorem convex_measure_le_lem_3758 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {N : ℝ} (hN : N ≤ sc.T ^ (1 / 1000 : ℝ)) :
    N * sc.e ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have he := mvpoly_poly_supp_mem_lem_114.2.2
  have he0 := sc.polynomial_rings_lt_lem_40
  rcases le_or_gt N 0 with val_fld_4070 | val_fld_4070
  · have : N * sc.e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg val_fld_4070 he0.le
    exact this.trans (Real.rpow_nonneg val_fld_2864.le _)
  calc N * sc.e ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-20 : ℝ) := mul_le_mul hN he he0.le (by positivity)
    _ = sc.T ^ ((1 / 1000 : ℝ) + (-20)) := (Real.rpow_add val_fld_2864 _ _).symm
    _ ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem convex_measure_eq_of_log_card_lem_22 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (v : Node2) (ρ₀ : ℝ≥0)
    (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (g α)) (diff_on_diff_exists_lem_8 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : towerBound → ∀ α, ZMod (Q' α)) (A : towerBound → ∀ α, ZMod (Q α)) (h_step_hyp_31534 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A)) :
    sc.ω.ConvexMeasureNs2124 (sc.T ^ (-(1 / 2 : ℝ))) fun P =>
      dist (w.A.primeDef_126 P (zmodDef_268 v ρ₀ (IsZmodPropPred ρ₀ J) (mvpoly_poly_eq_lem_28 X A)))
        (core_arithmetic_prop_lem_1546 Finset.univ (fun α => wt ρ₀ α •
            w.A.primeDef_126 P ((J α).Y fun o => IsZmodZmodEqPred2 (A o) (polynomial_rings_eq_lem_6924 v (lift (X o))) α)) ⊞₂
          coreArithmeticDef_1216 (w.A.res P) (fun α o => A o α) (wt ρ₀)) ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
  classical
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have he0 := sc.polynomial_rings_lt_lem_40
  have hu1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow val_fld_5822 (by norm_num)
  have h_step_hyp_4510 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨-, hA, -⟩ := convex_measure_iff_lem_102.1 h_step_hyp_31534
  obtain ⟨h_step_hyp_15150, hAI⟩ := (convex_measure_iff_lem_316 (E := fun α o => A o α)).1 hA
  have hB := convex_measure_eq_of_zmod_lem_494 v X A h_step_hyp_31534
  have hwt : ∀ α : Φ × Fin (r + 1), (wt ρ₀ α : ℝ) ≤ sc.T := by
    intro α
    have h1 : ((r - (α.2 : ℕ) : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r _
    simp only [wt, NNReal.coe_add, NNReal.coe_natCast]
    linarith
  have h_ne_zero_hyp_2010 : (10 : ℝ) ^ 10 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) mvpoly_poly_supp_mem_lem_114.1
  have h_ideal_eq_hyp_18 : sc.e * sc.T ^ 20 ≤ 1 := by
    have h := mvpoly_poly_supp_mem_lem_114.2.2
    have h_le_hyp_11598 : sc.T ^ (20 : ℝ) = sc.T ^ (20 : ℕ) := by exact_mod_cast Real.rpow_natCast sc.T 20
    rw [Real.rpow_neg val_fld_2864.le, h_le_hyp_11598] at h
    calc sc.e * sc.T ^ 20 ≤ (sc.T ^ 20)⁻¹ * sc.T ^ 20 := mul_le_mul_of_nonneg_right h (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have h_step_hyp_45116 : sc.T * sc.e ≤ 1 := by
    have h := core_arithmetic_le_lem_5986 val_fld_5822 he0 h_ideal_eq_hyp_18
    calc sc.T * sc.e ≤ sc.T * sc.T⁻¹ := mul_le_mul_of_nonneg_left h val_fld_2864.le
      _ = 1 := mul_inv_cancel₀ val_fld_2864.ne'
  obtain ⟨h_mem_hyp_3310, h_eq_hyp_9156, h_mem_hyp_3708, h_step_hyp_61796, he1⟩ := core_arithmetic_le_lem_3966 val_fld_5822 h_step_hyp_47444 he0 h_ideal_eq_hyp_18
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := val_fld_5822.trans h_step_hyp_47444
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.prop_fld_1558
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) + 1 with h_step_hyp_57466
  have hN1 : (1 : ℝ) ≤ N := by simp [h_step_hyp_57466]; positivity
  have hN2 : (N : ℝ) ≤ 2 * sc.T := by
    have : (N : ℝ) = Fintype.card (Φ × Fin (r + 1)) + 1 := by simp [h_step_hyp_57466]
    linarith
  set B := fun α : Φ × Fin (r + 1) => fun o => IsZmodZmodEqPred2 (A o) (polynomial_rings_eq_lem_6924 v (lift (X o))) α with h_step_hyp_21066
  have hentry : zmodDef_268 v ρ₀ (IsZmodPropPred ρ₀ J) (mvpoly_poly_eq_lem_28 X A) =
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => wt ρ₀ α • (J α).Y (B α)) ⊞₂ coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α o => A o α) (wt ρ₀) := by
    rw [← convex_measure_eq_of_zmod_lem_642 w.A.toConvexMeasureNs210 ⟨2, by norm_num, by norm_num⟩ ρ₀ A hA]
    rfl
  have h_mem_hyp_2542 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))),
      w.ConvexMeasureNs14 (wt ρ₀ α • (J α).Y (B α)) (sc.T * sc.G) (sc.T * sc.G) (sc.T * sc.e) := by
    intro α _
    refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono (w := w) (CombinatoricsGraphNs232.ConvexMeasureNs14.smul w ((J α).approx _ (hB α)) (wt ρ₀ α)) ?_ ?_ ?_
    · exact mul_le_mul_of_nonneg_right (hwt α) (by linarith)
    · exact mul_le_mul_of_nonneg_right (hwt α) (by linarith)
    · exact mul_le_mul_of_nonneg_right (hwt α) he0.le
  have h_mem_hyp_2886 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), (wt ρ₀ α • (J α).Y (B α)).integrable_integral_eq_of_tendsto_lem = 0 := by
    intro α _
    rw [FilteredRingGrading.integral_le_lem_12, (J α).mean _ (hB α), mul_zero]
  obtain ⟨h_eq_hyp_1068, h_step_hyp_51740⟩ := w.convex_measure_eq_of_log_card_lem_10 Finset.univ (N := N) (by simp [h_step_hyp_57466]) (by simp [h_step_hyp_57466])
    (fun α => wt ρ₀ α • (J α).Y (B α)) (fun _ => 1) sc.ω (e₁ := sc.e) h_mem_hyp_2886 h_mem_hyp_2542 (fun _ _ => le_rfl)
    (by nlinarith) (mul_nonneg val_fld_2864.le (by linarith)) (mul_pos val_fld_2864 he0) h_step_hyp_45116 he0 rfl
    (log_le_lem_1376 val_fld_5822 h_step_hyp_45116 h_mem_hyp_3310 h_eq_hyp_9156 h_mem_hyp_3708 he0 (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) (h_ne_zero_hyp_2010.trans h_mem_hyp_3310)) hN1
      (by linarith) val_fld_2938 hΛ)
  have h_mem_hyp_666 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))),
      w.ConvexMeasureNs14 (wt ρ₀ α • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => A o α)) (10 * sc.T ^ 6) (4000 * sc.T ^ 2)
        (sc.T * (sc.T ^ 3)⁻¹) := by
    intro α _
    have hH : H (fun o => A o α) ≤ sc.T ^ 2 := by
      refine (AnalyticZeroFree.log_card_sum_le_lem_20 (h_step_hyp_15150 α).1).trans ?_
      rw [ZMod.card]
      nlinarith [diff_on_diff_exists_lem_8 α]
    have val_fld_5644 : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
    refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono (w := w) (CombinatoricsGraphNs232.ConvexMeasureNs14.smul w (artin_galois_prop_lem_1498 w (h_step_hyp_15150 α).1 val_fld_5822 (by positivity) val_fld_5644 hH)
      (wt ρ₀ α)) ?_ ?_ ?_
    · rw [div_inv_eq_mul]
      calc (wt ρ₀ α : ℝ) * (10 * sc.T ^ 2 * sc.T ^ 3) ≤ sc.T * (10 * sc.T ^ 2 * sc.T ^ 3) :=
            mul_le_mul_of_nonneg_right (hwt α) (by positivity)
        _ = 10 * sc.T ^ 6 := by ring
    · calc (wt ρ₀ α : ℝ) * (2000 * (sc.T + 1)) ≤ sc.T * (2000 * (sc.T + 1)) :=
            mul_le_mul_of_nonneg_right (hwt α) (by positivity)
        _ ≤ 4000 * sc.T ^ 2 := by nlinarith
    · exact mul_le_mul_of_nonneg_right (hwt α) (by positivity)
  have h_step_hyp_62150 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))),
      (wt ρ₀ α • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => A o α)).integrable_integral_eq_of_tendsto_lem = 0 := by
    intro α _
    have h0 : (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => A o α).integrable_integral_eq_of_tendsto_lem = 0 := (w.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 (h_step_hyp_15150 α).1)).1
    rw [FilteredRingGrading.integral_le_lem_12, h0, mul_zero]
  obtain ⟨hPa, -⟩ := w.convex_measure_eq_of_log_card_lem_10 Finset.univ (N := N) (by simp [h_step_hyp_57466]) (by simp [h_step_hyp_57466])
    (fun α => wt ρ₀ α • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => A o α)) (fun _ => 1) sc.ω (e₁ := 1) h_step_hyp_62150 h_mem_hyp_666
    (fun _ _ => le_rfl) (by nlinarith [pow_le_pow_left₀ (by norm_num) val_fld_5822 6]) (by positivity) (by positivity)
    (by rw [mul_inv_le_iff₀ (by positivity)]; nlinarith [one_le_pow₀ val_fld_5822 (n := 2)]) one_pos rfl
    (log_le_lem_1328 h_ne_zero_hyp_2010 hN1 hN2 h_step_hyp_61796 hΛ)
  simp only [one_smul] at h_eq_hyp_1068 h_step_hyp_51740 hPa
  have h_step_hyp_35616 : w.ConvexMeasureNs14 (coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α o => A o α) (wt ρ₀)) _ _ _ := hPa
  set S₁ : ℝ := N * (sc.T * sc.G + 2) with hS₁
  set S₂ : ℝ := N * (10 * sc.T ^ 6 + 2) with hS₂
  set MatrixLinearNs1520 : ℝ := 2 * S₁ + 2 * S₂ + 2 with h_nat_deg_hyp_62
  set L : ℝ := sc.G / sc.e with hL
  have h_le_hyp_12680 : 0 ≤ S₁ := mul_nonneg (Nat.cast_nonneg _) (by nlinarith)
  have h_le_hyp_7416 : 0 ≤ S₂ := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have hK : 0 < (L ^ 10)⁻¹ := inv_pos.2 (pow_pos (div_pos (by linarith) he0) 10)
  have h3 := w.convex_measure_le_lem_4176 h_eq_hyp_1068 h_step_hyp_35616 he0 (S := MatrixLinearNs1520) (by linarith) (by linarith) hK sc.ω
  have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω h_step_hyp_51740 h3
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω core_arithmetic_eq_lem_7230 ?_ ?_
  · exact convex_measure_prop_of_matrix_sum_lem h_ne_zero_hyp_2010 h_step_hyp_45116 h_ideal_eq_hyp_18 h_mem_hyp_3310 h_step_hyp_61796 h_eq_hyp_9156 h_mem_hyp_3708 he0 hN1 hN2 val_fld_2938 hΛ
  · intro P _ ⟨hPJ, h_eq_hyp_1636⟩
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.A.primeDef_126 P (wt ρ₀ α • (J α).Y (B α))) =
        core_arithmetic_prop_lem_1546 Finset.univ fun α => wt ρ₀ α • w.A.primeDef_126 P ((J α).Y (B α)) := by
      congr 1
      funext α
      exact MatrixLinearNs110.convex_measure_eq_lem_6320 P _ _
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560] at hPJ
    have h_step_hyp_62116 : w.A.primeDef_126 P (coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α o => A o α) (wt ρ₀)) =
        coreArithmeticDef_1216 (w.A.res P) (fun α o => A o α) (wt ρ₀) := core_arithmetic_eq_of_prime_lem_82 w P hAI (fun α => (h_step_hyp_15150 α).1) (wt ρ₀)
    rw [h_step_hyp_62116] at h_eq_hyp_1636
    rw [hentry]
    refine (dist_triangle _ (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α => wt ρ₀ α • (J α).Y (B α)) ⊞₂
      coreArithmeticDef_1216 (w.A.res P) (fun α o => A o α) (wt ρ₀)) _).trans ?_
    refine (add_le_add h_eq_hyp_1636 ((convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add hPJ (le_of_eq (dist_self _))))).trans ?_
    exact core_arithmetic_le_lem_4212 h_ne_zero_hyp_2010 h_step_hyp_45116 h_ideal_eq_hyp_18 he0 h_mem_hyp_3310 h_step_hyp_61796 h_eq_hyp_9156 h_mem_hyp_3708 hN1 hN2 val_fld_2938

theorem zmod_ne_of_card_lem_2 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (v : Node2) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (g α)) (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : towerBound → ∀ α, ZMod (Q' α)) (A : towerBound → ∀ α, ZMod (Q α)) (h_step_hyp_31534 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A)) :
    sc.ω.ConvexMeasureNs2124 (sc.T ^ (-(1 / 2 : ℝ))) fun P => ∀ α, ∀ E' : towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 E' →
      card_abs_prod_le_lem (fun o => E' o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 fun o' => IsZmodZmodEqPred2 (A o') (polynomial_rings_eq_lem_6924 v (lift (X o'))) α) o) ≤ 3 * (sc.T ^ 4)⁻¹ →
      dist (w.A.primeDef_126 P ((J α).Y fun o => IsZmodZmodEqPred2 (A o) (polynomial_rings_eq_lem_6924 v (lift (X o))) α)) (w.cone_2 P sc.n (g α) E') ≤
        3 / sc.T := by
  classical
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_lt_hyp_388 : 0 < sc.T⁻¹ := by positivity
  have hτ' : sc.τ ≤ 3 * (sc.T ^ 4)⁻¹ := by
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le
    have h1 : sc.e / sc.T ≤ sc.T⁻¹ := by
      rw [div_le_iff₀ val_fld_2864]
      have : sc.T⁻¹ * sc.T = 1 := inv_mul_cancel₀ val_fld_2864.ne'
      have := sc.tot_deg_le_lem_36
      rw [one_div] at this
      nlinarith
    have h2 := pow_le_pow_left₀ h0 h1 4
    have h3 : (0 : ℝ) ≤ (sc.T ^ 4)⁻¹ := by positivity
    rw [← inv_pow] at h3 ⊢
    linarith [sc.prop_fld_2020]
  have hτ2 : 2 * (3 * (sc.T ^ 4)⁻¹) ≤ 1 := by
    have : (sc.T ^ 4)⁻¹ ≤ sc.T⁻¹ := by
      rw [← inv_pow]; exact pow_le_of_le_one h_lt_hyp_388.le (by rw [inv_le_one₀ val_fld_2864]; linarith) (by norm_num)
    have : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
    linarith
  have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
  have h_step_hyp_49020 : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
    pow_le_pow_left₀ (hP0 P hP).le (sc.computable_exists_lem_38 P hP).2 _
  have hq : ∀ (q : ℕ) [NeZero q], 10 * sc.Y ^ sc.n ≤ sc.τ * q →
      ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q ≤ sc.τ := by
    intro q _ hq P hP
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
    have := h_step_hyp_49020 P hP
    have : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by have := hP0 P hP; positivity
    linarith
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.computable_exists_lem_38 P hP).2
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := sc.log_le_fld_60
  have hN : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), sc.ω.ConvexMeasureNs2124 sc.e fun P =>
      ∀ E' : towerBound → ZMod ((P : ℕ) ^ sc.n),
        ConvexMeasureNs634 (3 * (sc.T ^ 4)⁻¹) E' (core_arithmetic_iff_lem_206 fun o => IsZmodZmodEqPred2 (A o) (polynomial_rings_eq_lem_6924 v (lift (X o))) α) →
        dist (w.A.primeDef_126 P ((J α).Y fun o => IsZmodZmodEqPred2 (A o) (polynomial_rings_eq_lem_6924 v (lift (X o))) α)) (w.cone_2 P sc.n (g α) E') ≤
          sc.e + 4 * artinGaloisDef_72 (2 * (3 * (sc.T ^ 4)⁻¹)) sc.T := by
    intro α _
    obtain ⟨J', hJ'⟩ := CombinatoricsGraphNs232.ArtinGaloisNs814.convex_measure_le_lem_586 w (J α).toArtinGaloisNs814 (J α).convex_measure_eq_lem_2594 (J α).le_one hτ' hτ2
      (hq (Q α) (J α).hat) hh
    have h := J'.names _ (convex_measure_eq_of_zmod_lem_494 v X A h_step_hyp_31534 α)
    rw [hJ'] at h
    exact h
  have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 sc.ω Finset.univ (fun _ => sc.e) _ hN
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω core_arithmetic_eq_lem_7230 ?_ ?_
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact convex_measure_le_lem_3758 mvpoly_poly_supp_mem_lem_114 hnm
  · intro P _ hP α E' h_exp_le_hyp_114 hpr
    have h := hP α (Finset.mem_univ _) E' ⟨h_exp_le_hyp_114, hpr⟩
    have hk := convex_measure_le_lem_1692 hT
    have he1 : sc.e ≤ sc.T⁻¹ := by have := sc.tot_deg_le_lem_36; rwa [one_div] at this
    rw [div_eq_mul_inv]
    linarith


end ArtinDedekindLSeries.Pair
