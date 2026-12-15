module

public import Proofs.CoreArithmetic.CoreArithmeticNs3632GenCoreArithmetic936
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
public import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureExp
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs866LogLeZmod
public import Proofs.CoreArithmetic.CoreArithmeticNs380CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632.CoreArithmeticNs3198

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs810


namespace CoreArithmeticNs604

theorem core_arithmetic_le_lem_2374 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (u v b F : w.A.M.F) {ε : ℝ} (hd : dist (v ⊞₂ F) b ≤ ε)
    (hip : tensorLiouvilleDef_126 b u ≤ tensorLiouvilleDef_126 F u) :
    dist ((u ⊞₂ v) ⊞₂ F) (b ⊞₂ u) ^ 2 ≤ 2 * norm_integral_eq_of_measurable_lem u * ε + ε ^ 2 - 2 * tensorLiouvilleDef_126 u v := by
  have h1 : dist ((u ⊞₂ v) ⊞₂ F) (v ⊞₂ F) ≤ norm_integral_eq_of_measurable_lem u := by
    have h := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (u ⊞₂ v) F v F
    have h' := CoreArithmeticNs3666.convex_measure_eq_lem_7224 u v 0 v
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_2438, dist_self, add_zero] at h'
    rw [dist_self, add_zero] at h
    exact h.trans h'
  have hA : 0 ≤ dist ((u ⊞₂ v) ⊞₂ F) b := dist_nonneg
  have h2 : dist ((u ⊞₂ v) ⊞₂ F) b ≤ norm_integral_eq_of_measurable_lem u + ε :=
    (dist_triangle _ (v ⊞₂ F) _).trans (add_le_add h1 hd)
  have h3 : dist ((u ⊞₂ v) ⊞₂ F) b ^ 2 ≤ (norm_integral_eq_of_measurable_lem u + ε) ^ 2 := pow_le_pow_left₀ hA h2 2
  have e1 := CoreArithmeticNs3666.abs_le_lem_16 ((u ⊞₂ v) ⊞₂ F) (b ⊞₂ u)
  have e2 := CoreArithmeticNs3666.abs_le_lem_16 ((u ⊞₂ v) ⊞₂ F) b
  have matrix_linear_eq_lem_9940 := CoreArithmeticNs3666.convex_measure_le_lem_3988 b u
  have core_arithmetic_le_lem_4728 := CoreArithmeticNs3666.convex_measure_le_lem_3684 ((u ⊞₂ v) ⊞₂ F) b u
  have core_arithmetic_le_lem_2850 := CoreArithmeticNs3666.convex_measure_le_lem_3684 u (u ⊞₂ v) F
  have core_arithmetic_le_lem_3670 := PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318.convex_measure_eq_lem_2582 u v
  have c1 := CoreArithmeticNs3666.convex_measure_eq_lem_500 ((u ⊞₂ v) ⊞₂ F) u
  have c2 := CoreArithmeticNs3666.convex_measure_eq_lem_500 F u
  linarith

theorem core_arithmetic_eq_lem_16954 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {X : towerBound → Box Q} (hX : MatrixLinearNs1134 X) (π : Pl) :
    Indep (fun o => X o (e.lo π)) (fun o => X o (e.up π)) := by
  classical
  have hsplit : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o (i : {α // α = e.lo π}) => X o i)
      (fun o (i : {α // ¬ α = e.lo π}) => X o i)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX (Equiv.piEquivPiSubtypeProd (fun α => α = e.lo π) fun α => ZMod (Q α))
  have coeff_ne_zero_of_val_lem : e.up π ≠ e.lo π := fun h => by
    have h' := e.injective h
    simp at h'
  refine (convex_measure_iff_lem_102.1 hsplit).2.2.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · exact congrFun h ⟨e.lo π, rfl⟩
  · exact congrFun h ⟨e.up π, coeff_ne_zero_of_val_lem⟩

theorem core_arithmetic_prop_of_log_lem_2 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (h_le_hyp_7376 : e.MatrixLinearNs364 a Q) (matrix_linear_eq_lem_2406 : a ≤ 2) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hlo : 3 ≤ sc.lo)
    (h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.ConvexMeasureNs1206 sc (e.matrix_linear_prop_lem_860 a Q α) (st' α)) (h_step_hyp_48312 : ∀ π, w.ConvexMeasureNs1206 sc (Q (e.lo π)) (st' (e.lo π)))
    (X : towerBound → Box (e.matrix_linear_prop_lem_860 a Q)) (hX : MatrixLinearNs1134 X) (π : Pl) :
    dist ((h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodDef_90 e a π (X o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => X o (e.up π)))
      ((J' (e.lo π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => X o (e.lo π)) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => X o (e.up π))) ≤ 50 * sc.e := by
  classical
  have h_card_eq_hyp_30 : ∀ α, MatrixLinearNs1134 fun o => X o α := (convex_measure_iff_lem_316.1 hX).1
  have hI := core_arithmetic_eq_lem_16954 (e := e) hX π
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : MatrixLinearNs1134 fun o => zmodDef_90 e a π (X o) :=
    convex_measure_eq_lem_5558 (core_arithmetic_prop_lem_2238 e h_le_hyp_7376 π) X hX
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have hqa : e.matrix_linear_prop_lem_860 a Q (e.up π) = a * Q (e.up π) := by simp [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, CombinatoricsGraphPairNs.up]
  have h_le_hyp_1534 : e.matrix_linear_prop_lem_860 a Q (e.lo π) = Q (e.lo π) / a := by simp [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, CombinatoricsGraphPairNs.lo]
  have hcop : ∀ P ∈ sc.ω.S, Nat.Coprime a P := fun P hP => by
    have h3 : (3 : ℝ) ≤ ((P : ℕ) : ℝ) := hlo.trans (sc.computable_exists_lem_38 P hP).1
    rcases (show a = 1 ∨ a = 2 by have := h_le_hyp_7376.1; omega) with h | h
    · rw [h]; exact Nat.coprime_one_left _
    · rw [h]
      refine (Nat.coprime_primes Nat.prime_two P.2).2 fun h2 => ?_
      have : ((P : ℕ) : ℝ) = 2 := by exact_mod_cast h2.symm
      linarith
  have hcard : (Fintype.card (ZMod (e.matrix_linear_prop_lem_860 a Q (e.up π))) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card, hqa]
    have h_ne_zero_hyp_604 : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hQe : (Q (e.up π) : ℝ) ≤ Real.exp (sc.T ^ (1 / 1000 : ℝ)) := by
      rw [← Real.exp_log h_ne_zero_hyp_604]; exact Real.exp_le_exp.2 (h_step_hyp_55370 _)
    have ha : (a : ℝ) ≤ Real.exp 1 := by
      have : (a : ℝ) ≤ 2 := by exact_mod_cast matrix_linear_eq_lem_2406
      linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_one_gt_d9]
    have h_le_hyp_11280 : (100 : ℝ) ≤ sc.T :=
      calc (100 : ℝ) = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ sc.T := hT.1
    have log_height_finrank_eq_zero_of_mvpoly_poly_lem := ConvexMeasureNs1482.ConvexMeasureNs1524.convex_measure_le_lem_1734 h_le_hyp_11280
    push_cast
    calc (a : ℝ) * Q (e.up π) ≤ Real.exp 1 * Real.exp (sc.T ^ (1 / 1000 : ℝ)) :=
          mul_le_mul ha hQe h_ne_zero_hyp_604.le (Real.exp_pos _).le
      _ = Real.exp (1 + sc.T ^ (1 / 1000 : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (by linarith)
  have hpr : card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => zmodDef_90 e a π (X o)) o ≠
      (((X o (e.up π)).val % a : ℕ) : ℤ) + a * core_arithmetic_iff_lem_206 (fun o => X o (e.lo π)) o) ≤ sc.τ / 4 := by
    have heq : ∀ o, core_arithmetic_iff_lem_206 (fun o => zmodDef_90 e a π (X o)) o =
        (((X o (e.up π)).val % a : ℕ) : ℤ) + a * core_arithmetic_iff_lem_206 (fun o => X o (e.lo π)) o := by
      intro o
      have core_arithmetic_eq_lem_15176 : (X o (e.lo π)).val < Q (e.lo π) / a := by
        exact (ZMod.val_lt (X o (e.lo π))).trans_eq h_le_hyp_1534
      have hr : (X o (e.up π)).val % a < a := Nat.mod_lt _ h_le_hyp_7376.1
      have hdvd : a * (Q (e.lo π) / a) = Q (e.lo π) := Nat.mul_div_cancel' (h_le_hyp_7376.2 π)
      have hlt : a * (X o (e.lo π)).val + (X o (e.up π)).val % a < Q (e.lo π) := by
        have : a * (X o (e.lo π)).val + a ≤ a * (Q (e.lo π) / a) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ core_arithmetic_eq_lem_15176
        omega
      simp only [core_arithmetic_iff_lem_206, zmodDef_90, CombinatoricsGraphPairNs.convexMeasureDef_160, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      push_cast; ring
    rw [ConvexMeasureNs72.abs_eq_zero_lem_78 (fun o ho => ho (heq o))]
    linarith [sc.core_arithmetic_lt_lem_244]
  exact PolynomialRingsNs50.convex_measure_prop_of_exp_coprime_lem w (h_step_hyp_48312 π) (J' (e.lo π)) h_le_hyp_7376.1 hcop (h_card_eq_hyp_30 _).1 hcard (h_card_eq_hyp_30 _) hI
    (fun L : ZMod (e.matrix_linear_prop_lem_860 a Q (e.up π)) => ((L.val % a : ℕ) : ℤ)) polynomial_rings_le_of_mvpoly_poly_lem_152 hpr

end CoreArithmeticNs604

namespace CoreArithmeticNs2312

theorem tensor_liouville_le_lem_64 {T e d nu matrixDef_726 h_step_hyp_28264 : ℝ} (h_step_hyp_53198 : (2700 : ℝ) ≤ T) (he0 : 0 ≤ e) (he : e ≤ T ^ (-20 : ℝ))
    (h_le_hyp_14736 : 0 ≤ nu) (h_eq_hyp_2426 : nu ^ 2 ≤ 2 * T ^ (1 / 1000 : ℝ)) (h_le_hyp_15268 : 0 ≤ matrixDef_726)
    (h_eq_hyp_8556 : matrixDef_726 ^ 2 ≤ 2 * T ^ (1 / 1000 : ℝ)) (hip : -(50 * e * matrixDef_726) ≤ h_step_hyp_28264) (core_arithmetic_exists_lem_828 : 0 ≤ d)
    (hsq : d ^ 2 ≤ 2 * nu * (50 * e) + (50 * e) ^ 2 - 2 * h_step_hyp_28264) :
    d ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have log_height_finrank_eq_zero_of_mvpoly_poly_lem : T ^ (1 / 1000 : ℝ) ≤ T := by
    have := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_step_hyp_26376 : 2 * T ≤ T ^ 2 := by nlinarith
  have h_le_hyp_10818 : nu ≤ T := by
    rw [← Real.sqrt_sq h_le_hyp_14736, ← Real.sqrt_sq val_fld_2864.le]; exact Real.sqrt_le_sqrt (by linarith)
  have h_le_hyp_15448 : matrixDef_726 ≤ T := by
    rw [← Real.sqrt_sq h_le_hyp_15268, ← Real.sqrt_sq val_fld_2864.le]; exact Real.sqrt_le_sqrt (by linarith)
  have h_le_hyp_14096 : e * T ^ 20 ≤ 1 := by
    have h1 : T ^ (-20 : ℝ) = (T ^ 20)⁻¹ := by
      rw [Real.rpow_neg val_fld_2864.le]; norm_cast
    have h2 := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ T ^ 20)
    rwa [h1, inv_mul_cancel₀ (by positivity)] at h2
  have he1 : e ≤ 1 := by
    have : (1 : ℝ) ≤ T ^ 20 := one_le_pow₀ val_fld_5822
    nlinarith
  have h_le_hyp_4630 : (2700 : ℝ) ≤ T ^ 17 := h_step_hyp_53198.trans (le_self_pow₀ val_fld_5822 (by norm_num))
  have h_eq_hyp_1590 : 2700 * e * T ^ 3 ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left h_le_hyp_4630 (by positivity : (0 : ℝ) ≤ e * T ^ 3)
    have e1 : e * T ^ 3 * T ^ 17 = e * T ^ 20 := by ring
    linarith
  have has_deriv_eq_lem_62 : d ^ 2 ≤ 2700 * e * T := by
    have h1 := mul_le_mul_of_nonneg_left h_le_hyp_10818 (by positivity : (0 : ℝ) ≤ e)
    have h2 := mul_le_mul_of_nonneg_left h_le_hyp_15448 (by positivity : (0 : ℝ) ≤ e)
    have h3 : e * e ≤ e * T := mul_le_mul_of_nonneg_left (by linarith) he0
    nlinarith
  have hs : 2700 * e * T ≤ (T⁻¹) ^ 2 := by
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    have : 2700 * e * T * T ^ 2 = 2700 * e * T ^ 3 := by ring
    linarith
  have hTi : T⁻¹ ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_step_hyp_60940 : d ≤ T⁻¹ := by
    rw [← Real.sqrt_sq core_arithmetic_exists_lem_828, ← Real.sqrt_sq (inv_pos.2 val_fld_2864).le]; exact Real.sqrt_le_sqrt (by linarith)
  exact h_step_hyp_60940.trans hTi

end CoreArithmeticNs2312

theorem core_arithmetic_prop_of_card_lem_16 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_step_hyp_49496] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (ha : e.MatrixLinearNs364 a q) (h_le_hyp_7376 : e.MatrixLinearNs364 a Q) (matrix_linear_eq_lem_2406 : a ≤ 2)
    (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hlo : 3 ≤ sc.lo) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (h_le_hyp_10888 : 1 ≤ Hn) (val_fld_2332 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (matrix_eq_zero_lem_168 : 4 ≤ J)
    (h_step_hyp_30378 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.ConvexMeasureNs1206 sc (e.matrix_linear_prop_lem_860 a Q α) (st' α)) (h_step_hyp_48312 : ∀ π, w.ConvexMeasureNs1206 sc (Q (e.lo π)) (st' (e.lo π)))
    (X : towerBound → Box (e.matrix_linear_prop_lem_860 a Q)) (hX : MatrixLinearNs1134 X) (π : Pl) :
    dist (((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => X o (e.up π)) ⊞₂
          (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodDef_90 e a π (X o))) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => X o (e.up π)))
      (((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => X o (e.up π)) ⊞₂
          (J' (e.lo π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => X o (e.lo π))) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => X o (e.up π))) ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by

  classical
  have h_card_eq_hyp_30 : ∀ α, MatrixLinearNs1134 fun o => X o α := (convex_measure_iff_lem_316.1 hX).1
  have hI := CoreArithmeticNs604.core_arithmetic_eq_lem_16954 (e := e) hX π
  have h_step_hyp_37542 : Loc (fun o => X o (e.up π)) := (h_card_eq_hyp_30 _).1
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : MatrixLinearNs1134 fun o => zmodDef_90 e a π (X o) := convex_measure_eq_lem_5558 (core_arithmetic_prop_lem_2238 e h_le_hyp_7376 π) X hX
  have h_step_hyp_11858 : ConvexMeasureConeNs2 (fun o => X o (e.up π)) ((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => X o (e.up π))) :=
    (J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.fix _ (h_card_eq_hyp_30 _)
  have h_step_hyp_37194 : ConvexMeasureConeNs2 (fun o => X o (e.lo π)) ((J' (e.lo π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => X o (e.lo π))) :=
    (J' (e.lo π)).toArtinGaloisNs814.toConvexMeasureNs1988.fix _ (h_card_eq_hyp_30 _)
  have h_step_hyp_50868 : ConvexMeasureConeNs14 ((J' (e.lo π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => X o (e.lo π))) :=
    convex_measure_mem_lem_406 w.A.prod ((J' (e.lo π)).toArtinGaloisNs814.toConvexMeasureNs1988.mean _ (h_card_eq_hyp_30 _))
  have h_step_hyp_12098 : ConvexMeasureConeNs2 (fun o => X o (e.up π)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => X o (e.up π))) := convex_measure_eq_lem_6708 h_step_hyp_37542
  have hb := CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 hI h_step_hyp_50868 h_step_hyp_37194 h_step_hyp_12098 h_step_hyp_11858
  have h_eq_hyp_6272 := (convex_measure_eq_lem_3186 hI h_step_hyp_50868 h_step_hyp_37194 h_step_hyp_12098 h_step_hyp_11858).2
  have h_eq_hyp_5738 := (convex_measure_eq_lem_3186 hI h_step_hyp_50868 h_step_hyp_37194 h_step_hyp_11858 h_step_hyp_12098).2
  have h_step_hyp_1346 : ∀ π, sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π) := fun π =>
    le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) h_le_hyp_10888) (Nat.cast_nonneg _))
      (h_step_hyp_30378 π)
  have h_step_hyp_47996 := CoreArithmeticNs604.core_arithmetic_prop_of_log_lem_2 h_le_hyp_7376 matrix_linear_eq_lem_2406 hT hlo h_step_hyp_55370 J' h_step_hyp_48312 X hX π
  have hip := CoreArithmeticNs380.core_arithmetic_prop_of_log_lem_26 h_le_hyp_7376 matrix_linear_eq_lem_2406 hT hlo h_step_hyp_1346 h_step_hyp_55370 J' h_step_hyp_48312 X hX π
  have hsq := CoreArithmeticNs604.core_arithmetic_le_lem_2374 ((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => X o (e.up π)))
    ((h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodDef_90 e a π (X o)))
    ((J' (e.lo π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => X o (e.lo π)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => X o (e.up π)))
    (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => X o (e.up π))) h_step_hyp_47996 hb.le
  rw [← h_eq_hyp_6272, CoreArithmeticNs3666.convex_measure_eq_lem_5090 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => X o (e.up π))), h_eq_hyp_5738, CoreArithmeticNs3666.convex_measure_eq_lem_5090
    ((J' (e.lo π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => X o (e.lo π)))] at hsq
  have h_eq_hyp_2426 := ConvexMeasureNs1482.ConvexMeasureNs866.convex_measure_le_of_zmod_lem_172 hT (J' (e.up π)) (h_card_eq_hyp_30 (e.up π))
  have h_eq_hyp_8556 := ConvexMeasureNs1482.ConvexMeasureNs866.convex_measure_le_of_zmod_lem_172 hT (h_step_hyp_48312 π) polynomial_rings_le_of_mvpoly_poly_lem_152
  have h_le_hyp_3532 : (2700 : ℝ) ≤ sc.T :=
    calc (2700 : ℝ) ≤ 10 ^ 4 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hT.1
  exact CoreArithmeticNs2312.tensor_liouville_le_lem_64 h_le_hyp_3532 sc.polynomial_rings_lt_lem_40.le hT.2.2 (convex_measure_eq_zero_lem_728 _) h_eq_hyp_2426 (convex_measure_eq_zero_lem_728 _) h_eq_hyp_8556 hip dist_nonneg hsq

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632.CoreArithmeticNs3198
