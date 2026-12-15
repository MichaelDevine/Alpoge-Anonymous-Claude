import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428MatrixLinear320
set_option autoImplicit false

namespace MatrixLinearNs2372.MatrixLinearNs1428

open scoped NNReal ENNReal

section h_step_hyp_48710

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type}

private noncomputable def contDef_8 (a : ℂ) (ℓ : E →L[ℂ] ℂ) (k : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => E) ℂ :=
  (a / k.factorial) • (ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ).compContinuousLinearMap
    fun _ => ℓ

private theorem core_arithmetic_eq_lem_15094 (a : ℂ) (ℓ : E →L[ℂ] ℂ) (k : ℕ) (y : E) :
    contDef_8 a ℓ k (fun _ => y) = a * ℓ y ^ k / k.factorial := by
  simp [contDef_8, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const,
    List.prod_replicate]
  ring

private theorem norm_le_lem_312 (a : ℂ) (ℓ : E →L[ℂ] ℂ) (k : ℕ) :
    ‖contDef_8 a ℓ k‖ ≤ ‖a‖ * ‖ℓ‖ ^ k / k.factorial := by
  have artin_galois_eq_lem_782 : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ‖ ≤ 1 := by
    simp
  calc ‖contDef_8 a ℓ k‖
      ≤ ‖a / k.factorial‖ * ‖(ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ).compContinuousLinearMap
          fun _ => ℓ‖ := norm_smul_le _ _
    _ ≤ ‖a / k.factorial‖ * (‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ‖ * ∏ _i : Fin k, ‖ℓ‖) := by
        gcongr
        exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖a / k.factorial‖ * (1 * ∏ _i : Fin k, ‖ℓ‖) := by gcongr
    _ = ‖a‖ * ‖ℓ‖ ^ k / k.factorial := by
        simp [Finset.prod_const]
        ring

private theorem exp_le_lem_624 {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (k : ℕ) :
    x ^ k / k.factorial ≤ Real.exp (r * x) / r ^ k := by
  have h := Real.pow_div_factorial_le_exp (r * x) (by positivity) k
  rw [mul_pow] at h
  rw [le_div_iff₀ (by positivity)]
  calc x ^ k / k.factorial * r ^ k = r ^ k * x ^ k / k.factorial := by ring
    _ ≤ Real.exp (r * x) := h

variable (c : ι → ℂ) (ℓ : ι → E →L[ℂ] ℂ) {r : ℝ}

private theorem core_arithmetic_eq_of_exp_norm_lem (hr : 0 < r)
    (hs : Summable fun n => ‖c n‖ * Real.exp (r * ‖ℓ n‖)) (k : ℕ) :
    Summable fun n => contDef_8 (c n) (ℓ n) k := by
  refine Summable.of_norm_bounded (g := fun n => ‖c n‖ * Real.exp (r * ‖ℓ n‖) / r ^ k)
    (hs.div_const (r ^ k)) fun n => ?_
  refine (norm_le_lem_312 _ _ _).trans ?_
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (exp_le_lem_624 (norm_nonneg (ℓ n)) hr k)
    (norm_nonneg _)

private theorem has_sum_sum_eq_of_exp_norm_lem (hr : 0 < r)
    (hs : Summable fun n => ‖c n‖ * Real.exp (r * ‖ℓ n‖)) {y : E} (hy : ‖y‖ < r) :
    HasSum (fun k => (∑' n, contDef_8 (c n) (ℓ n) k) fun _ => y)
      (∑' n, c n * Complex.exp (ℓ n y)) := by
  set G : ℕ × ι → ℂ := fun q => c q.2 * ℓ q.2 y ^ q.1 / q.1.factorial with hG
  have artin_galois_le_lem_3434 : ∀ n, HasSum (fun k => ‖c n‖ * ‖ℓ n y‖ ^ k / k.factorial)
      (‖c n‖ * Real.exp ‖ℓ n y‖) := fun n => by
    have h := (NormedSpace.expSeries_div_hasSum_exp ‖ℓ n y‖).mul_left ‖c n‖
    rw [← Real.exp_eq_exp_ℝ] at h
    simpa [mul_div_assoc] using h
  have hbound : ∀ n, ‖c n‖ * Real.exp ‖ℓ n y‖ ≤ ‖c n‖ * Real.exp (r * ‖ℓ n‖) := fun n => by
    gcongr
    calc ‖ℓ n y‖ ≤ ‖ℓ n‖ * ‖y‖ := (ℓ n).le_opNorm y
      _ ≤ ‖ℓ n‖ * r := by gcongr
      _ = r * ‖ℓ n‖ := mul_comm _ _
  have h_sum_mem_hyp_98 : Summable fun q : ι × ℕ => ‖c q.1‖ * ‖ℓ q.1 y‖ ^ q.2 / q.2.factorial := by
    rw [summable_prod_of_nonneg (fun q => by positivity)]
    refine ⟨fun n => (artin_galois_le_lem_3434 n).summable, ?_⟩
    refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun k => by positivity) (fun n => ?_) hs
    rw [(artin_galois_le_lem_3434 n).tsum_eq]
    exact hbound n
  have hsum : Summable G := by
    refine Summable.of_norm_bounded
      (g := fun q : ℕ × ι => ‖c q.2‖ * ‖ℓ q.2 y‖ ^ q.1 / q.1.factorial) h_sum_mem_hyp_98.prod_symm
      fun q => le_of_eq ?_
    simp [hG, norm_pow]
  have hcol : ∀ k, HasSum (fun n => G (k, n)) ((∑' n, contDef_8 (c n) (ℓ n) k) fun _ => y) := by
    intro k
    have h := ((core_arithmetic_eq_of_exp_norm_lem c ℓ hr hs k).hasSum).mapL
      (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => E) ℂ fun _ => y)
    simpa [hG, core_arithmetic_eq_lem_15094] using h
  have h_has_sum_hyp : ∀ n, HasSum (fun k => (G ∘ Equiv.prodComm ι ℕ) (n, k)) (c n * Complex.exp (ℓ n y)) := by
    intro n
    have h := (NormedSpace.expSeries_div_hasSum_exp (ℓ n y)).mul_left (c n)
    rw [← Complex.exp_eq_exp_ℂ] at h
    simpa [hG, mul_div_assoc] using h
  have hswap : HasSum (G ∘ Equiv.prodComm ι ℕ) (∑' q, G q) :=
    (Equiv.hasSum_iff (Equiv.prodComm ι ℕ)).mpr hsum.hasSum
  rw [(hswap.prod_fiberwise h_has_sum_hyp).tsum_eq]
  exact hsum.hasSum.prod_fiberwise hcol

private theorem sum_eq_of_exp_norm_lem_2 (hr : 0 < r)
    (hs : Summable fun n => ‖c n‖ * Real.exp (r * ‖ℓ n‖)) :
    HasFPowerSeriesOnBall (fun y => ∑' n, c n * Complex.exp (ℓ n y))
      (fun k => ∑' n, contDef_8 (c n) (ℓ n) k) 0 (ENNReal.ofReal r) where
  r_le := by
    rw [ENNReal.ofReal]
    refine FormalMultilinearSeries.le_radius_of_bound _ (∑' n, ‖c n‖ * Real.exp (r * ‖ℓ n‖))
      fun k => ?_
    have h : ‖∑' n, contDef_8 (c n) (ℓ n) k‖ ≤
        (∑' n, ‖c n‖ * Real.exp (r * ‖ℓ n‖)) / r ^ k := by
      refine tsum_of_norm_bounded (hs.hasSum.div_const (r ^ k)) fun n => ?_
      refine (norm_le_lem_312 _ _ _).trans ?_
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (exp_le_lem_624 (norm_nonneg (ℓ n)) hr k)
        (norm_nonneg _)
    have hrk : 0 < r ^ k := by positivity
    calc ‖∑' n, contDef_8 (c n) (ℓ n) k‖ * ((r.toNNReal : ℝ) ^ k)
        = ‖∑' n, contDef_8 (c n) (ℓ n) k‖ * r ^ k := by rw [Real.coe_toNNReal _ hr.le]
      _ ≤ (∑' n, ‖c n‖ * Real.exp (r * ‖ℓ n‖)) / r ^ k * r ^ k := by gcongr
      _ = ∑' n, ‖c n‖ * Real.exp (r * ‖ℓ n‖) := div_mul_cancel₀ _ hrk.ne'
  r_pos := ENNReal.ofReal_pos.mpr hr
  hasSum := by
    intro y hy
    rw [Metric.eball_ofReal, mem_ball_zero_iff] at hy
    simpa using has_sum_sum_eq_of_exp_norm_lem c ℓ hr hs hy

end h_step_hyp_48710

theorem core_arithmetic_eq_lem_5818 : HasSumDerivExpStruct := by
  intro E _ _ ι c ℓ v r hr hs
  set a : ι → ℂ := fun n => c n * Complex.exp (ℓ n v) with ha
  have hsa : Summable fun n => ‖a n‖ * Real.exp (r * ‖ℓ n‖) := by
    refine hs.congr fun n => ?_
    simp [ha, Complex.norm_exp, Real.exp_add, mul_assoc]
  have hps := sum_eq_of_exp_norm_lem_2 a ℓ hr hsa
  have hF : (fun y => ∑' n, c n * Complex.exp (ℓ n y)) =
      (fun y => ∑' n, a n * Complex.exp (ℓ n y)) ∘ fun y => y - v := by
    funext y
    simp only [Function.comp_apply, ha, map_sub, Complex.exp_sub, mul_assoc]
    congr 1
    funext n
    rw [mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
  have h_step_hyp_44508 : HasFPowerSeriesOnBall (fun y => ∑' n, c n * Complex.exp (ℓ n y))
      (fun k => ∑' n, contDef_8 (a n) (ℓ n) k) v (ENNReal.ofReal r) := by
    have h := hps.comp_sub v
    rw [zero_add] at h
    rw [hF]
    exact h
  refine ⟨h_step_hyp_44508.analyticAt, fun z => ?_⟩
  rw [h_step_hyp_44508.hasFPowerSeriesAt.hasFDerivAt.fderiv, continuousMultilinearCurryFin1_apply]
  have h_eq_hyp_142 : (Fin.snoc (0 : Fin 0 → E) z : Fin 1 → E) = fun _ => z := by
    funext i
    fin_cases i
    rfl
  rw [h_eq_hyp_142]
  have h := ((core_arithmetic_eq_of_exp_norm_lem a ℓ hr hsa 1).hasSum).mapL
    (ContinuousMultilinearMap.apply ℂ (fun _ : Fin 1 => E) ℂ fun _ => z)
  convert h using 1
  · funext n
    simp [core_arithmetic_eq_lem_15094, ha]
    ring
  · rfl

end MatrixLinearNs2372.MatrixLinearNs1428
