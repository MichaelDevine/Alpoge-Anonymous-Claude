import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1598

open Arithmetic2.Hyperbolic

variable {N n : ℕ}

theorem log_sum_le_lem_104 (h_eq_hyp_4872 : CoreArithmeticStruct482) {y : Space2 N} (hy : y ≠ 0) {V : Fin n → Space2 N}
    (hV : 0 < matrixMatrixDef_4 (Fin.cons y V : Fin (n + 1) → Space2 N)) :
    (n : ℝ) - ∑ j, matrixNormDef y (V j) ≤
      -Real.log (matrixMatrixDef_4 (Fin.cons y V : Fin (n + 1) → Space2 N)) + (n + 1) * Real.log (matrixNormSumDef y) := by
  set S := ∑ j, matrixNormDef y (V j) with h_step_hyp_43226
  set g := matrixMatrixDef_4 (Fin.cons y V : Fin (n + 1) → Space2 N) with hg
  have hG := (h_eq_hyp_4872 N n).2 y hy
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => ((hG.2 (V j)).2.1)
  have hle : g ≤ matrixNormSumDef y ^ (n + 1) * (S / n) ^ n := hG.1 V
  have mvpoly_poly_tot_deg_le_lem_206 : 0 < matrixNormSumDef y ^ (n + 1) * (S / n) ^ n := lt_of_lt_of_le hV hle
  have ha : matrixNormSumDef y ^ (n + 1) ≠ 0 := fun h => by rw [h, zero_mul] at mvpoly_poly_tot_deg_le_lem_206; exact lt_irrefl _ mvpoly_poly_tot_deg_le_lem_206
  have hb : (S / n) ^ n ≠ 0 := fun h => by rw [h, mul_zero] at mvpoly_poly_tot_deg_le_lem_206; exact lt_irrefl _ mvpoly_poly_tot_deg_le_lem_206
  have diff_on_diff_exists_lem_8 : Real.log g ≤ (n + 1) * Real.log (matrixNormSumDef y) + n * Real.log (S / n) := by
    have := Real.log_le_log hV hle
    rw [Real.log_mul ha hb, Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have h_eq_hyp_322 : (n : ℝ) * Real.log (S / n) ≤ S - n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp [h_step_hyp_43226]
    · have hn : (0 : ℝ) < n := by exact_mod_cast hpos
      have hSn : S / n ≠ 0 := fun h => hb (by rw [h]; exact zero_pow hpos.ne')
      have h_lt_hyp_2038 : 0 < S / n := lt_of_le_of_ne (div_nonneg hS0 hn.le) (Ne.symm hSn)
      have := Real.log_le_sub_one_of_pos h_lt_hyp_2038
      calc (n : ℝ) * Real.log (S / n) ≤ n * (S / n - 1) := mul_le_mul_of_nonneg_left this hn.le
        _ = S - n := by field_simp
  linarith

private lemma norm_eq_of_matrix_lem_16 {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) (V : Space2 k) :
    convexMeasureDef_116 H (c • V) = ‖c‖ ^ 2 * convexMeasureDef_116 H V := by
  unfold convexMeasureDef_116
  rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star c = (starRingEnd ℂ) c from rfl, RCLike.mul_conj]; push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

private lemma matrix_eq_of_cont_lem_2 {k : ℕ} :
    Continuous fun p : (Fin k → Fin k → ℂ) × Space2 k => convexMeasureDef_116 (Matrix.of p.1) p.2 := by
  unfold convexMeasureDef_116
  refine Complex.continuous_re.comp ?_
  refine Continuous.dotProduct (by fun_prop) ?_
  exact Continuous.matrix_mulVec (by exact continuous_fst) continuous_snd

theorem sum_le_of_analytic_lem (formHeight : IsContMatrixAbsExistsPred2) (C : MatrixLinearClassesNs N n) {δ : ℝ} {φ : Space2 N → ℝ}
    (hφ : IsMatrixLinearNeZeroPred2 φ) {X : ℂ → Space2 N} {b : ℂ → Fin n → Space2 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.matrix_linear_nonempty_lem_12)
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.sum_eq_lem_32 δ φ (X z) (b z j) ≤ n) :
    ∑ j, Real.circleAverage (fun z => C.sum_eq_lem_32 δ φ (X z) (z • b z j)) 0 1 ≤ n := by
  obtain ⟨H, h_ne_zero_hyp_124, hH⟩ := (formHeight N n C δ φ hφ).1
  have h_step_hyp_52550 : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hcont : ∀ j, ContinuousOn (fun z => C.sum_eq_lem_32 δ φ (X z) (z • b z j)) (sphere (0 : ℂ) 1) := by
    intro j
    have h_card_eq_hyp_30 : ContinuousOn X (closedBall (0 : ℂ) 1) := fun z hz => (hX z hz).continuousAt.continuousWithinAt
    have hbc : ContinuousOn b (closedBall (0 : ℂ) 1) := fun z hz => (hb z hz).continuousAt.continuousWithinAt
    have h_cont_hyp_184 : ContinuousOn (fun z => H (X z)) (closedBall (0 : ℂ) 1) := h_ne_zero_hyp_124.comp h_card_eq_hyp_30 fun z hz => hXC z hz
    have hV : ContinuousOn (fun z : ℂ => z • b z j) (closedBall (0 : ℂ) 1) :=
      continuousOn_id.smul (continuous_apply j |>.comp_continuousOn hbc)
    have hQ := (matrix_eq_of_cont_lem_2 (k := N)).comp_continuousOn (h_cont_hyp_184.prodMk hV)
    refine (hQ.mono h_step_hyp_52550).congr fun z hz => ?_
    rw [(hH (X z) (hXC z (h_step_hyp_52550 hz))).2]
    rfl
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      CircleIntegrable (fun z => C.sum_eq_lem_32 δ φ (X z) (z • b z j)) 0 1 :=
    fun j _ => (hcont j).circleIntegrable zero_le_one
  rw [← Real.circleAverage_fun_sum hint]
  refine Real.circleAverage_mono_on_of_le_circle ?_ fun z hz => ?_
  · exact (continuousOn_finsetSum _ fun j _ => hcont j).circleIntegrable zero_le_one
  · rw [abs_one] at hz
    have matrix_linear_eq_lem_13028 : ‖z‖ = 1 := by simpa using hz
    have h_eq_hyp_8498 := hXC z (h_step_hyp_52550 hz)
    calc ∑ j, C.sum_eq_lem_32 δ φ (X z) (z • b z j) = ∑ j, C.sum_eq_lem_32 δ φ (X z) (b z j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(hH (X z) h_eq_hyp_8498).2, (hH (X z) h_eq_hyp_8498).2, norm_eq_of_matrix_lem_16, matrix_linear_eq_lem_13028, one_pow, one_mul]
      _ ≤ n := hs z hz

end Arithmetic2.Hyperbolic.ConvexMeasureNs1598
