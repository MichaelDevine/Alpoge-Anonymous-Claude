module
public import Proofs.MatrixLinear.ConvexMeasureNs842ConvexMeasureLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLawsConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs842
open CoreArithmeticNs3666 ConvexMeasureNs262 ConvexMeasureNs826
universe u

section CoreArithmeticNs908
variable {L : Type*} [CoreArithmeticExtendNs4 L] {Z y : FilteredRingGrading L} {ξ : ℝ}

theorem convex_measure_le_lem_2042 (hy : y.ConvexMeasureNs78 ξ) (b : ℝ) : Z.step (b + ξ) ≤ (Z ⊞₂ y).step b := by
  have h := FilteredRingGrading.convex_measure_le_lem_2472 Z y (b + ξ) (-ξ)
  rwa [hy.low _ le_rfl, inf_top_eq, add_neg_cancel_right] at h

theorem convex_measure_le_lem_2388 (hy : y.ConvexMeasureNs78 ξ) (b : ℝ) : (Z ⊞₂ y).step b ≤ Z.step (b - ξ) := by
  rw [Z.left (b - ξ), FilteredRingGrading.convex_measure_prop_lem_1492]
  refine le_iInf₂ fun c hc => iInf₂_le_of_le (c + ξ) (mem_Iio.2 (by linarith [mem_Iio.1 hc])) (iSup_le fun a => ?_)
  rcases le_or_gt c a with h | h
  · exact inf_le_left.trans (Z.anti h)
  · rw [hy.high _ (by linarith), inf_bot_eq]
    exact bot_le

private theorem convex_measure_le_lem_4066 {ϱ : ℝ≥0} (h_lt_hyp_82 : ϱ ≠ 0) (hy : y.ConvexMeasureNs78 ξ) (b : ℝ) :
    Z.step ((b + ξ) / ϱ) ≤ (ϱ • Z ⊞₂ y).step b :=
  FilteredRingGrading.convex_measure_eq_lem_7182 h_lt_hyp_82 Z _ ▸ convex_measure_le_lem_2042 hy b

private theorem convex_measure_le_lem_1444 {ϱ : ℝ≥0} (h_lt_hyp_82 : ϱ ≠ 0) (hy : y.ConvexMeasureNs78 ξ) (b : ℝ) :
    (ϱ • Z ⊞₂ y).step b ≤ Z.step ((b - ξ) / ϱ) :=
  FilteredRingGrading.convex_measure_eq_lem_7182 h_lt_hyp_82 Z _ ▸ convex_measure_le_lem_2388 hy b

def MatrixLinearNs2798 (z : FilteredRingGrading L) (g r : ℝ) : ℝ := val (z.step (g - r)) - val (z.step (g + r))

theorem tendsto_eq_zero_lem_4 (z : FilteredRingGrading L) (g : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ MatrixLinearNs2798 z g r :=
  sub_nonneg.2 (FilteredRingGrading.convex_measure_le_lem_2072 (z.anti (by linarith)))

theorem tendsto_eq_lem_436 {z : FilteredRingGrading L} {g : ℝ} (sum_le_lem_288 : z.schemes_curves_eq_lem_2 {g} = 0) : Tendsto (MatrixLinearNs2798 z g) (𝓝 0) (𝓝 0) := by
  have c := (FilteredRingGrading.cont_eq_lem_342 z sum_le_lem_288).tendsto
  have h := (c.comp ((continuous_sub_left g).tendsto' 0 g (sub_zero g))).sub
    (c.comp ((by fun_prop : Continuous (g + ·)).tendsto' 0 g (add_zero g)))
  rwa [sub_self] at h
end CoreArithmeticNs908

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} (C : M.ConvexMeasureClassesNs) {z : M.F} {g : Fin (C.n + 1) → ℝ}
  (hg : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step (g j)) {y : κ → M.F} {ξ : ℝ} (hy : ∀ i, (y i).ConvexMeasureNs78 ξ)
  {ϱ : ℝ≥0} (h_lt_hyp_82 : ϱ ≠ 0)
include hg hy h_lt_hyp_82

omit [Fintype κ] in
theorem convex_measure_le_lem_3646 {b : ℝ} (j : Fin (C.n + 1)) (log_eventually_lem_8 : b ∉ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)) :
    (∀ i, C.c j ≤ (ϱ • z ⊞₂ y i).step b) ∨ ∀ i, (ϱ • z ⊞₂ y i).step b ≤ C.c j := by
  have pos : (0 : ℝ) < ϱ := by positivity
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at log_eventually_lem_8
  rcases hg j with h | h | h <;> rw [h]
  · exact .inr fun _ => le_top
  · exact .inl fun _ => bot_le
  · refine log_eventually_lem_8.imp (fun l i => (z.anti ?_).trans (convex_measure_le_lem_4066 h_lt_hyp_82 (hy i) b)) fun l i => (convex_measure_le_lem_1444 h_lt_hyp_82 (hy i) b).trans (z.anti ?_)
    · exact (div_le_iff₀ pos).2 (by linarith)
    · exact (le_div_iff₀ pos).2 (by linarith)

theorem card_sum_le_lem_82 (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (hξ : 0 ≤ ξ) (b : ℝ) :
    matrixLinearDef_900 (matrixDef_148 v fun i => (ϱ • z ⊞₂ y i).step b) - matrixLinearDef_900 (matrixDef_148 v fun i => C.convexMeasureDef_832 Unit ((ϱ • z ⊞₂ y i).step b)) ≤
      ∑ j, (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator (fun _ => Fintype.card κ * MatrixLinearNs2798 z (g j) (2 * ξ / ϱ)) b := by
  have pos : (0 : ℝ) < ϱ := by positivity
  have term (j) : 0 ≤ (Fintype.card κ : ℝ) * MatrixLinearNs2798 z (g j) (2 * ξ / ϱ) :=
    mul_nonneg (Nat.cast_nonneg _) (tendsto_eq_zero_lem_4 z _ (by positivity))
  by_cases sum_ne_zero_of_abs_lem : ∃ j, b ∈ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)
  · obtain ⟨j, hj⟩ := sum_ne_zero_of_abs_lem
    have cmp (k) : C.c k ≤ z.step ((b + ξ) / ϱ) ∨ z.step ((b + ξ) / ϱ) ≤ C.c k := by
      rcases hg k with h | h | h <;> rw [h]
      exacts [.inr le_top, .inl bot_le, (le_total _ (g k)).imp (z.anti ·) (z.anti ·)]
    refine (card_le_lem_414 core_arithmetic_eq_lem_15176 C (fun i => convex_measure_le_lem_4066 h_lt_hyp_82 (hy i) b) (fun i => convex_measure_le_lem_1444 h_lt_hyp_82 (hy i) b) cmp).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => indicator_nonneg (fun _ _ => term k) b) (Finset.mem_univ j))
    rw [indicator_of_mem hj]
    gcongr
    refine sub_le_sub (FilteredRingGrading.convex_measure_le_lem_2072 (z.anti ?_)) (FilteredRingGrading.convex_measure_le_lem_2072 (z.anti ?_))
    · rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.1]
    · rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.2]
  · push Not at sum_ne_zero_of_abs_lem
    rw [convex_measure_eq_lem_4184 core_arithmetic_eq_lem_15176 C fun k => convex_measure_le_lem_3646 C hg hy h_lt_hyp_82 k (sum_ne_zero_of_abs_lem k), sub_self]
    exact Finset.sum_nonneg fun k _ => indicator_nonneg (fun _ _ => term k) b

theorem card_sum_le_lem_132 (hm : M.mass_2 = 1) (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (hξ : 0 ≤ ξ) :
    diff_matrix_det_eq_lem v (fun i => ϱ • z ⊞₂ y i) 0 - diff_matrix_det_eq_lem v (fun i => C.convex_measure_eq_lem_2172 (ϱ • z ⊞₂ y i)) 0 ≤
      ∑ j, 2 * ξ * (Fintype.card κ * MatrixLinearNs2798 z (g j) (2 * ξ / ϱ)) := by
  have hm' : C.matrixLinearDef_1292.mass_2 = 1 := by
    rw [← hm]
    show matrixLinearDef_900 (⊤ : C.matrixLinearDef_1292.Sub Unit) = matrixLinearDef_900 (⊤ : M.Sub Unit)
    rw [← (C.convex_measure_iff_lem_188 Unit).choose_spec.2.1]
    exact (C.convex_measure_iff_lem_188 Unit).choose_spec.1 ⊤
  have I₁ := integrable_eq_lem_80 hm core_arithmetic_eq_lem_15176 (fun i => ϱ • z ⊞₂ y i) 0
  have I₂ := integrable_eq_lem_80 hm' core_arithmetic_eq_lem_15176 (fun i => C.convex_measure_eq_lem_2172 (ϱ • z ⊞₂ y i)) 0
  have I₃ (j) : Integrable ((Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      fun _ => (Fintype.card κ : ℝ) * MatrixLinearNs2798 z (g j) (2 * ξ / ϱ)) :=
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  rw [diff_matrix_det_eq_lem, diff_matrix_det_eq_lem, ← integral_sub I₁ I₂]
  refine (integral_mono (I₁.sub I₂) (integrable_finsetSum .univ fun j _ => I₃ j) fun b => ?_).trans_eq ?_
  · have := card_sum_le_lem_82 C hg hy h_lt_hyp_82 core_arithmetic_eq_lem_15176 hξ b
    simp only [IsMatrixCardMatrixLtPred, Pi.sub_apply, Pi.zero_apply, sub_zero, sub_sub_sub_cancel_right]
    exact this
  rw [integral_finsetSum _ fun j _ => I₃ j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
  ring

omit hg hy h_lt_hyp_82 [Fintype ρ] [DecidableEq ρ] in
theorem tendsto_card_sum_eq_lem (sum_le_lem_288 : ∀ a, z.schemes_curves_eq_lem_2 {a} = 0) :
    Tendsto (fun ϱ : ℝ≥0 => ∑ j, 2 * ξ * (Fintype.card κ * MatrixLinearNs2798 z (g j) (2 * ξ / ϱ))) atTop (𝓝 0) := by
  have r : Tendsto (fun ϱ : ℝ≥0 => 2 * ξ / (ϱ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
  simpa using tendsto_finsetSum _ fun j _ => (((tendsto_eq_lem_436 (sum_le_lem_288 (g j))).comp r).const_mul _).const_mul _

end PlacedTensorLiouville.ConvexMeasureNs842
