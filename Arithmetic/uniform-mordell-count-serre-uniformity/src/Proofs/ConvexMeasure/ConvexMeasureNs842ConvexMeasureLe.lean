module

public import Proofs.ConvexMeasure.ConvexMeasureNs842ConvexMeasureLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLawsConvexMeasureEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23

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
  refine FilteredRingGrading.convex_measure_le_lem_646 (z := Z.convex_measure_eq_lem_126 ξ) (fun a c => ?_) b
  rcases le_or_gt c ξ with h | h
  · exact inf_le_left.trans (Z.anti (by linarith))
  · rw [hy.high c h, inf_bot_eq]
    exact bot_le

def MatrixLinearNs2798 (z : FilteredRingGrading L) (g r : ℝ) : ℝ := val (z.step (g - r)) - val (z.step (g + r))

theorem tendsto_eq_zero_lem_4 (z : FilteredRingGrading L) (g : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ MatrixLinearNs2798 z g r :=
  sub_nonneg.2 (FilteredRingGrading.convex_measure_le_lem_2072 (z.anti (by linarith)))

theorem tendsto_eq_lem_436 {z : FilteredRingGrading L} {g : ℝ} (sum_le_lem_288 : z.schemes_curves_eq_lem_2 {g} = 0) : Tendsto (MatrixLinearNs2798 z g) (𝓝 0) (𝓝 0) := by
  have cont := (z.cont_eq_lem_342 sum_le_lem_288).tendsto
  have low : Tendsto (fun r : ℝ => g - r) (𝓝 0) (𝓝 g) := Continuous.tendsto' (by fun_prop) _ _ (sub_zero g)
  have high : Tendsto (fun r : ℝ => g + r) (𝓝 0) (𝓝 g) := Continuous.tendsto' (by fun_prop) _ _ (add_zero g)
  have lim := (cont.comp low).sub (cont.comp high)
  rwa [sub_self] at lim
end CoreArithmeticNs908

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} (C : M.ConvexMeasureClassesNs) {z : M.F} {g : Fin (C.n + 1) → ℝ}
  (hg : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step (g j)) {y : κ → M.F} {ξ : ℝ} (hy : ∀ i, (y i).ConvexMeasureNs78 ξ)
  {ϱ : ℝ≥0} (h_lt_hyp_82 : ϱ ≠ 0)
include hg hy h_lt_hyp_82

omit [Fintype κ] in
theorem convex_measure_le_lem_3646 {b : ℝ} (j : Fin (C.n + 1)) (log_eventually_lem_8 : b ∉ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)) :
    (∀ i, C.c j ≤ (ϱ • z ⊞₂ y i).step b) ∨ ∀ i, (ϱ • z ⊞₂ y i).step b ≤ C.c j := by
  have cut : z.step (g j) = (ϱ • z).step (ϱ * g j) := by
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 h_lt_hyp_82, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 h_lt_hyp_82)]
  rcases hg j with e | e | e <;> rw [e]
  · exact .inr fun _ => le_top
  · exact .inl fun _ => bot_le
  rw [cut]
  rcases le_or_gt b (ϱ * g j - ξ) with h | h
  · exact .inl fun i => ((ϱ • z).anti (by linarith)).trans (convex_measure_le_lem_2042 (hy i) b)
  · have h' : ϱ * g j + ξ ≤ b := not_lt.1 fun l => log_eventually_lem_8 ⟨h, l⟩
    exact .inr fun i => (convex_measure_le_lem_2388 (hy i) b).trans ((ϱ • z).anti (by linarith))

theorem card_sum_le_lem_82 (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (hξ : 0 ≤ ξ) (b : ℝ) :
    matrixLinearDef_900 (matrixDef_148 v fun i => (ϱ • z ⊞₂ y i).step b) - matrixLinearDef_900 (matrixDef_148 v fun i => C.convexMeasureDef_832 Unit ((ϱ • z ⊞₂ y i).step b)) ≤
      ∑ j, (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator (fun _ => Fintype.card κ * MatrixLinearNs2798 z (g j) (2 * ξ / ϱ)) b := by
  have pos : (0 : ℝ) < ϱ := NNReal.coe_pos.2 h_lt_hyp_82.bot_lt
  have nonneg : ∀ j, 0 ≤ (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      (fun _ => Fintype.card κ * MatrixLinearNs2798 z (g j) (2 * ξ / ϱ)) b := fun j =>
    indicator_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (tendsto_eq_zero_lem_4 z _ (by positivity))) b
  by_cases sum_ne_zero_of_abs_lem : ∃ j, b ∈ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)
  · obtain ⟨j, hj⟩ := sum_ne_zero_of_abs_lem
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ j))
    rw [indicator_of_mem hj]
    refine card_le_lem_414 core_arithmetic_eq_lem_15176 C (fun i => le_trans ?_ (convex_measure_le_lem_2042 (hy i) b))
      (fun i => (convex_measure_le_lem_2388 (hy i) b).trans ?_) fun k => ?_
    · rw [FilteredRingGrading.convex_measure_eq_lem_7182 h_lt_hyp_82]
      refine z.anti ?_
      rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.2]
    · rw [FilteredRingGrading.convex_measure_eq_lem_7182 h_lt_hyp_82]
      refine z.anti ?_
      rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.1]
    · rcases hg k with e | e | e <;> rw [e]
      exacts [.inr le_top, .inl bot_le, (le_total _ _).imp (z.anti ·) (z.anti ·)]
  · rw [convex_measure_eq_lem_4184 core_arithmetic_eq_lem_15176 C fun j => convex_measure_le_lem_3646 C hg hy h_lt_hyp_82 j fun hj => sum_ne_zero_of_abs_lem ⟨j, hj⟩, sub_self]
    exact Finset.sum_nonneg fun j _ => nonneg j

theorem card_sum_le_lem_132 (hm : M.mass_2 = 1) (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (hξ : 0 ≤ ξ) :
    diff_matrix_det_eq_lem v (fun i => ϱ • z ⊞₂ y i) 0 - diff_matrix_det_eq_lem v (fun i => C.convex_measure_eq_lem_2172 (ϱ • z ⊞₂ y i)) 0 ≤
      ∑ j, 2 * ξ * (Fintype.card κ * MatrixLinearNs2798 z (g j) (2 * ξ / ϱ)) := by
  have int := integrable_eq_lem_80 hm core_arithmetic_eq_lem_15176 (fun i => ϱ • z ⊞₂ y i) 0
  have convex_measure_eq_lem_2568 := integrable_eq_lem_80 (C.core_arithmetic_le_of_poly_lem_2.mass_2.trans hm) core_arithmetic_eq_lem_15176 (fun i => C.convex_measure_eq_lem_2172 (ϱ • z ⊞₂ y i)) 0
  have deriv_supp_norm_eq_zero_lem : ∀ j, Integrable ((Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      fun _ => Fintype.card κ * MatrixLinearNs2798 z (g j) (2 * ξ / ϱ)) := fun j =>
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  rw [diff_matrix_det_eq_lem, diff_matrix_det_eq_lem, ← integral_sub int convex_measure_eq_lem_2568]
  refine le_of_le_of_eq (integral_mono (int.sub convex_measure_eq_lem_2568) (integrable_finsetSum Finset.univ fun j _ => deriv_supp_norm_eq_zero_lem j)
    fun b => ?_) ?_
  · refine (sub_sub_sub_cancel_right _ _ _).trans_le ?_
    simp only [Pi.zero_apply, sub_zero]
    exact card_sum_le_lem_82 C hg hy h_lt_hyp_82 core_arithmetic_eq_lem_15176 hξ b
  · rw [integral_finsetSum _ fun j _ => deriv_supp_norm_eq_zero_lem j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    ring

omit hg hy h_lt_hyp_82 [Fintype ρ] [DecidableEq ρ] in
theorem tendsto_card_sum_eq_lem (sum_le_lem_288 : ∀ a, z.schemes_curves_eq_lem_2 {a} = 0) :
    Tendsto (fun ϱ : ℝ≥0 => ∑ j, 2 * ξ * (Fintype.card κ * MatrixLinearNs2798 z (g j) (2 * ξ / ϱ))) atTop (𝓝 0) := by
  have radius : Tendsto (fun ϱ : ℝ≥0 => 2 * ξ / ϱ) atTop (𝓝 0) :=
    (NNReal.tendsto_coe_atTop.2 tendsto_id).const_div_atTop _
  simpa using tendsto_finsetSum Finset.univ fun j _ =>
    (((tendsto_eq_lem_436 (sum_le_lem_288 (g j))).comp radius).const_mul (Fintype.card κ : ℝ)).const_mul (2 * ξ)

end PlacedTensorLiouville.ConvexMeasureNs842
