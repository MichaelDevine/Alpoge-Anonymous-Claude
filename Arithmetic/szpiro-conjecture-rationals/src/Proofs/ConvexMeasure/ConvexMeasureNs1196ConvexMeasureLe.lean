module

public import Proofs.MatrixLinear.ConvexMeasureNs2026ResMatrixLinearIff
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart4

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1196
open CoreArithmeticNs3666 ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z : OnePoint K → CoreArithmeticNs2402 M) (s : OnePoint K)

omit [Infinite K] in
theorem convex_measure_le_lem_1054 {M' : ConvexMeasureNs826.{0} K} (π : TensorLiouvilleNs10 M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (R : ℕ) (a : ℝ) :
    π.app Unit ((convex_measure_eq_lem_3002 R x).step a) ≤ (convex_measure_eq_lem_3002 R y).step a := by
  simp only [convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs
  exacts [le_top, h _, (π.matrix_linear_eq_lem_9968 Unit).le]

theorem convex_measure_le_lem_2690 {M' : ConvexMeasureNs826.{0} K} (π : TensorLiouvilleNs10 M M') (Λ : ConvexMeasureNs412 K) (z' : OnePoint K → CoreArithmeticNs2402 M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (f : ℕ) (a : ℝ) :
    π.app Unit ((primeDef_116 Λ N z s f).step a) ≤ (primeDef_116 Λ N z' s f).step a := by
  classical
  have hQ : Λ.Q f ≠ 0 := (Λ.core_arithmetic_le_lem_6550 f).ne'
  rw [primeDef_116, primeDef_116, FilteredRingGrading.convex_measure_eq_lem_7182 (inv_ne_zero hQ), FilteredRingGrading.convex_measure_eq_lem_7182 (inv_ne_zero hQ)]
  refine π.tensor_liouville_le_lem_258 (IsInjInjEqZeroPred Λ N z f) (IsInjInjEqZeroPred Λ N z' f) rfl (fun v b => ?_) (convex_measure_ne_zero_lem_80 _) _
  refine convex_measure_le_lem_1054 π (fun c => ?_) _ b
  rw [FilteredRingGrading.convex_measure_eq_lem_7182 hQ, FilteredRingGrading.convex_measure_eq_lem_7182 hQ]
  obtain ⟨w, hw, e⟩ := Finset.mem_image.1 (Finset.equivFin _ |>.symm v).2
  refine hz _ ?_ _
  rwa [← e, ConvexMeasureNs412.abs_eq_lem_736]

theorem lax {M' : ConvexMeasureNs826.{0} K} (π : TensorLiouvilleNs10 M M') (z' : OnePoint K → CoreArithmeticNs2402 M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (a : ℝ) :
    π.app Unit ((convexMeasureDef_844 p N z s).step a) ≤ (convexMeasureDef_844 p N z' s).step a :=
  FilteredRingGrading.convex_measure_le_of_tendsto_mono_lem (π.app Unit).mono (fun _ _ h => π.IsSumZmodLePred8 h) (tendsto_mem_lem_6 p N z s) (tendsto_mem_lem_6 p N z' s)
    (convex_measure_le_lem_2690 N z s π _ z' hz) a

theorem sum_le_lem_164 (V : CoreArithmeticNs2402 M) : ∑ v ∈ N, tensorLiouvilleDef_126 V (z v) ≤ tensorLiouvilleDef_126 V (convexMeasureDef_844 p N z s) := by
  simpa only [convex_measure_eq_lem_500 V] using sum_le_lem_424 p N z s V

theorem convex_measure_eq_of_sum_lem_16 (A : AbelianHeightsNs22 M) (hA : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator A) (convexMeasureDef_844 p N z s) ≤ ∑ v ∈ N, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator A) (z v)) :
    convexMeasureDef_844 p N (fun v => poly_coeff_mem_lem_8 A ⊥ bot_le (z v)) s = poly_coeff_mem_lem_8 A ⊥ bot_le (convexMeasureDef_844 p N z s) := by
  obtain ⟨π, hπ⟩ := tensor_liouville_eq_lem_254 A
  refine FilteredRingGrading.convex_measure_le_lem_550 (fun a => ?_) ?_
  · have := lax p N (fun v => poly_coeff_mem_lem_8 A ⊥ bot_le (z v)) s π z (fun v _ b => by rw [matrix_linear_eq_lem_5430, hπ]; exact inf_le_left) a
    obtain ⟨T, hT⟩ := surj_eq_lem_28 A ⊥ bot_le Unit ((convexMeasureDef_844 p N (fun v => poly_coeff_mem_lem_8 A ⊥ bot_le (z v)) s).step a)
    rw [← hT, hπ, matrix_linear_eq_lem_11104] at this
    rw [← hT, ← matrix_linear_eq_lem_9606]
    exact (tensor_liouville_le_lem_2 A ⊥ bot_le Unit).mono this
  · simpa only [sum_mem_lem_2038, tensor_liouville_eq_lem_628, FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578, sub_zero] using hA

theorem convex_measure_le_of_sum_lem_40 {M' : ConvexMeasureNs826.{0} K} {J : Type} (A : J → AbelianHeightsNs22 M) (ρ : ∀ j, TensorLiouvilleNs10 (cont_measurable_norm_eq_lem (A j) ⊥ bot_le) M')
    (matrixLinearDef_1292 : AbelianHeightsNs22 M → AbelianHeightsNs22 M') (hgr : ∀ S H, matrixLinearDef_1292 S ≤ H ↔ ∀ j, (ρ j).app Unit (tensor_liouville_le_lem_2 (A j) ⊥ bot_le Unit S) ≤ H)
    (hA : ∀ j, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (A j)) (convexMeasureDef_844 p N z s) ≤ ∑ v ∈ N, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (A j)) (z v))
    (z' : OnePoint K → CoreArithmeticNs2402 M') (hz : ∀ v a, (z' v).step a = matrixLinearDef_1292 ((z v).step a)) (a : ℝ) :
    matrixLinearDef_1292 ((convexMeasureDef_844 p N z s).step a) ≤ (convexMeasureDef_844 p N z' s).step a := by
  refine (hgr _ _).2 fun j => ?_
  rw [← matrix_linear_eq_lem_5430, ← convex_measure_eq_of_sum_lem_16 p N z s (A j) (hA j)]
  exact lax p N _ s (ρ j) z' (fun v _ b => (hgr _ _).1 (hz v b).ge j) a

theorem card_eq_lem_474 {R : ℝ} (hz : ∀ v ∈ N, (z v).ConvexMeasureNs78 R) : (convexMeasureDef_844 p N z s).ConvexMeasureNs78 (N.card * R) := by
  have const : ∀ c : ℝ, convexMeasureDef_844 p N (fun _ => (FilteredRingGrading.const c : CoreArithmeticNs2402 M)) s = FilteredRingGrading.const (N.card * c) := fun c => by
    have := sum_mem_lem_660 p N (fun _ => (0 : CoreArithmeticNs2402 M)) s fun _ => c
    simpa only [sum_eq_zero_lem_204, FilteredRingGrading.convex_measure_eq_lem_6068, Finset.sum_const, nsmul_eq_mul] using this
  refine FilteredRingGrading.convex_measure_iff_lem_36.2 ⟨fun a => ?_, fun a => ?_⟩
  · rw [← mul_neg, ← const]
    exact convex_measure_le_lem_1128 p N _ _ s (fun v core_arithmetic_eq_lem_15176 => (FilteredRingGrading.convex_measure_iff_lem_36.1 (hz v core_arithmetic_eq_lem_15176)).1) a
  · rw [← const]
    exact convex_measure_le_lem_1128 p N _ _ s (fun v core_arithmetic_eq_lem_15176 => (FilteredRingGrading.convex_measure_iff_lem_36.1 (hz v core_arithmetic_eq_lem_15176)).2) a

theorem card_sum_le_lem_34 {R : ℝ} (hR : 0 ≤ R) (hz : ∀ v ∈ N, (z v).ConvexMeasureNs78 R) (O : AbelianHeightsNs22 M) :
    dist (poly_coeff_mem_lem_8 ⊤ O le_top (convexMeasureDef_844 p N z s)) (convexMeasureDef_844 p N (fun v => poly_coeff_mem_lem_8 ⊤ O le_top (z v)) s) ^ 2 ≤
      2 * (N.card * R) * (2 * ∑ v ∈ N, norm_integral_eq_of_measurable_lem (z v)) * √(ConvexMeasureNs826.matrixLinearDef_900 O) := by
  obtain ⟨π, hπ⟩ := tensor_liouville_eq_lem_324 O
  have le := lax p N z s π (fun v => poly_coeff_mem_lem_8 ⊤ O le_top (z v)) fun v _ a => by rw [hπ, matrix_linear_eq_lem_5430]
  rw [hπ] at le
  refine (FilteredRingGrading.convex_measure_le_lem_2412 (matrix_linear_iff_lem_574 _ _ _ (card_eq_lem_474 p N z s hz))
    (card_eq_lem_474 p N _ s fun v core_arithmetic_eq_lem_15176 => matrix_linear_iff_lem_574 _ _ _ (hz v core_arithmetic_eq_lem_15176)) le).trans ?_
  rw [mul_assoc (2 * _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h_step_hyp_54008 : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator O) = √(ConvexMeasureNs826.matrixLinearDef_900 O) := by
    rw [← ConvexMeasureNs826.convex_measure_eq_lem_1920, ← FilteredRingGrading.integral_eq_lem_300, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
  have h₁ : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator O) (convexMeasureDef_844 p N z s) ≤ √(ConvexMeasureNs826.matrixLinearDef_900 O) * ∑ v ∈ N, norm_integral_eq_of_measurable_lem (z v) :=
    (le_abs_self _).trans ((abs_le_lem_606 _ _).trans
      (h_step_hyp_54008 ▸ mul_le_mul_of_nonneg_left (sum_le_lem_898 p N z s) (convex_measure_eq_zero_lem_728 _)))
  have h₂ : -∑ v ∈ N, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator O) (z v) ≤ √(ConvexMeasureNs826.matrixLinearDef_900 O) * ∑ v ∈ N, norm_integral_eq_of_measurable_lem (z v) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => (neg_le_abs _).trans (h_step_hyp_54008 ▸ abs_le_lem_606 _ _)
  simp only [sum_mem_lem_2038, tensor_liouville_eq_lem_628, FilteredRingGrading.abs_eq_zero_lem_96, FilteredRingGrading.convex_measure_eq_lem_1096, one_mul, Finset.sum_sub_distrib]
  linarith

omit [Infinite K] in
theorem convex_measure_exists_lem_492 {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∑ v ∈ N, dist (z v) ((z v).convex_measure_le_lem_8 A) < ε := by
  have := tendsto_finsetSum N fun v _ => FilteredRingGrading.tendsto_abs_integral_eq_lem_2 (z v)
  rw [Finset.sum_const_zero] at this
  obtain ⟨n, hn⟩ := (this.eventually_lt_const hε).exists
  exact ⟨n, hn⟩

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1196
