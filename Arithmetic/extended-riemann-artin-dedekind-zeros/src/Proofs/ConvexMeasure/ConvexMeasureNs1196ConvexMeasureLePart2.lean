module
public import Proofs.MatrixLinear.ConvexMeasureNs2026ResMatrixLinearIffPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticLePart2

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
private theorem convex_measure_le_lem_2154 {M' : ConvexMeasureNs826.{0} K} (π : TensorLiouvilleNs10 M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (t : ℝ≥0) (a : ℝ) :
    π.app Unit ((t • x).step a) ≤ (t • y).step a := by
  rw [FilteredRingGrading.convex_measure_eq_lem_14, FilteredRingGrading.convex_measure_eq_lem_14, FilteredRingGrading.convex_measure_eq_zero_lem_1130, FilteredRingGrading.convex_measure_eq_zero_lem_1130]
  split_ifs <;> simp [FilteredRingGrading.convex_measure_le_lem_3048, h]
  split_ifs <;> simp [π.matrix_linear_eq_lem_9968]

omit [Infinite K] in
theorem convex_measure_le_lem_1054 {M' : ConvexMeasureNs826.{0} K} (π : TensorLiouvilleNs10 M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (R : ℕ) (a : ℝ) :
    π.app Unit ((convex_measure_eq_lem_3002 R x).step a) ≤ (convex_measure_eq_lem_3002 R y).step a := by
  simp only [convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs <;> simp [h, π.matrix_linear_eq_lem_9968]

theorem convex_measure_le_lem_2690 {M' : ConvexMeasureNs826.{0} K} (π : TensorLiouvilleNs10 M M') (Λ : ConvexMeasureNs412 K) (z' : OnePoint K → CoreArithmeticNs2402 M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (f : ℕ) (a : ℝ) :
    π.app Unit ((primeDef_116 Λ N z s f).step a) ≤ (primeDef_116 Λ N z' s f).step a := by
  refine convex_measure_le_lem_2154 π (fun b => π.tensor_liouville_le_lem_258 _ _ rfl (fun v c => ?_) (convex_measure_ne_zero_lem_80 _) b) _ a
  classical
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 ((N.image (Λ.matrix_linear_exists_of_poly_lem f)).equivFin.symm v).2
  refine convex_measure_le_lem_1054 π (convex_measure_le_lem_2154 π (hz _ ?_) _) _ c
  rwa [← hwv, ConvexMeasureNs412.abs_eq_lem_736]

theorem lax {M' : ConvexMeasureNs826.{0} K} (π : TensorLiouvilleNs10 M M') (z' : OnePoint K → CoreArithmeticNs2402 M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (a : ℝ) :
    π.app Unit ((convexMeasureDef_844 p N z s).step a) ≤ (convexMeasureDef_844 p N z' s).step a :=
  FilteredRingGrading.convex_measure_le_of_tendsto_mono_lem (π.app Unit).monotone (fun _ _ h => π.IsSumZmodLePred8 h) (tendsto_mem_lem_6 p N z s)
    (tendsto_mem_lem_6 p N z' s) (fun f b => convex_measure_le_lem_2690 N z s π _ z' hz f b) a

theorem sum_le_lem_164 (V : CoreArithmeticNs2402 M) : ∑ v ∈ N, tensorLiouvilleDef_126 V (z v) ≤ tensorLiouvilleDef_126 V (convexMeasureDef_844 p N z s) := by
  have h := sum_le_lem_424 p N z s V
  rwa [convex_measure_eq_lem_500 (convexMeasureDef_844 p N z s), Finset.sum_congr rfl fun v _ => convex_measure_eq_lem_500 (z v) V] at h

theorem convex_measure_eq_of_sum_lem_16 (A : AbelianHeightsNs22 M) (hA : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator A) (convexMeasureDef_844 p N z s) ≤ ∑ v ∈ N, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator A) (z v)) :
    convexMeasureDef_844 p N (fun v => poly_coeff_mem_lem_8 A ⊥ bot_le (z v)) s = poly_coeff_mem_lem_8 A ⊥ bot_le (convexMeasureDef_844 p N z s) := by
  refine FilteredRingGrading.convex_measure_le_lem_930 (fun a => ?_)
    (by simpa only [sum_mem_lem_2038, tensor_liouville_eq_lem_628, FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578, sub_zero] using hA)
  obtain ⟨π, hπ⟩ := tensor_liouville_eq_lem_254 A
  have e : ∀ T, tensor_liouville_le_lem_2 A ⊥ bot_le Unit (π.app Unit T) = T := fun T => by
    obtain ⟨S, rfl⟩ := surj_eq_lem_28 A ⊥ bot_le Unit T; rw [hπ Unit, matrix_linear_eq_lem_11104, matrix_linear_eq_lem_9606]
  rw [matrix_linear_eq_lem_5430, ← e ((convexMeasureDef_844 p N _ s).step a)]
  exact (tensor_liouville_le_lem_2 A ⊥ bot_le Unit).monotone
    (lax p N _ s π z (fun v _ b => by rw [matrix_linear_eq_lem_5430, hπ Unit]; exact inf_le_left) a)

theorem convex_measure_le_of_sum_lem_40 {M' : ConvexMeasureNs826.{0} K} {J : Type} (A : J → AbelianHeightsNs22 M) (ρ : ∀ j, TensorLiouvilleNs10 (cont_measurable_norm_eq_lem (A j) ⊥ bot_le) M')
    (matrixLinearDef_1292 : AbelianHeightsNs22 M → AbelianHeightsNs22 M') (hgr : ∀ S H, matrixLinearDef_1292 S ≤ H ↔ ∀ j, (ρ j).app Unit (tensor_liouville_le_lem_2 (A j) ⊥ bot_le Unit S) ≤ H)
    (hA : ∀ j, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (A j)) (convexMeasureDef_844 p N z s) ≤ ∑ v ∈ N, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (A j)) (z v))
    (z' : OnePoint K → CoreArithmeticNs2402 M') (hz : ∀ v a, (z' v).step a = matrixLinearDef_1292 ((z v).step a)) (a : ℝ) :
    matrixLinearDef_1292 ((convexMeasureDef_844 p N z s).step a) ≤ (convexMeasureDef_844 p N z' s).step a := by
  refine (hgr _ _).2 fun j => ?_
  rw [← matrix_linear_eq_lem_5430, ← convex_measure_eq_of_sum_lem_16 p N z s (A j) (hA j)]
  exact lax p N _ s (ρ j) z' (fun v _ b => by rw [hz, matrix_linear_eq_lem_5430]; exact (hgr _ _).1 le_rfl j) a

theorem card_eq_lem_474 {R : ℝ} (hz : ∀ v ∈ N, (z v).ConvexMeasureNs78 R) : (convexMeasureDef_844 p N z s).ConvexMeasureNs78 (N.card * R) := by
  have hc : ∀ c : ℝ, convexMeasureDef_844 p N (fun _ => (FilteredRingGrading.const c : CoreArithmeticNs2402 M)) s = FilteredRingGrading.const (N.card * c) := fun c => by
    simpa only [FilteredRingGrading.convex_measure_eq_lem_6068, sum_eq_zero_lem_204, Finset.sum_const, nsmul_eq_mul]
      using sum_mem_lem_660 p N (fun _ => (0 : CoreArithmeticNs2402 M)) s fun _ => c
  refine FilteredRingGrading.convex_measure_iff_lem_36.2 ⟨fun a => ?_, fun a => ?_⟩
  · simpa only [hc, mul_neg] using convex_measure_le_lem_1128 p N _ z s (fun v core_arithmetic_eq_lem_15176 => (FilteredRingGrading.convex_measure_iff_lem_36.1 (hz v core_arithmetic_eq_lem_15176)).1) a
  · simpa only [hc] using convex_measure_le_lem_1128 p N z _ s (fun v core_arithmetic_eq_lem_15176 => (FilteredRingGrading.convex_measure_iff_lem_36.1 (hz v core_arithmetic_eq_lem_15176)).2) a

theorem card_sum_le_lem_34 {R : ℝ} (hR : 0 ≤ R) (hz : ∀ v ∈ N, (z v).ConvexMeasureNs78 R) (O : AbelianHeightsNs22 M) :
    dist (poly_coeff_mem_lem_8 ⊤ O le_top (convexMeasureDef_844 p N z s)) (convexMeasureDef_844 p N (fun v => poly_coeff_mem_lem_8 ⊤ O le_top (z v)) s) ^ 2 ≤
      2 * (N.card * R) * (2 * ∑ v ∈ N, norm_integral_eq_of_measurable_lem (z v)) * √(ConvexMeasureNs826.matrixLinearDef_900 O) := by
  obtain ⟨π, hπ⟩ := tensor_liouville_eq_lem_324 O
  have hd := FilteredRingGrading.convex_measure_le_lem_2412 (matrix_linear_iff_lem_574 ⊤ O le_top (card_eq_lem_474 p N z s hz))
    (card_eq_lem_474 p N _ s fun v core_arithmetic_eq_lem_15176 => matrix_linear_iff_lem_574 ⊤ O le_top (hz v core_arithmetic_eq_lem_15176)) fun a => by
      rw [matrix_linear_eq_lem_5430, ← hπ Unit]
      exact lax p N z s π _ (fun v _ b => by rw [hπ Unit, matrix_linear_eq_lem_5430]) a
  simp only [sum_mem_lem_2038, tensor_liouville_eq_lem_628, FilteredRingGrading.convex_measure_eq_lem_2104, Finset.sum_sub_distrib] at hd
  have h₂ : -∑ v ∈ N, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator O) (z v) ≤ norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator O) * ∑ v ∈ N, norm_integral_eq_of_measurable_lem (z v) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => (neg_le_abs _).trans (abs_le_lem_606 _ _)
  have hD : ∑ v ∈ N, (z v).integrable_integral_eq_of_tendsto_lem - ∑ v ∈ N, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator O) (z v) - (∑ v ∈ N, (z v).integrable_integral_eq_of_tendsto_lem -
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator O) (convexMeasureDef_844 p N z s)) ≤ (2 * ∑ v ∈ N, norm_integral_eq_of_measurable_lem (z v)) * norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator O) := by
    linarith [(le_abs_self _).trans (abs_le_lem_606 (FilteredRingGrading.propIndicator O) (convexMeasureDef_844 p N z s)),
      mul_le_mul_of_nonneg_left (sum_le_lem_898 p N z s) (convex_measure_eq_zero_lem_728 (FilteredRingGrading.propIndicator O))]
  have hO : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator O) = √(ConvexMeasureNs826.matrixLinearDef_900 O) := by
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 (FilteredRingGrading.propIndicator O)), FilteredRingGrading.integral_eq_lem_300]; rfl
  rw [← hO]
  exact hd.trans ((mul_le_mul_of_nonneg_left hD
    (mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) hR))).trans_eq (by ring))

omit [Infinite K] in
theorem convex_measure_exists_lem_492 {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∑ v ∈ N, dist (z v) ((z v).convex_measure_le_lem_8 A) < ε := by
  obtain ⟨n, hn⟩ := ((tendsto_finsetSum N fun v _ => FilteredRingGrading.tendsto_abs_integral_eq_lem_2 (z v)).eventually
    (gt_mem_nhds (by rwa [Finset.sum_const_zero]))).exists
  exact ⟨n, hn⟩

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1196
