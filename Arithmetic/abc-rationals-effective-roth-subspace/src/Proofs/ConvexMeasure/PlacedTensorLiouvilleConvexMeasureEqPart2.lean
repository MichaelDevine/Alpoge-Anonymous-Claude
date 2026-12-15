module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleEuclideanPlaneR2
import Proofs.ConvexMeasure.CoreArithmeticNs132ConvexMeasureLe
import Proofs.CoreArithmetic.CoreArithmeticNs132AbsSumLe

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace Flat
open LiouvilleMeasureExtraction LiouvilleMeasureExtraction.CoreArithmeticNs3408 ExpanderPlaquetteDuality.CoreArithmeticNs132 Real
variable {V : Type} [Fintype V] [Nonempty V]

omit [Nonempty V] in
private theorem convex_measure_eq_lem_6758 (y : V → EuclideanPlaneR2) : PolynomialRingsNs1990 y = integralDef_36 (Set.range y) := by
  simp only [PolynomialRingsNs1990, integralDef_36, tensor_liouville_eq_lem_930]

private theorem convex_measure_eq_lem_3334 (y : V → EuclideanPlaneR2) (θ : ℝ) :
    coreArithmeticDef_100 (Set.range fun v => -y v) θ = coreArithmeticDef_100 (Set.range y) (θ + π) := by
  have h : ∀ v, coreArithmeticDef_940 θ (-y v) = coreArithmeticDef_940 (θ + π) (y v) := fun v => by
    rw [norm_eq_lem_284, ← zero_sub, tensor_liouville_eq_lem_486, tensor_liouville_eq_zero_lem_46, zero_sub]
  exact le_antisymm (tensor_liouville_le_lem_92 fun v => h v ▸ tensor_liouville_le_lem_242 y v _)
    (tensor_liouville_le_lem_92 fun v => h v ▸ tensor_liouville_le_lem_242 (fun v => -y v) v θ)

theorem convex_measure_eq_lem_7522 (y : V → EuclideanPlaneR2) : PolynomialRingsNs1990 (fun v => -y v) = PolynomialRingsNs1990 y := by
  have h := integral_eq_lem_384 (tensor_liouville_le_lem_4 y) π
  have hc := cont_eq_lem_306 y
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at h
  rw [convex_measure_eq_lem_6758, convex_measure_eq_lem_6758, integralDef_36]
  simp only [convex_measure_eq_lem_3334]
  rw [intervalIntegral.integral_comp_add_right (coreArithmeticDef_100 (Set.range y)), zero_add,
    show 2 * π + π = π + π + π by ring, ← h]
  ring

private noncomputable def IsConvexMeasureLePred100 (y : V → EuclideanPlaneR2) (δ : ℝ) (q : V × Bool × Bool) : EuclideanPlaneR2 :=
  y q.1 + !₂[if q.2.1 then δ else -δ, if q.2.2 then δ else -δ]

omit [Nonempty V] in
private theorem convex_measure_le_lem_1024 (y : V → EuclideanPlaneR2) {δ : ℝ} (hδ : 0 ≤ δ) (v : V) (θ : ℝ) :
    coreArithmeticDef_940 θ (y v) + δ ≤ coreArithmeticDef_100 (Set.range (IsConvexMeasureLePred100 y δ)) θ := by
  refine le_trans ?_ (tensor_liouville_le_lem_242 (IsConvexMeasureLePred100 y δ) (v, decide (0 ≤ cos θ), decide (0 ≤ sin θ)) θ)
  have habs : ∀ x : ℝ, (if decide (0 ≤ x) then δ else -δ) * x = δ * |x| := fun x => by
    by_cases hx : 0 ≤ x
    · simp [hx, abs_of_nonneg hx]
    · simp [hx, abs_of_neg (not_le.1 hx)]
  have matrix_linear_le_lem_796 : 1 ≤ |cos θ| + |sin θ| := by
    have h1 : cos θ ^ 2 ≤ |cos θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ)
    have h2 : sin θ ^ 2 ≤ |sin θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)
    linarith [cos_sq_add_sin_sq θ]
  rw [IsConvexMeasureLePred100, tensor_liouville_eq_lem_776, tensor_liouville_eq_lem_728, habs, habs]
  linarith [mul_le_mul_of_nonneg_left matrix_linear_le_lem_796 hδ]

private theorem convex_measure_le_lem_1120 (y : V → EuclideanPlaneR2) {δ : ℝ} (hδ : 0 ≤ δ) :
    integralDef_36 (Set.range (IsConvexMeasureLePred100 y δ)) ≤ integralDef_36 (Set.range y) + π * (2 * δ) := by
  have hle : ∀ (b : Bool) (x : ℝ), |x| ≤ 1 → (if b then δ else -δ) * x ≤ δ := fun b x hx => by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hx).1 hδ
    have h2 := mul_le_mul_of_nonneg_left (abs_le.1 hx).2 hδ
    split_ifs <;> linarith
  refine convex_measure_le_lem_1544 (tensor_liouville_le_lem_4 _) (tensor_liouville_le_lem_4 y) 0 _ fun θ => tensor_liouville_le_lem_92 fun q => ?_
  rw [IsConvexMeasureLePred100, tensor_liouville_eq_lem_776, tensor_liouville_eq_lem_728, tensor_liouville_eq_zero_lem_46]
  linarith [tensor_liouville_le_lem_242 y q.1 θ, hle q.2.1 _ (abs_cos_le_one θ), hle q.2.2 _ (abs_sin_le_one θ)]

theorem sum_exists_lem_102 (y : V → EuclideanPlaneR2) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (v : ℕ → EuclideanPlaneR2),
    Set.range y ⊆ convexHull ℝ (v '' Set.Iic n) ∧
    ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) ≤ 2 * (PolynomialRingsNs1990 y + ε) := by
  have hδ : 0 < ε / (2 * π) := div_pos hε two_pi_pos
  obtain ⟨n, p, hclosed, h_step_hyp_20834, h_step_hyp_47996⟩ := abs_sum_exists_lem_16 (IsConvexMeasureLePred100 y (ε / (2 * π))) hδ
  refine ⟨n, p, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine convex_measure_mem_lem_496 ((Set.finite_Iic n).image p) fun θ => ?_
    obtain ⟨i, hi, h⟩ := h_step_hyp_47996 θ
    exact ⟨p i, ⟨i, hi, rfl⟩, by linarith [convex_measure_le_lem_1024 y hδ.le v θ]⟩
  · have h1 := norm_sum_le_of_abs_lem_2 (tensor_liouville_le_lem_4 _) h_step_hyp_20834
    have h2 := convex_measure_le_lem_1120 y hδ.le
    rw [show π * (2 * (ε / (2 * π))) = ε by field_simp] at h2
    simp only [dist_comm (p _) (p (_ + 1)), dist_eq_norm (p (_ + 1))]
    rw [hclosed, dist_self, convex_measure_eq_lem_6758]
    linarith

private theorem convex_measure_eq_lem_2064 (y : V → EuclideanPlaneR2) (θ : ℝ) : ∃ q : V × V,
    coreArithmeticDef_100 (Set.range y) θ + coreArithmeticDef_100 (Set.range y) (θ + π) = 2 * coreArithmeticDef_940 θ (midpoint ℝ (y q.1) (-y q.2)) := by
  obtain ⟨P, hP, -⟩ := matrix_linear_eventually_of_zmod_lem y
  obtain ⟨u, hu⟩ := (hP θ).1
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (hP (θ + π)).1
  refine ⟨(u, v), ?_⟩
  rw [(hP θ).convex_measure_eq_lem_82, (hP (θ + π)).convex_measure_eq_lem_82, ← hu, ← core_arithmetic_eq_lem_15176, norm_eq_lem_284, midpoint_eq_smul_add, tensor_liouville_eq_zero_lem_38,
    ← sub_eq_add_neg (y u), tensor_liouville_eq_lem_486, invOf_eq_inv]
  ring

omit [Fintype V] [Nonempty V] in
private theorem abs_sum_le_lem_102 {n : ℕ} (e : Fin n → EuclideanPlaneR2) (b : Fin n → Bool) (θ : ℝ) :
    4 * coreArithmeticDef_940 θ (-(∑ i, (1 / 4 : ℝ) • e i) + ∑ i, (if b i then (1 / 2 : ℝ) • e i else 0)) ≤
      ∑ i, |coreArithmeticDef_940 θ (e i)| := by
  have hsum : ∀ f : Fin n → EuclideanPlaneR2, coreArithmeticDef_940 θ (∑ i, f i) = ∑ i, coreArithmeticDef_940 θ (f i) := fun f =>
    map_sum (⟨⟨coreArithmeticDef_940 θ, tensor_liouville_eq_zero_lem_46 θ⟩, tensor_liouville_eq_lem_776 θ⟩ : EuclideanPlaneR2 →+ ℝ) f univ
  rw [neg_add_eq_sub, tensor_liouville_eq_lem_486, hsum, hsum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs
  · rw [tensor_liouville_eq_zero_lem_38, tensor_liouville_eq_zero_lem_38]
    linarith [le_abs_self (coreArithmeticDef_940 θ (e i))]
  · rw [tensor_liouville_eq_zero_lem_38, tensor_liouville_eq_zero_lem_46]
    linarith [neg_le_abs (coreArithmeticDef_940 θ (e i))]

theorem norm_sum_exists_lem_6 (y : V → EuclideanPlaneR2) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (c : EuclideanPlaneR2) (s : Fin n → EuclideanPlaneR2),
    (∀ b : Fin n → Bool, c + ∑ i, (if b i then s i else 0) ∈
      convexHull ℝ (Set.range fun p : V × V => midpoint ℝ (y p.1) (-y p.2))) ∧ PolynomialRingsNs1990 y - ε ≤ ∑ i, ‖s i‖ := by
  obtain ⟨n, p, hclosed, h_step_hyp_20834, h_step_hyp_47996⟩ := abs_sum_exists_lem_16 y (div_pos hε pi_pos)
  let e : ℕ → EuclideanPlaneR2 := fun i => p (i + 1) - p i
  refine ⟨n, -(∑ i : Fin n, (1 / 4 : ℝ) • e i), fun i => (1 / 2 : ℝ) • e i, fun b => ?_, ?_⟩
  · refine convex_measure_mem_lem_496 (Set.finite_range _) fun θ => ?_
    obtain ⟨q, hq⟩ := convex_measure_eq_lem_2064 y θ
    have h1 := abs_sum_le_lem_102 (fun i : Fin n => e i) b θ
    rw [Fin.sum_univ_eq_sum_range (fun i => |coreArithmeticDef_940 θ (e i)|)] at h1
    exact ⟨_, ⟨q, rfl⟩, by linarith [h_step_hyp_20834 θ]⟩
  · have hlen := norm_sum_le_of_abs_lem_4 (tensor_liouville_le_lem_4 y) (n := n) (e := e) (δ := 4 * (ε / π)) fun φ => by
      obtain ⟨i, hi, h1⟩ := h_step_hyp_47996 φ
      obtain ⟨j, hj, h2⟩ := h_step_hyp_47996 (φ + π)
      have h3 := abs_sum_le_lem_90 (fun i => coreArithmeticDef_940 φ (p i)) (congrArg _ hclosed) hi hj
      rw [norm_eq_lem_284] at h2
      simp only [e, tensor_liouville_eq_lem_486]
      linarith [le_abs_self (coreArithmeticDef_940 φ (p i) - coreArithmeticDef_940 φ (p j))]
    rw [show π * (4 * (ε / π)) / 2 = 2 * ε by field_simp; ring] at hlen
    simp only [norm_smul, Real.norm_eq_abs, abs_one_div, abs_two, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => ‖e i‖), convex_measure_eq_lem_6758]
    linarith

end Flat

end PlacedTensorLiouville
