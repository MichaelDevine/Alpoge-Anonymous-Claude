module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleEuclideanPlaneR2
import Proofs.TensorLiouville.CoreArithmeticNs132ConvexMeasureLe
import Proofs.CoreArithmetic.CoreArithmeticNs132AbsSumLePart2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace Flat
open LiouvilleMeasureExtraction LiouvilleMeasureExtraction.CoreArithmeticNs3408 ExpanderPlaquetteDuality.CoreArithmeticNs132 Real
variable {V : Type} [Fintype V] [Nonempty V]

omit [Nonempty V] in
private theorem convex_measure_eq_lem_6758 (y : V → EuclideanPlaneR2) : PolynomialRingsNs1990 y = integralDef_36 (Set.range y) := by
  simp [PolynomialRingsNs1990, integralDef_36, tensor_liouville_eq_lem_930]

theorem convex_measure_eq_lem_7522 (y : V → EuclideanPlaneR2) : PolynomialRingsNs1990 (fun v => -y v) = PolynomialRingsNs1990 y := by
  have h θ : coreArithmeticDef_100 (Set.range fun v => -y v) θ = coreArithmeticDef_100 (Set.range y) (θ + π) := by
    simp [tensor_liouville_eq_lem_930, cos_add_pi, sin_add_pi]
  rw [convex_measure_eq_lem_6758, convex_measure_eq_lem_6758, integralDef_36, integralDef_36]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_add_right (coreArithmeticDef_100 (Set.range y)), zero_add, add_comm (2 * π),
    (tensor_liouville_eq_lem_98 _).intervalIntegral_add_eq π 0, zero_add]

private noncomputable def IsConvexMeasureLePred100 (y : V → EuclideanPlaneR2) (δ : ℝ) (q : V × Bool × Bool) : EuclideanPlaneR2 :=
  y q.1 + !₂[if q.2.1 then δ else -δ, if q.2.2 then δ else -δ]

omit [Nonempty V] in
private theorem convex_measure_le_lem_1024 (y : V → EuclideanPlaneR2) {δ : ℝ} (hδ : 0 ≤ δ) (v : V) (θ : ℝ) :
    coreArithmeticDef_940 θ (y v) + δ ≤ coreArithmeticDef_100 (Set.range (IsConvexMeasureLePred100 y δ)) θ := by
  have key (x : ℝ) : (if decide (0 ≤ x) then δ else -δ) * x = δ * |x| := by
    by_cases h : 0 ≤ x
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.mp h)]
  have h1 : 1 ≤ |cos θ| + |sin θ| := by
    nlinarith [sq_abs (cos θ), sq_abs (sin θ), sin_sq_add_cos_sq θ, abs_nonneg (cos θ),
      abs_nonneg (sin θ)]
  have := tensor_liouville_le_lem_242 (IsConvexMeasureLePred100 y δ) (v, decide (0 ≤ cos θ), decide (0 ≤ sin θ)) θ
  simp only [IsConvexMeasureLePred100, tensor_liouville_eq_lem_776, tensor_liouville_eq_lem_728, key] at this
  nlinarith

private theorem convex_measure_le_lem_1120 (y : V → EuclideanPlaneR2) {δ : ℝ} (hδ : 0 ≤ δ) :
    integralDef_36 (Set.range (IsConvexMeasureLePred100 y δ)) ≤ integralDef_36 (Set.range y) + π * (2 * δ) := by
  refine convex_measure_le_lem_1544 (tensor_liouville_le_lem_4 _) (tensor_liouville_le_lem_4 y) 0 (2 * δ) fun θ => ?_
  have hb (b : Bool) (x : ℝ) (hx : |x| ≤ 1) : (if b then δ else -δ) * x ≤ δ := by
    cases b <;> simp <;> nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
  refine tensor_liouville_le_lem_92 fun q => ?_
  simp only [IsConvexMeasureLePred100, tensor_liouville_eq_lem_776, tensor_liouville_eq_lem_728, tensor_liouville_eq_zero_lem_46]
  linarith [tensor_liouville_le_lem_242 y q.1 θ, hb q.2.1 _ (abs_cos_le_one θ), hb q.2.2 _ (abs_sin_le_one θ)]

theorem sum_exists_lem_102 (y : V → EuclideanPlaneR2) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (v : ℕ → EuclideanPlaneR2),
    Set.range y ⊆ convexHull ℝ (v '' Set.Iic n) ∧
    ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) ≤ 2 * (PolynomialRingsNs1990 y + ε) := by
  have hδ : 0 ≤ ε / (2 * π) := by positivity
  obtain ⟨n, p, hpn, h_step_hyp_20834, h_step_hyp_47996⟩ :=
    abs_sum_exists_lem_16 (IsConvexMeasureLePred100 y (ε / (2 * π))) (by positivity : 0 < ε / (2 * π))
  refine ⟨n, p, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine convex_measure_mem_lem_496 ((Set.finite_Iic n).image p) fun θ => ?_
    obtain ⟨i, hi, h⟩ := h_step_hyp_47996 θ
    exact ⟨p i, ⟨i, hi, rfl⟩, by linarith [convex_measure_le_lem_1024 y hδ v θ]⟩
  · have hs : ∑ i ∈ range n, dist (p i) (p (i + 1)) = ∑ i ∈ range n, ‖p (i + 1) - p i‖ :=
      sum_congr rfl fun i _ => by rw [dist_comm, dist_eq_norm]
    have e : π * (2 * (ε / (2 * π))) = ε := by field_simp
    rw [hpn, dist_self, add_zero, convex_measure_eq_lem_6758, hs]
    linarith [convex_measure_le_lem_1120 y hδ, norm_sum_le_of_abs_lem_2 (tensor_liouville_le_lem_4 _) h_step_hyp_20834]

private theorem convex_measure_eq_lem_2064 (y : V → EuclideanPlaneR2) (θ : ℝ) : ∃ q : V × V,
    coreArithmeticDef_100 (Set.range y) θ + coreArithmeticDef_100 (Set.range y) (θ + π) =
      2 * coreArithmeticDef_940 θ (midpoint ℝ (y q.1) (-y q.2)) := by
  obtain ⟨P, hP, -⟩ := matrix_linear_eventually_of_zmod_lem y
  obtain ⟨⟨u, hu⟩, -⟩ := hP θ
  obtain ⟨⟨w, hw⟩, -⟩ := hP (θ + π)
  refine ⟨(u, w), ?_⟩
  rw [(hP θ).convex_measure_eq_lem_82, (hP (θ + π)).convex_measure_eq_lem_82, ← hu, ← hw, norm_eq_lem_284]
  simp [coreArithmeticDef_940, midpoint_eq_smul_add]
  ring

omit [Fintype V] [Nonempty V] in
private theorem abs_sum_le_lem_102 {n : ℕ} (e : Fin n → EuclideanPlaneR2) (b : Fin n → Bool) (θ : ℝ) :
    4 * coreArithmeticDef_940 θ (-(∑ i, (1 / 4 : ℝ) • e i) + ∑ i, (if b i then (1 / 2 : ℝ) • e i else 0)) ≤
      ∑ i, |coreArithmeticDef_940 θ (e i)| := by
  let L : EuclideanPlaneR2 →+ ℝ := AddMonoidHom.mk' (coreArithmeticDef_940 θ) (tensor_liouville_eq_lem_776 θ)
  have hL (p : EuclideanPlaneR2) : coreArithmeticDef_940 θ p = L p := rfl
  have h (i : Fin n) : 4 * coreArithmeticDef_940 θ (if b i then (1 / 2 : ℝ) • e i else 0) -
      4 * coreArithmeticDef_940 θ ((1 / 4 : ℝ) • e i) ≤ |coreArithmeticDef_940 θ (e i)| := by
    split_ifs <;> simp only [tensor_liouville_eq_zero_lem_38, tensor_liouville_eq_zero_lem_46] <;>
      linarith [le_abs_self (coreArithmeticDef_940 θ (e i)), neg_le_abs (coreArithmeticDef_940 θ (e i))]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => h i)
  simp only [hL, map_add, map_neg, map_sum]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  ring

theorem norm_sum_exists_lem_6 (y : V → EuclideanPlaneR2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : EuclideanPlaneR2) (s : Fin n → EuclideanPlaneR2),
    (∀ b : Fin n → Bool, c + ∑ i, (if b i then s i else 0) ∈
      convexHull ℝ (Set.range fun p : V × V => midpoint ℝ (y p.1) (-y p.2))) ∧
      PolynomialRingsNs1990 y - ε ≤ ∑ i, ‖s i‖ := by
  obtain ⟨n, p, hpn, h_step_hyp_20834, h_step_hyp_47996⟩ := abs_sum_exists_lem_16 y (by positivity : 0 < ε / π)
  set e : Fin n → EuclideanPlaneR2 := fun i => p (i + 1) - p i
  have hsum (f : EuclideanPlaneR2 → ℝ) : ∑ i, f (e i) = ∑ i ∈ range n, f (p (i + 1) - p i) :=
    Fin.sum_univ_eq_sum_range (fun i => f (p (i + 1) - p i)) n
  refine ⟨n, -(∑ i, (1 / 4 : ℝ) • e i), fun i => (1 / 2 : ℝ) • e i, fun b => ?_, ?_⟩
  · refine convex_measure_mem_lem_496 (Set.finite_range _) fun θ => ?_
    obtain ⟨q, hq⟩ := convex_measure_eq_lem_2064 y θ
    refine ⟨_, ⟨q, rfl⟩, ?_⟩
    have := abs_sum_le_lem_102 e b θ
    rw [hsum fun x => |coreArithmeticDef_940 θ x|] at this
    linarith [h_step_hyp_20834 θ]
  · have hw (φ : ℝ) : 2 * (coreArithmeticDef_100 (Set.range y) φ + coreArithmeticDef_100 (Set.range y) (φ + π)) ≤
        ∑ i ∈ range n, |coreArithmeticDef_940 φ (p (i + 1) - p i)| + 4 * (ε / π) := by
      obtain ⟨i, hi, h1⟩ := h_step_hyp_47996 φ
      obtain ⟨j, hj, h2⟩ := h_step_hyp_47996 (φ + π)
      have := abs_sum_le_lem_90 (fun k => coreArithmeticDef_940 φ (p k)) (congrArg (coreArithmeticDef_940 φ) hpn) hi hj
      simp only [← tensor_liouville_eq_lem_486, norm_eq_lem_284] at this h2
      linarith [le_abs_self (coreArithmeticDef_940 φ (p i - p j)), tensor_liouville_eq_lem_486 φ (p i) (p j)]
    have e2 : π * (4 * (ε / π)) / 2 = 2 * ε := by field_simp; ring
    simp only [norm_smul, ← mul_sum, hsum (‖·‖), convex_measure_eq_lem_6758]
    norm_num
    linarith [norm_sum_le_of_abs_lem_4 (tensor_liouville_le_lem_4 y) hw]

end Flat

end PlacedTensorLiouville
