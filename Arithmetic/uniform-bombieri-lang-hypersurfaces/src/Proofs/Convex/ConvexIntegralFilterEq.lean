module

public import Proofs.FlatCostsAndLiouville
import Proofs.Convex.ConvexIntegralComplexLe
import Proofs.Metric.DistNormFinsetLe

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace Flat
open AuxNs65 AuxNs65.AuxNs5795 AuxNs389.aux_sym_239 Real
variable {V : Type} [Fintype V] [Nonempty V]

omit [Nonempty V] in
private theorem aux_eq_lem_14621 (y : V → AuxNs119) : aux_sym_9435 y = aux_sym_8658 (Set.range y) := by
  simp only [aux_sym_9435, aux_sym_8658, i_sup_eq_lem_72]

private theorem aux_eq_lem_7319 (y : V → AuxNs119) (θ : ℝ) :
    aux_decl_429 (Set.range fun v => -y v) θ = aux_decl_429 (Set.range y) (θ + π) := by
  have h : ∀ v, aux_sym_3581 θ (-y v) = aux_sym_3581 (θ + π) (y v) := fun v => by
    rw [aux_eq_lem_9875, ← zero_sub, aux_eq_lem_8386, aux_eq_zero_lem_1202, zero_sub]
  exact le_antisymm (aux_le_lem_3019 fun v => h v ▸ aux_le_lem_9286 y v _)
    (aux_le_lem_3019 fun v => h v ▸ aux_le_lem_9286 (fun v => -y v) v θ)

theorem aux_eq_lem_16273 (y : V → AuxNs119) : aux_sym_9435 (fun v => -y v) = aux_sym_9435 y := by
  have h := integral_eq_lem_100 (aux_lem_113 y) π
  have hc := continuous_lem_185 y
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at h
  rw [aux_eq_lem_14621, aux_eq_lem_14621, aux_sym_8658]
  simp only [aux_eq_lem_7319]
  rw [intervalIntegral.integral_comp_add_right (aux_decl_429 (Set.range y)), zero_add,
    show 2 * π + π = π + π + π by ring, ← h]
  ring

private noncomputable def aux_sym_8070 (y : V → AuxNs119) (δ : ℝ) (q : V × Bool × Bool) : AuxNs119 :=
  y q.1 + !₂[if q.2.1 then δ else -δ, if q.2.2 then δ else -δ]

omit [Nonempty V] in
private theorem aux_le_lem_2395 (y : V → AuxNs119) {δ : ℝ} (hδ : 0 ≤ δ) (v : V) (θ : ℝ) :
    aux_sym_3581 θ (y v) + δ ≤ aux_decl_429 (Set.range (aux_sym_8070 y δ)) θ := by
  refine le_trans ?_ (aux_le_lem_9286 (aux_sym_8070 y δ) (v, decide (0 ≤ cos θ), decide (0 ≤ sin θ)) θ)
  have habs : ∀ x : ℝ, (if decide (0 ≤ x) then δ else -δ) * x = δ * |x| := fun x => by
    by_cases hx : 0 ≤ x
    · simp [hx, abs_of_nonneg hx]
    · simp [hx, abs_of_neg (not_le.1 hx)]
  have aux_sym_3753 : 1 ≤ |cos θ| + |sin θ| := by
    have h1 : cos θ ^ 2 ≤ |cos θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ)
    have h2 : sin θ ^ 2 ≤ |sin θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)
    linarith [cos_sq_add_sin_sq θ]
  rw [aux_sym_8070, aux_eq_lem_13105, aux_eq_lem_12343, habs, habs]
  linarith [mul_le_mul_of_nonneg_left aux_sym_3753 hδ]

private theorem aux_le_lem_2721 (y : V → AuxNs119) {δ : ℝ} (hδ : 0 ≤ δ) :
    aux_sym_8658 (Set.range (aux_sym_8070 y δ)) ≤ aux_sym_8658 (Set.range y) + π * (2 * δ) := by
  have hle : ∀ (b : Bool) (x : ℝ), |x| ≤ 1 → (if b then δ else -δ) * x ≤ δ := fun b x hx => by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hx).1 hδ
    have h2 := mul_le_mul_of_nonneg_left (abs_le.1 hx).2 hδ
    split_ifs <;> linarith
  refine aux_le_lem_3811 (aux_lem_113 _) (aux_lem_113 y) 0 _ fun θ => aux_le_lem_3019 fun q => ?_
  rw [aux_sym_8070, aux_eq_lem_13105, aux_eq_lem_12343, aux_eq_zero_lem_1202]
  linarith [aux_le_lem_9286 y q.1 θ, hle q.2.1 _ (abs_cos_le_one θ), hle q.2.2 _ (abs_sin_le_one θ)]

theorem convex_dist_le_lem (y : V → AuxNs119) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (v : ℕ → AuxNs119),
    Set.range y ⊆ convexHull ℝ (v '' Set.Iic n) ∧
    ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) ≤ 2 * (aux_sym_9435 y + ε) := by
  have hδ : 0 < ε / (2 * π) := div_pos hε two_pi_pos
  obtain ⟨n, p, hclosed, h_step_18435, h_step_42453⟩ := sum_le_lem_163 (aux_sym_8070 y (ε / (2 * π))) hδ
  refine ⟨n, p, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine convex_mem_lem_4 ((Set.finite_Iic n).image p) fun θ => ?_
    obtain ⟨i, hi, h⟩ := h_step_42453 θ
    exact ⟨p i, ⟨i, hi, rfl⟩, by linarith [aux_le_lem_2395 y hδ.le v θ]⟩
  · have h1 := norm_sum_le_lem_10 (aux_lem_113 _) h_step_18435
    have h2 := aux_le_lem_2721 y hδ.le
    rw [show π * (2 * (ε / (2 * π))) = ε by field_simp] at h2
    simp only [dist_comm (p _) (p (_ + 1)), dist_eq_norm (p (_ + 1))]
    rw [hclosed, dist_self, aux_eq_lem_14621]
    linarith

private theorem aux_lem_8896 (y : V → AuxNs119) (θ : ℝ) : ∃ q : V × V,
    aux_decl_429 (Set.range y) θ + aux_decl_429 (Set.range y) (θ + π) = 2 * aux_sym_3581 θ (midpoint ℝ (y q.1) (-y q.2)) := by
  obtain ⟨P, hP, -⟩ := aux_lem_3416 y
  obtain ⟨u, hu⟩ := (hP θ).1
  obtain ⟨v, aux_sym_6589⟩ := (hP (θ + π)).1
  refine ⟨(u, v), ?_⟩
  rw [(hP θ).aux_eq_lem_159, (hP (θ + π)).aux_eq_lem_159, ← hu, ← aux_sym_6589, aux_eq_lem_9875, midpoint_eq_smul_add, aux_eq_lem_8158,
    ← sub_eq_add_neg (y u), aux_eq_lem_8386, invOf_eq_inv]
  ring

omit [Fintype V] [Nonempty V] in
private theorem sum_le_lem_217 {n : ℕ} (e : Fin n → AuxNs119) (b : Fin n → Bool) (θ : ℝ) :
    4 * aux_sym_3581 θ (-(∑ i, (1 / 4 : ℝ) • e i) + ∑ i, (if b i then (1 / 2 : ℝ) • e i else 0)) ≤
      ∑ i, |aux_sym_3581 θ (e i)| := by
  have hsum : ∀ f : Fin n → AuxNs119, aux_sym_3581 θ (∑ i, f i) = ∑ i, aux_sym_3581 θ (f i) := fun f =>
    map_sum (⟨⟨aux_sym_3581 θ, aux_eq_zero_lem_1202 θ⟩, aux_eq_lem_13105 θ⟩ : AuxNs119 →+ ℝ) f univ
  rw [neg_add_eq_sub, aux_eq_lem_8386, hsum, hsum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs
  · rw [aux_eq_lem_8158, aux_eq_lem_8158]
    linarith [le_abs_self (aux_sym_3581 θ (e i))]
  · rw [aux_eq_lem_8158, aux_eq_zero_lem_1202]
    linarith [neg_le_abs (aux_sym_3581 θ (e i))]

theorem convex_norm_le_lem (y : V → AuxNs119) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (c : AuxNs119) (s : Fin n → AuxNs119),
    (∀ b : Fin n → Bool, c + ∑ i, (if b i then s i else 0) ∈
      convexHull ℝ (Set.range fun p : V × V => midpoint ℝ (y p.1) (-y p.2))) ∧ aux_sym_9435 y - ε ≤ ∑ i, ‖s i‖ := by
  obtain ⟨n, p, hclosed, h_step_18435, h_step_42453⟩ := sum_le_lem_163 y (div_pos hε pi_pos)
  let e : ℕ → AuxNs119 := fun i => p (i + 1) - p i
  refine ⟨n, -(∑ i : Fin n, (1 / 4 : ℝ) • e i), fun i => (1 / 2 : ℝ) • e i, fun b => ?_, ?_⟩
  · refine convex_mem_lem_4 (Set.finite_range _) fun θ => ?_
    obtain ⟨q, hq⟩ := aux_lem_8896 y θ
    have h1 := sum_le_lem_217 (fun i : Fin n => e i) b θ
    rw [Fin.sum_univ_eq_sum_range (fun i => |aux_sym_3581 θ (e i)|)] at h1
    exact ⟨_, ⟨q, rfl⟩, by linarith [h_step_18435 θ]⟩
  · have hlen := norm_sum_le_lem_11 (aux_lem_113 y) (n := n) (e := e) (δ := 4 * (ε / π)) fun φ => by
      obtain ⟨i, hi, h1⟩ := h_step_42453 φ
      obtain ⟨j, hj, h2⟩ := h_step_42453 (φ + π)
      have h3 := sum_le_lem_188 (fun i => aux_sym_3581 φ (p i)) (congrArg _ hclosed) hi hj
      rw [aux_eq_lem_9875] at h2
      simp only [e, aux_eq_lem_8386]
      linarith [le_abs_self (aux_sym_3581 φ (p i) - aux_sym_3581 φ (p j))]
    rw [show π * (4 * (ε / π)) / 2 = 2 * ε by field_simp; ring] at hlen
    simp only [norm_smul, Real.norm_eq_abs, abs_one_div, abs_two, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => ‖e i‖), aux_eq_lem_14621]
    linarith

end Flat

end aux_sym_4249
