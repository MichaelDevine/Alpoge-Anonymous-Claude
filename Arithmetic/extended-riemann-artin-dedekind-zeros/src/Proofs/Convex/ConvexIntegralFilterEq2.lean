module

public import Proofs.FlatCostsAndLiouville
import Proofs.Convex.ConvexIntegralComplexLe2
import Proofs.Metric.DistFinsetSumLe

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace Flat
open AuxNs65 AuxNs65.AuxNs5795 AuxNs389.aux_sym_239 Real
variable {V : Type} [Fintype V] [Nonempty V]

omit [Nonempty V] in
private theorem aux_eq_lem_14621 (y : V → AuxNs119) : aux_sym_9435 y = aux_sym_8658 (Set.range y) := by
  simp [aux_sym_9435, aux_sym_8658, i_sup_eq_lem_72]

theorem aux_eq_lem_16273 (y : V → AuxNs119) : aux_sym_9435 (fun v => -y v) = aux_sym_9435 y := by
  have h θ : aux_decl_429 (Set.range fun v => -y v) θ = aux_decl_429 (Set.range y) (θ + π) := by
    simp [i_sup_eq_lem_72, cos_add_pi, sin_add_pi]
  rw [aux_eq_lem_14621, aux_eq_lem_14621, aux_sym_8658, aux_sym_8658]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_add_right (aux_decl_429 (Set.range y)), zero_add, add_comm (2 * π),
    (aux_lem_3022 _).intervalIntegral_add_eq π 0, zero_add]

private noncomputable def aux_sym_8070 (y : V → AuxNs119) (δ : ℝ) (q : V × Bool × Bool) : AuxNs119 :=
  y q.1 + !₂[if q.2.1 then δ else -δ, if q.2.2 then δ else -δ]

omit [Nonempty V] in
private theorem aux_le_lem_2395 (y : V → AuxNs119) {δ : ℝ} (hδ : 0 ≤ δ) (v : V) (θ : ℝ) :
    aux_sym_3581 θ (y v) + δ ≤ aux_decl_429 (Set.range (aux_sym_8070 y δ)) θ := by
  have key (x : ℝ) : (if decide (0 ≤ x) then δ else -δ) * x = δ * |x| := by
    by_cases h : 0 ≤ x
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.mp h)]
  have h1 : 1 ≤ |cos θ| + |sin θ| := by
    nlinarith [sq_abs (cos θ), sq_abs (sin θ), sin_sq_add_cos_sq θ, abs_nonneg (cos θ),
      abs_nonneg (sin θ)]
  have := aux_le_lem_9286 (aux_sym_8070 y δ) (v, decide (0 ≤ cos θ), decide (0 ≤ sin θ)) θ
  simp only [aux_sym_8070, aux_eq_lem_13105, aux_eq_lem_12343, key] at this
  nlinarith

private theorem aux_le_lem_2721 (y : V → AuxNs119) {δ : ℝ} (hδ : 0 ≤ δ) :
    aux_sym_8658 (Set.range (aux_sym_8070 y δ)) ≤ aux_sym_8658 (Set.range y) + π * (2 * δ) := by
  refine aux_le_lem_3811 (aux_lem_113 _) (aux_lem_113 y) 0 (2 * δ) fun θ => ?_
  have hb (b : Bool) (x : ℝ) (hx : |x| ≤ 1) : (if b then δ else -δ) * x ≤ δ := by
    cases b <;> simp <;> nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
  refine aux_le_lem_3019 fun q => ?_
  simp only [aux_sym_8070, aux_eq_lem_13105, aux_eq_lem_12343, aux_eq_zero_lem_1202]
  linarith [aux_le_lem_9286 y q.1 θ, hb q.2.1 _ (abs_cos_le_one θ), hb q.2.2 _ (abs_sin_le_one θ)]

theorem convex_dist_le_lem (y : V → AuxNs119) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (v : ℕ → AuxNs119),
    Set.range y ⊆ convexHull ℝ (v '' Set.Iic n) ∧
    ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) ≤ 2 * (aux_sym_9435 y + ε) := by
  have hδ : 0 ≤ ε / (2 * π) := by positivity
  obtain ⟨n, p, hpn, h_step_18435, h_step_42453⟩ :=
    sum_le_lem_163 (aux_sym_8070 y (ε / (2 * π))) (by positivity : 0 < ε / (2 * π))
  refine ⟨n, p, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine convex_mem_lem_4 ((Set.finite_Iic n).image p) fun θ => ?_
    obtain ⟨i, hi, h⟩ := h_step_42453 θ
    exact ⟨p i, ⟨i, hi, rfl⟩, by linarith [aux_le_lem_2395 y hδ v θ]⟩
  · have hs : ∑ i ∈ range n, dist (p i) (p (i + 1)) = ∑ i ∈ range n, ‖p (i + 1) - p i‖ :=
      sum_congr rfl fun i _ => by rw [dist_comm, dist_eq_norm]
    have e : π * (2 * (ε / (2 * π))) = ε := by field_simp
    rw [hpn, dist_self, add_zero, aux_eq_lem_14621, hs]
    linarith [aux_le_lem_2721 y hδ, norm_sum_le_lem_10 (aux_lem_113 _) h_step_18435]

private theorem aux_lem_8896 (y : V → AuxNs119) (θ : ℝ) : ∃ q : V × V,
    aux_decl_429 (Set.range y) θ + aux_decl_429 (Set.range y) (θ + π) =
      2 * aux_sym_3581 θ (midpoint ℝ (y q.1) (-y q.2)) := by
  obtain ⟨P, hP, -⟩ := aux_lem_3416 y
  obtain ⟨⟨u, hu⟩, -⟩ := hP θ
  obtain ⟨⟨w, hw⟩, -⟩ := hP (θ + π)
  refine ⟨(u, w), ?_⟩
  rw [(hP θ).aux_eq_lem_159, (hP (θ + π)).aux_eq_lem_159, ← hu, ← hw, aux_eq_lem_9875]
  simp [aux_sym_3581, midpoint_eq_smul_add]
  ring

omit [Fintype V] [Nonempty V] in
private theorem sum_le_lem_217 {n : ℕ} (e : Fin n → AuxNs119) (b : Fin n → Bool) (θ : ℝ) :
    4 * aux_sym_3581 θ (-(∑ i, (1 / 4 : ℝ) • e i) + ∑ i, (if b i then (1 / 2 : ℝ) • e i else 0)) ≤
      ∑ i, |aux_sym_3581 θ (e i)| := by
  let L : AuxNs119 →+ ℝ := AddMonoidHom.mk' (aux_sym_3581 θ) (aux_eq_lem_13105 θ)
  have hL (p : AuxNs119) : aux_sym_3581 θ p = L p := rfl
  have h (i : Fin n) : 4 * aux_sym_3581 θ (if b i then (1 / 2 : ℝ) • e i else 0) -
      4 * aux_sym_3581 θ ((1 / 4 : ℝ) • e i) ≤ |aux_sym_3581 θ (e i)| := by
    split_ifs <;> simp only [aux_eq_lem_8158, aux_eq_zero_lem_1202] <;>
      linarith [le_abs_self (aux_sym_3581 θ (e i)), neg_le_abs (aux_sym_3581 θ (e i))]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => h i)
  simp only [hL, map_add, map_neg, map_sum]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  ring

theorem convex_norm_le_lem (y : V → AuxNs119) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : AuxNs119) (s : Fin n → AuxNs119),
    (∀ b : Fin n → Bool, c + ∑ i, (if b i then s i else 0) ∈
      convexHull ℝ (Set.range fun p : V × V => midpoint ℝ (y p.1) (-y p.2))) ∧
      aux_sym_9435 y - ε ≤ ∑ i, ‖s i‖ := by
  obtain ⟨n, p, hpn, h_step_18435, h_step_42453⟩ := sum_le_lem_163 y (by positivity : 0 < ε / π)
  set e : Fin n → AuxNs119 := fun i => p (i + 1) - p i
  have hsum (f : AuxNs119 → ℝ) : ∑ i, f (e i) = ∑ i ∈ range n, f (p (i + 1) - p i) :=
    Fin.sum_univ_eq_sum_range (fun i => f (p (i + 1) - p i)) n
  refine ⟨n, -(∑ i, (1 / 4 : ℝ) • e i), fun i => (1 / 2 : ℝ) • e i, fun b => ?_, ?_⟩
  · refine convex_mem_lem_4 (Set.finite_range _) fun θ => ?_
    obtain ⟨q, hq⟩ := aux_lem_8896 y θ
    refine ⟨_, ⟨q, rfl⟩, ?_⟩
    have := sum_le_lem_217 e b θ
    rw [hsum fun x => |aux_sym_3581 θ x|] at this
    linarith [h_step_18435 θ]
  · have hw (φ : ℝ) : 2 * (aux_decl_429 (Set.range y) φ + aux_decl_429 (Set.range y) (φ + π)) ≤
        ∑ i ∈ range n, |aux_sym_3581 φ (p (i + 1) - p i)| + 4 * (ε / π) := by
      obtain ⟨i, hi, h1⟩ := h_step_42453 φ
      obtain ⟨j, hj, h2⟩ := h_step_42453 (φ + π)
      have := sum_le_lem_188 (fun k => aux_sym_3581 φ (p k)) (congrArg (aux_sym_3581 φ) hpn) hi hj
      simp only [← aux_eq_lem_8386, aux_eq_lem_9875] at this h2
      linarith [le_abs_self (aux_sym_3581 φ (p i - p j)), aux_eq_lem_8386 φ (p i) (p j)]
    have e2 : π * (4 * (ε / π)) / 2 = 2 * ε := by field_simp; ring
    simp only [norm_smul, ← mul_sum, hsum (‖·‖), aux_eq_lem_14621]
    norm_num
    linarith [norm_sum_le_lem_11 (aux_lem_113 y) hw]

end Flat

end aux_sym_4249
