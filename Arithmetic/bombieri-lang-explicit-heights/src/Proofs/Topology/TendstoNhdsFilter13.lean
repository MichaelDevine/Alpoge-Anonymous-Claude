module

public import Proofs.Measure.MeasureInnerProdTendstoLe

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace aux_sym_4249
namespace AuxNs355
variable {X : Type*} [MetricSpace X] {γ γ' : ℝ≥0 → X} {c c' : ℝ}

def distNnrealDef_3 (γ : ℝ≥0 → X) (n : X) (t : ℝ≥0) : ℝ := (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

theorem eq_of_tendsto_nhds_lem {n : X} {b : ℝ} (h : Tendsto (distNnrealDef_3 γ n) atTop (𝓝 b)) : aux_sym_5047 γ n = b := h.limUnder_eq

theorem eq_of_nnreal_lem_15 {Y : Type*} [MetricSpace Y] {g : X → Y} (hg : Isometry g) (γ : ℝ≥0 → X) (n : X) :
    aux_sym_5047 (fun t => g (γ t)) (g n) = aux_sym_5047 γ n := by
  simp only [aux_sym_5047, hg.dist_eq]

theorem tendsto_nhds_lem_255 (a : ℝ) : Tendsto (fun t : ℝ≥0 => a / (2 * (t : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id |>.const_mul_atTop two_pos)

theorem aux_eq_zero_lem_1681 (γ : ℝ≥0 → X) : aux_sym_5047 γ (γ 0) = 0 :=
  eq_of_tendsto_nhds_lem (tendsto_const_nhds.congr fun t => by rw [distNnrealDef_3, sub_self, zero_div])

theorem aux_lem_20132 (p : X) : AuxNs2942 (fun _ => p) 0 := fun _ _ => by rw [dist_self, zero_mul]

theorem aux_eq_zero_lem_143 (p n : X) : aux_sym_5047 (fun _ => p) n = 0 :=
  eq_of_tendsto_nhds_lem ((tendsto_nhds_lem_255 (-dist n p ^ 2)).congr fun t => by simp [distNnrealDef_3])

theorem AuxNs2942.dist_eq_lem_109 (h : AuxNs2942 γ c) (t : ℝ≥0) : dist (γ 0) (γ t) = c * t := by
  rw [h, NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg t.coe_nonneg]

variable [AuxNs355 X]

theorem AuxNs2942.aux_eq_lem_11197 (h : AuxNs2942 γ c) {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) :
    γ s = aux_sym_3431 (γ 0) (γ t) (s / t) := by
  have ht' : (0 : ℝ) < t := ht
  have hst' : (s : ℝ) ≤ t := hst
  have cn := dist_le_lem_306 (γ 0) (γ t) (γ s) (t := s / t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [dist_comm (γ s) (γ 0), h.dist_eq_lem_109, h.dist_eq_lem_109, h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst')] at cn
  have zero : (1 - (s : ℝ) / t) * (c * s) ^ 2 + s / t * (c * (t - s)) ^ 2 - s / t * (1 - s / t) * (c * t) ^ 2 = 0 := by
    field_simp
    ring
  rw [zero] at cn
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm cn (sq_nonneg _)))

theorem AuxNs2942.dist_nnreal_lem (h : AuxNs2942 γ c) (n : X) :
    AntitoneOn (fun t : ℝ≥0 => distNnrealDef_3 γ n t + dist n (γ 0) ^ 2 / (2 * t)) (Ioi 0) := by
  intro s hs t ht hst
  have hs' : (0 : ℝ) < s := hs
  have ht' : (0 : ℝ) < t := ht
  have hst' : (s : ℝ) ≤ t := hst
  have cn := dist_le_lem_306 (γ 0) (γ t) n (t := s / t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [← h.aux_eq_lem_11197 hst ht, h.dist_eq_lem_109] at cn
  simp only [distNnrealDef_3, h.dist_eq_lem_109, ← add_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (t : ℝ) * dist n (γ s) ^ 2 ≤
      (t - s) * dist n (γ 0) ^ 2 + s * dist n (γ t) ^ 2 - s * (t - s) * t * c ^ 2 := by
    refine (mul_le_mul_of_nonneg_left cn ht'.le).trans_eq ?_
    field_simp
  nlinarith

omit [AuxNs355 X] in
theorem AuxNs2942.aux_sym_6846 (h : AuxNs2942 γ c) (n : X) {t : ℝ≥0} (ht : 0 < t) :
    -(c * dist n (γ 0)) ≤ distNnrealDef_3 γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have ht' : (0 : ℝ) < t := ht
  have aux_sym_9805 := dist_triangle n (γ 0) (γ t)
  rw [h.dist_eq_lem_109] at aux_sym_9805
  have sq := pow_le_pow_left₀ dist_nonneg aux_sym_9805 2
  rw [distNnrealDef_3, h.dist_eq_lem_109, ← add_div, le_div_iff₀ (by positivity)]
  nlinarith

theorem AuxNs2942.tendsto_nhds_le_lem_14 (h : AuxNs2942 γ c) (n : X) : Tendsto (distNnrealDef_3 γ n) atTop (𝓝 (aux_sym_5047 γ n)) ∧
    ∀ t, 0 < t → aux_sym_5047 γ n ≤ distNnrealDef_3 γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  set g := fun t : ℝ≥0 => distNnrealDef_3 γ n t + dist n (γ 0) ^ 2 / (2 * t) with hg
  have anti : Antitone fun t : ℝ≥0 => g (max t 1) := fun s t hst =>
    h.dist_nnreal_lem n (lt_max_of_lt_right one_pos) (lt_max_of_lt_right one_pos) (max_le_max_right 1 hst)
  have bdd : BddBelow (range fun t : ℝ≥0 => g (max t 1)) :=
    ⟨_, by rintro _ ⟨t, rfl⟩; exact h.aux_sym_6846 n (lt_max_of_lt_right one_pos)⟩
  have lim : Tendsto g atTop (𝓝 (⨅ t, g (max t 1))) := by
    refine (tendsto_atTop_ciInf anti bdd).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [max_eq_left ht]
  have lim' : Tendsto (distNnrealDef_3 γ n) atTop (𝓝 (⨅ t, g (max t 1))) := by
    have := lim.sub (tendsto_nhds_lem_255 (dist n (γ 0) ^ 2))
    rw [sub_zero] at this
    exact this.congr fun t => add_sub_cancel_right _ _
  rw [eq_of_tendsto_nhds_lem lim']
  refine ⟨lim', fun t ht => le_of_tendsto lim ?_⟩
  filter_upwards [eventually_ge_atTop t] with s hs
  exact h.dist_nnreal_lem n ht (ht.trans_le hs) hs

theorem AuxNs2942.tendsto_nhds_lem_40 (h : AuxNs2942 γ c) (n : X) : Tendsto (distNnrealDef_3 γ n) atTop (𝓝 (aux_sym_5047 γ n)) :=
  (h.tendsto_nhds_le_lem_14 n).1

theorem AuxNs2942.dist_le_lem_152 (h : AuxNs2942 γ c) (n : X) :
    dist n (γ 1) ^ 2 ≤ dist n (γ 0) ^ 2 + c ^ 2 - 2 * aux_sym_5047 γ n := by
  have := (h.tendsto_nhds_le_lem_14 n).2 1 one_pos
  rw [distNnrealDef_3, h.dist_eq_lem_109, NNReal.coe_one] at this
  linarith

theorem AuxNs2942.dist_le_lem_141 (h : AuxNs2942 γ c) (h' : AuxNs2942 γ' c') {D : ℝ} (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t)
    (n n' : X) : (aux_sym_5047 γ n - aux_sym_5047 γ' n) - (aux_sym_5047 γ n' - aux_sym_5047 γ' n') ≤ D * dist n n' := by
  refine le_of_tendsto (((h.tendsto_nhds_lem_40 n).sub (h'.tendsto_nhds_lem_40 n)).sub
    ((h.tendsto_nhds_lem_40 n').sub (h'.tendsto_nhds_lem_40 n'))) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℝ) < t := ht
  have q := aux_sym_1413 n n' (γ t) (γ' t)
  have := mul_le_mul_of_nonneg_left (hD t) (dist_nonneg (x := n) (y := n'))
  simp only [distNnrealDef_3, ← sub_div]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem AuxNs2942.dist_le_lem_296 (h : AuxNs2942 γ c) (h' : AuxNs2942 γ' c') {D : ℝ} (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t)
    (n n' : X) : |(aux_sym_5047 γ n - aux_sym_5047 γ' n) - (aux_sym_5047 γ n' - aux_sym_5047 γ' n')| ≤ D * dist n n' := by
  have h₁ := h.dist_le_lem_141 h' hD n n'
  have h₂ := h.dist_le_lem_141 h' hD n' n
  rw [dist_comm n' n] at h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem AuxNs2942.dist_le_lem_211 (h : AuxNs2942 γ c) (n n' : X) : |aux_sym_5047 γ n - aux_sym_5047 γ n'| ≤ c * dist n n' := by
  simpa only [aux_eq_zero_lem_143, sub_zero] using h.dist_le_lem_296 (aux_lem_20132 (γ 0))
    (fun t => by rw [dist_comm, h.dist_eq_lem_109]) n n'

theorem AuxNs2942.continuous_lem_39 (h : AuxNs2942 γ c) : Continuous (aux_sym_5047 γ) :=
  (LipschitzWith.of_dist_le' (K := c) fun n n' => h.dist_le_lem_211 n n').continuous

theorem AuxNs2942.eq_of_nnreal_lem_307 (h : AuxNs2942 γ c) (ξ : ℝ≥0) (n : X) : aux_sym_5047 (fun t => γ (t * ξ)) n = ξ * aux_sym_5047 γ n := by
  rcases eq_zero_or_pos ξ with rfl | hξ
  · simp only [mul_zero, aux_eq_zero_lem_143, NNReal.coe_zero, zero_mul]
  have h_step_26704 : (0 : ℝ) < ξ := hξ
  have lim : Tendsto (fun t : ℝ≥0 => t * ξ) atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    simpa using (NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const h_step_26704
  refine eq_of_tendsto_nhds_lem ((((h.tendsto_nhds_lem_40 n).comp lim).const_mul (ξ : ℝ)).congr fun t => ?_)
  simp only [distNnrealDef_3, Function.comp, zero_mul, NNReal.coe_mul]
  rcases eq_or_lt_of_le t.coe_nonneg with e | e
  · simp [← e]
  · field_simp

end AuxNs355
end aux_sym_4249
