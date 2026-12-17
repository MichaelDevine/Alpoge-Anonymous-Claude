module

public import Proofs.Measure.MeasureInnerProdTendstoLe2

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace aux_sym_4249
namespace AuxNs355
variable {X : Type*} [MetricSpace X] {γ γ' : ℝ≥0 → X} {c c' : ℝ}

def distNnrealDef_3 (γ : ℝ≥0 → X) (n : X) (t : ℝ≥0) : ℝ :=
  (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

theorem eq_of_tendsto_nhds_lem {n : X} {b : ℝ} (h : Tendsto (distNnrealDef_3 γ n) atTop (𝓝 b)) : aux_sym_5047 γ n = b :=
  h.limUnder_eq

theorem eq_of_nnreal_lem_15 {Y : Type*} [MetricSpace Y] {g : X → Y} (hg : Isometry g)
    (γ : ℝ≥0 → X) (n : X) :
    aux_sym_5047 (fun t => g (γ t)) (g n) = aux_sym_5047 γ n := by
  simp only [aux_sym_5047, hg.dist_eq]

theorem tendsto_nhds_lem_255 (a : ℝ) :
    Tendsto (fun t : ℝ≥0 => a / (2 * (t : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop two_pos)

theorem aux_eq_zero_lem_1681 (γ : ℝ≥0 → X) : aux_sym_5047 γ (γ 0) = 0 := by
  apply eq_of_tendsto_nhds_lem
  have e : distNnrealDef_3 γ (γ 0) = fun _ => 0 := by funext t; simp [distNnrealDef_3]
  rw [e]
  exact tendsto_const_nhds

theorem aux_lem_20132 (p : X) : AuxNs2942 (fun _ => p) 0 := by
  intro s t; simp

theorem aux_eq_zero_lem_143 (p n : X) : aux_sym_5047 (fun _ => p) n = 0 := by
  apply eq_of_tendsto_nhds_lem
  convert tendsto_nhds_lem_255 (-(dist n p ^ 2)) using 1
  funext t; simp [distNnrealDef_3, neg_div]

theorem AuxNs2942.dist_eq_lem_109 (h : AuxNs2942 γ c) (t : ℝ≥0) : dist (γ 0) (γ t) = c * t := by
  simp [h 0 t]

private theorem AuxNs2942.aux_le_lem_3859 (h : AuxNs2942 γ c) : 0 ≤ c := by
  have h1 := h.dist_eq_lem_109 1
  rw [NNReal.coe_one, mul_one] at h1
  rw [← h1]; exact dist_nonneg

variable [AuxNs355 X]

theorem AuxNs2942.aux_eq_lem_11197 (h : AuxNs2942 γ c) {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) :
    γ s = aux_sym_3431 (γ 0) (γ t) (s / t) := by
  have ht' : (0:ℝ) < t := ht
  have hst' : (s:ℝ) ≤ t := hst
  have hs' : (0:ℝ) ≤ s := s.2
  have hd : dist (γ s) (γ t) = c * (t - s) := by
    rw [h s t, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst')]
  apply eq_of_dist_lem_12 ⟨div_nonneg hs' ht'.le, (div_le_one ht').2 hst'⟩
  · rw [h.dist_eq_lem_109, h.dist_eq_lem_109]; apply le_of_eq; field_simp
  · rw [hd, h.dist_eq_lem_109]; apply le_of_eq; field_simp

theorem AuxNs2942.dist_nnreal_lem (h : AuxNs2942 γ c) (n : X) :
    AntitoneOn (fun t : ℝ≥0 => distNnrealDef_3 γ n t + dist n (γ 0) ^ 2 / (2 * t)) (Ioi 0) := by
  intro s hs t ht hst
  have hs' : (0:ℝ) < s := hs
  have ht' : (0:ℝ) < t := ht
  have hst' : (s:ℝ) ≤ t := hst
  have aux_sym_7077 := dist_le_lem_306 (γ 0) (γ t) n (t := (s:ℝ) / t)
    ⟨div_nonneg hs'.le ht'.le, (div_le_one ht').2 hst'⟩
  rw [← h.aux_eq_lem_11197 hst ht, h.dist_eq_lem_109] at aux_sym_7077
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (s:ℝ) / t := ⟨_, rfl⟩
  rw [← hτ] at aux_sym_7077
  have h_step_26995 : (s:ℝ) = τ * t := by rw [hτ, div_mul_cancel₀ _ ht'.ne']
  simp only [distNnrealDef_3, h.dist_eq_lem_109]
  rw [← add_div, ← add_div, div_le_div_iff₀ (by positivity) (by positivity), h_step_26995]
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_7077 ht'.le]

omit [AuxNs355 X] in
theorem AuxNs2942.aux_sym_6846 (h : AuxNs2942 γ c) (n : X) {t : ℝ≥0} (ht : 0 < t) :
    -(c * dist n (γ 0)) ≤ distNnrealDef_3 γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have ht' : (0:ℝ) < t := ht
  have hc := h.aux_le_lem_3859
  have h_step_35581 : dist n (γ t) ≤ dist n (γ 0) + c * t :=
    (dist_triangle _ _ _).trans_eq (by rw [h.dist_eq_lem_109])
  have h0 : 0 ≤ dist n (γ t) := dist_nonneg
  simp only [distNnrealDef_3, h.dist_eq_lem_109]
  rw [← add_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul h_step_35581 h_step_35581 h0 (by positivity)]

theorem AuxNs2942.tendsto_nhds_le_lem_14 (h : AuxNs2942 γ c) (n : X) :
    Tendsto (distNnrealDef_3 γ n) atTop (𝓝 (aux_sym_5047 γ n)) ∧
    ∀ t, 0 < t → aux_sym_5047 γ n ≤ distNnrealDef_3 γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have : Nonempty (Ioi (0:ℝ≥0)) := ⟨⟨1, one_pos⟩⟩
  have hbdd : BddBelow (range fun t : Ioi (0:ℝ≥0) =>
      distNnrealDef_3 γ n t + dist n (γ 0) ^ 2 / (2 * (t : ℝ≥0))) :=
    ⟨-(c * dist n (γ 0)), by rintro _ ⟨t, rfl⟩; exact h.aux_sym_6846 n t.2⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ⨅ t : Ioi (0:ℝ≥0), distNnrealDef_3 γ n t + dist n (γ 0) ^ 2 / (2 * (t : ℝ≥0)) :=
    ⟨_, rfl⟩
  have hle : ∀ t : ℝ≥0, 0 < t → L ≤ distNnrealDef_3 γ n t + dist n (γ 0) ^ 2 / (2 * t) := fun t ht =>
    hL ▸ ciInf_le hbdd ⟨t, ht⟩
  have hF : Tendsto (fun t : ℝ≥0 => distNnrealDef_3 γ n t + dist n (γ 0) ^ 2 / (2 * t)) atTop (𝓝 L) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [eventually_gt_atTop 0] with t ht using ha.trans_le (hle t ht)
    · rw [hL] at hb
      obtain ⟨t₀, ht₀⟩ := exists_lt_of_ciInf_lt hb
      have h0 : (0:ℝ≥0) < t₀ := t₀.2
      filter_upwards [eventually_ge_atTop (t₀ : ℝ≥0)] with t ht
      exact (h.dist_nnreal_lem n h0 (show (0:ℝ≥0) < t from h0.trans_le ht) ht).trans_lt ht₀
  have hQ : Tendsto (distNnrealDef_3 γ n) atTop (𝓝 L) := by
    have := hF.sub (tendsto_nhds_lem_255 (dist n (γ 0) ^ 2))
    rw [sub_zero] at this
    exact this.congr fun t => add_sub_cancel_right _ _
  rw [eq_of_tendsto_nhds_lem hQ]
  exact ⟨hQ, hle⟩

theorem AuxNs2942.tendsto_nhds_lem_40 (h : AuxNs2942 γ c) (n : X) : Tendsto (distNnrealDef_3 γ n) atTop (𝓝 (aux_sym_5047 γ n)) :=
  (h.tendsto_nhds_le_lem_14 n).1

theorem AuxNs2942.dist_le_lem_152 (h : AuxNs2942 γ c) (n : X) :
    dist n (γ 1) ^ 2 ≤ dist n (γ 0) ^ 2 + c ^ 2 - 2 * aux_sym_5047 γ n := by
  have := (h.tendsto_nhds_le_lem_14 n).2 1 one_pos
  simp only [distNnrealDef_3, h.dist_eq_lem_109, NNReal.coe_one, mul_one] at this
  linarith

theorem AuxNs2942.dist_le_lem_141 (h : AuxNs2942 γ c) (h' : AuxNs2942 γ' c') {D : ℝ}
    (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t) (n n' : X) :
    (aux_sym_5047 γ n - aux_sym_5047 γ' n) - (aux_sym_5047 γ n' - aux_sym_5047 γ' n') ≤ D * dist n n' := by
  refine le_of_tendsto (((h.tendsto_nhds_lem_40 n).sub (h'.tendsto_nhds_lem_40 n)).sub
    ((h.tendsto_nhds_lem_40 n').sub (h'.tendsto_nhds_lem_40 n'))) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0:ℝ) < t := ht
  have hq := aux_sym_1413 n n' (γ t) (γ' t)
  have hm := mul_le_mul_of_nonneg_left (hD t)
    (mul_nonneg zero_le_two (dist_nonneg (x := n) (y := n')))
  have e : ∀ a b d e : ℝ, a / (2 * t) - b / (2 * t) - (d / (2 * t) - e / (2 * t)) =
      (a - b - (d - e)) / (2 * t) := by intros; ring
  simp only [distNnrealDef_3]
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith

theorem AuxNs2942.dist_le_lem_296 (h : AuxNs2942 γ c) (h' : AuxNs2942 γ' c') {D : ℝ}
    (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t) (n n' : X) :
    |(aux_sym_5047 γ n - aux_sym_5047 γ' n) - (aux_sym_5047 γ n' - aux_sym_5047 γ' n')| ≤ D * dist n n' := by
  refine abs_sub_le_iff.2 ⟨h.dist_le_lem_141 h' hD n n', ?_⟩
  rw [dist_comm]; exact h.dist_le_lem_141 h' hD n' n

theorem AuxNs2942.dist_le_lem_211 (h : AuxNs2942 γ c) (n n' : X) : |aux_sym_5047 γ n - aux_sym_5047 γ n'| ≤ c * dist n n' := by
  have := h.dist_le_lem_296 (aux_lem_20132 (γ 0)) (D := c)
    (fun t => (dist_comm _ _).trans_le (h.dist_eq_lem_109 t).le) n n'
  simpa [aux_eq_zero_lem_143] using this

theorem AuxNs2942.continuous_lem_39 (h : AuxNs2942 γ c) : Continuous (aux_sym_5047 γ) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨c, h.aux_le_lem_3859⟩) fun n n' => by
    rw [Real.dist_eq]; exact h.dist_le_lem_211 n n').continuous

theorem AuxNs2942.eq_of_nnreal_lem_307 (h : AuxNs2942 γ c) (ξ : ℝ≥0) (n : X) :
    aux_sym_5047 (fun t => γ (t * ξ)) n = ξ * aux_sym_5047 γ n := by
  rcases eq_zero_or_pos ξ with hξ | hξ
  · subst hξ; simp [aux_eq_zero_lem_143]
  · apply eq_of_tendsto_nhds_lem
    have h_step_26704 : (0:ℝ) < ξ := hξ
    refine (((h.tendsto_nhds_lem_40 n).comp (tendsto_id.atTop_mul_const hξ)).const_mul (ξ:ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (0:ℝ) < t := ht
    simp only [Function.comp, id, distNnrealDef_3, zero_mul, NNReal.coe_mul]
    field_simp

end AuxNs355
end aux_sym_4249
