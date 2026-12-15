module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart36

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs176
variable {X : Type*} [MetricSpace X] {γ γ' : ℝ≥0 → X} {c c' : ℝ}

def tendstoDef_14 (γ : ℝ≥0 → X) (n : X) (t : ℝ≥0) : ℝ :=
  (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

theorem core_arithmetic_eq_of_tendsto_lem_2 {n : X} {b : ℝ} (h : Tendsto (tendstoDef_14 γ n) atTop (𝓝 b)) : convexMeasureDef_398 γ n = b :=
  h.limUnder_eq

theorem core_arithmetic_eq_lem_600 {Y : Type*} [MetricSpace Y] {g : X → Y} (hg : Isometry g)
    (γ : ℝ≥0 → X) (n : X) :
    convexMeasureDef_398 (fun t => g (γ t)) (g n) = convexMeasureDef_398 γ n := by
  simp only [convexMeasureDef_398, hg.dist_eq]

theorem tendsto_abs_eq_zero_lem (a : ℝ) :
    Tendsto (fun t : ℝ≥0 => a / (2 * (t : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop two_pos)

theorem core_arithmetic_eq_zero_lem_830 (γ : ℝ≥0 → X) : convexMeasureDef_398 γ (γ 0) = 0 := by
  apply core_arithmetic_eq_of_tendsto_lem_2
  have e : tendstoDef_14 γ (γ 0) = fun _ => 0 := by funext t; simp [tendstoDef_14]
  rw [e]
  exact tendsto_const_nhds

theorem core_arithmetic_eq_zero_lem_640 (p : X) : CoreArithmeticNs1718 (fun _ => p) 0 := by
  intro s t; simp

theorem core_arithmetic_eq_zero_lem_78 (p n : X) : convexMeasureDef_398 (fun _ => p) n = 0 := by
  apply core_arithmetic_eq_of_tendsto_lem_2
  convert tendsto_abs_eq_zero_lem (-(dist n p ^ 2)) using 1
  funext t; simp [tendstoDef_14, neg_div]

theorem CoreArithmeticNs1718.core_arithmetic_lt_lem_640 (h : CoreArithmeticNs1718 γ c) (t : ℝ≥0) : dist (γ 0) (γ t) = c * t := by
  simp [h 0 t]

private theorem CoreArithmeticNs1718.core_arithmetic_le_lem_2566 (h : CoreArithmeticNs1718 γ c) : 0 ≤ c := by
  have h1 := h.core_arithmetic_lt_lem_640 1
  rw [NNReal.coe_one, mul_one] at h1
  rw [← h1]; exact dist_nonneg

variable [CoreArithmeticNs176 X]

theorem CoreArithmeticNs1718.convex_measure_eq_lem_5074 (h : CoreArithmeticNs1718 γ c) {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) :
    γ s = polynomial_rings_eq_lem_2166 (γ 0) (γ t) (s / t) := by
  have ht' : (0:ℝ) < t := ht
  have hst' : (s:ℝ) ≤ t := hst
  have hs' : (0:ℝ) ≤ s := s.2
  have hd : dist (γ s) (γ t) = c * (t - s) := by
    rw [h s t, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst')]
  apply convex_measure_eq_lem_4812 ⟨div_nonneg hs' ht'.le, (div_le_one ht').2 hst'⟩
  · rw [h.core_arithmetic_lt_lem_640, h.core_arithmetic_lt_lem_640]; apply le_of_eq; field_simp
  · rw [hd, h.core_arithmetic_lt_lem_640]; apply le_of_eq; field_simp

theorem CoreArithmeticNs1718.core_arithmetic_eq_lem_1560 (h : CoreArithmeticNs1718 γ c) (n : X) :
    AntitoneOn (fun t : ℝ≥0 => tendstoDef_14 γ n t + dist n (γ 0) ^ 2 / (2 * t)) (Ioi 0) := by
  intro s hs t ht hst
  have hs' : (0:ℝ) < s := hs
  have ht' : (0:ℝ) < t := ht
  have hst' : (s:ℝ) ≤ t := hst
  have core_arithmetic_mem_lem_832 := convex_measure_le_lem_3406 (γ 0) (γ t) n (t := (s:ℝ) / t)
    ⟨div_nonneg hs'.le ht'.le, (div_le_one ht').2 hst'⟩
  rw [← h.convex_measure_eq_lem_5074 hst ht, h.core_arithmetic_lt_lem_640] at core_arithmetic_mem_lem_832
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (s:ℝ) / t := ⟨_, rfl⟩
  rw [← hτ] at core_arithmetic_mem_lem_832
  have h_eq_hyp_4664 : (s:ℝ) = τ * t := by rw [hτ, div_mul_cancel₀ _ ht'.ne']
  simp only [tendstoDef_14, h.core_arithmetic_lt_lem_640]
  rw [← add_div, ← add_div, div_le_div_iff₀ (by positivity) (by positivity), h_eq_hyp_4664]
  nlinarith [mul_le_mul_of_nonneg_left core_arithmetic_mem_lem_832 ht'.le]

omit [CoreArithmeticNs176 X] in
theorem CoreArithmeticNs1718.core_arithmetic_le_lem_4236 (h : CoreArithmeticNs1718 γ c) (n : X) {t : ℝ≥0} (ht : 0 < t) :
    -(c * dist n (γ 0)) ≤ tendstoDef_14 γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have ht' : (0:ℝ) < t := ht
  have hc := h.core_arithmetic_le_lem_2566
  have h_eq_hyp_6180 : dist n (γ t) ≤ dist n (γ 0) + c * t :=
    (dist_triangle _ _ _).trans_eq (by rw [h.core_arithmetic_lt_lem_640])
  have h0 : 0 ≤ dist n (γ t) := dist_nonneg
  simp only [tendstoDef_14, h.core_arithmetic_lt_lem_640]
  rw [← add_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul h_eq_hyp_6180 h_eq_hyp_6180 h0 (by positivity)]

theorem CoreArithmeticNs1718.tendsto_le_lem_32 (h : CoreArithmeticNs1718 γ c) (n : X) :
    Tendsto (tendstoDef_14 γ n) atTop (𝓝 (convexMeasureDef_398 γ n)) ∧
    ∀ t, 0 < t → convexMeasureDef_398 γ n ≤ tendstoDef_14 γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have : Nonempty (Ioi (0:ℝ≥0)) := ⟨⟨1, one_pos⟩⟩
  have hbdd : BddBelow (range fun t : Ioi (0:ℝ≥0) =>
      tendstoDef_14 γ n t + dist n (γ 0) ^ 2 / (2 * (t : ℝ≥0))) :=
    ⟨-(c * dist n (γ 0)), by rintro _ ⟨t, rfl⟩; exact h.core_arithmetic_le_lem_4236 n t.2⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ⨅ t : Ioi (0:ℝ≥0), tendstoDef_14 γ n t + dist n (γ 0) ^ 2 / (2 * (t : ℝ≥0)) :=
    ⟨_, rfl⟩
  have hle : ∀ t : ℝ≥0, 0 < t → L ≤ tendstoDef_14 γ n t + dist n (γ 0) ^ 2 / (2 * t) := fun t ht =>
    hL ▸ ciInf_le hbdd ⟨t, ht⟩
  have hF : Tendsto (fun t : ℝ≥0 => tendstoDef_14 γ n t + dist n (γ 0) ^ 2 / (2 * t)) atTop (𝓝 L) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [eventually_gt_atTop 0] with t ht using ha.trans_le (hle t ht)
    · rw [hL] at hb
      obtain ⟨t₀, ht₀⟩ := exists_lt_of_ciInf_lt hb
      have h0 : (0:ℝ≥0) < t₀ := t₀.2
      filter_upwards [eventually_ge_atTop (t₀ : ℝ≥0)] with t ht
      exact (h.core_arithmetic_eq_lem_1560 n h0 (show (0:ℝ≥0) < t from h0.trans_le ht) ht).trans_lt ht₀
  have hQ : Tendsto (tendstoDef_14 γ n) atTop (𝓝 L) := by
    have := hF.sub (tendsto_abs_eq_zero_lem (dist n (γ 0) ^ 2))
    rw [sub_zero] at this
    exact this.congr fun t => add_sub_cancel_right _ _
  rw [core_arithmetic_eq_of_tendsto_lem_2 hQ]
  exact ⟨hQ, hle⟩

theorem CoreArithmeticNs1718.tendsto_le_lem_4 (h : CoreArithmeticNs1718 γ c) (n : X) : Tendsto (tendstoDef_14 γ n) atTop (𝓝 (convexMeasureDef_398 γ n)) :=
  (h.tendsto_le_lem_32 n).1

theorem CoreArithmeticNs1718.core_arithmetic_le_lem_2872 (h : CoreArithmeticNs1718 γ c) (n : X) :
    dist n (γ 1) ^ 2 ≤ dist n (γ 0) ^ 2 + c ^ 2 - 2 * convexMeasureDef_398 γ n := by
  have := (h.tendsto_le_lem_32 n).2 1 one_pos
  simp only [tendstoDef_14, h.core_arithmetic_lt_lem_640, NNReal.coe_one, mul_one] at this
  linarith

theorem CoreArithmeticNs1718.core_arithmetic_le_lem_2568 (h : CoreArithmeticNs1718 γ c) (h' : CoreArithmeticNs1718 γ' c') {D : ℝ}
    (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t) (n n' : X) :
    (convexMeasureDef_398 γ n - convexMeasureDef_398 γ' n) - (convexMeasureDef_398 γ n' - convexMeasureDef_398 γ' n') ≤ D * dist n n' := by
  refine le_of_tendsto (((h.tendsto_le_lem_4 n).sub (h'.tendsto_le_lem_4 n)).sub
    ((h.tendsto_le_lem_4 n').sub (h'.tendsto_le_lem_4 n'))) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0:ℝ) < t := ht
  have hq := convexMeasureDef_116 n n' (γ t) (γ' t)
  have hm := mul_le_mul_of_nonneg_left (hD t)
    (mul_nonneg zero_le_two (dist_nonneg (x := n) (y := n')))
  have e : ∀ a b d e : ℝ, a / (2 * t) - b / (2 * t) - (d / (2 * t) - e / (2 * t)) =
      (a - b - (d - e)) / (2 * t) := by intros; ring
  simp only [tendstoDef_14]
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith

theorem CoreArithmeticNs1718.abs_le_lem_1880 (h : CoreArithmeticNs1718 γ c) (h' : CoreArithmeticNs1718 γ' c') {D : ℝ}
    (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t) (n n' : X) :
    |(convexMeasureDef_398 γ n - convexMeasureDef_398 γ' n) - (convexMeasureDef_398 γ n' - convexMeasureDef_398 γ' n')| ≤ D * dist n n' := by
  refine abs_sub_le_iff.2 ⟨h.core_arithmetic_le_lem_2568 h' hD n n', ?_⟩
  rw [dist_comm]; exact h.core_arithmetic_le_lem_2568 h' hD n' n

theorem CoreArithmeticNs1718.cont_abs_le_lem_4 (h : CoreArithmeticNs1718 γ c) (n n' : X) : |convexMeasureDef_398 γ n - convexMeasureDef_398 γ n'| ≤ c * dist n n' := by
  have := h.abs_le_lem_1880 (core_arithmetic_eq_zero_lem_640 (γ 0)) (D := c)
    (fun t => (dist_comm _ _).trans_le (h.core_arithmetic_lt_lem_640 t).le) n n'
  simpa [core_arithmetic_eq_zero_lem_78] using this

theorem CoreArithmeticNs1718.convex_measure_eq_of_cont_lem_12 (h : CoreArithmeticNs1718 γ c) : Continuous (convexMeasureDef_398 γ) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨c, h.core_arithmetic_le_lem_2566⟩) fun n n' => by
    rw [Real.dist_eq]; exact h.cont_abs_le_lem_4 n n').continuous

theorem CoreArithmeticNs1718.abs_lt_lem_280 (h : CoreArithmeticNs1718 γ c) (ξ : ℝ≥0) (n : X) :
    convexMeasureDef_398 (fun t => γ (t * ξ)) n = ξ * convexMeasureDef_398 γ n := by
  rcases eq_zero_or_pos ξ with hξ | hξ
  · subst hξ; simp [core_arithmetic_eq_zero_lem_78]
  · apply core_arithmetic_eq_of_tendsto_lem_2
    have h_step_hyp_30254 : (0:ℝ) < ξ := hξ
    refine (((h.tendsto_le_lem_4 n).comp (tendsto_id.atTop_mul_const hξ)).const_mul (ξ:ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (0:ℝ) < t := ht
    simp only [Function.comp, id, tendstoDef_14, zero_mul, NNReal.coe_mul]
    field_simp

end CoreArithmeticNs176
end PlacedTensorLiouville
