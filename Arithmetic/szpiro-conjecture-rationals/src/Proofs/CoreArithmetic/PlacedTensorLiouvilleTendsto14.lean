module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLe

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs176
variable {X : Type*} [MetricSpace X] {γ γ' : ℝ≥0 → X} {c c' : ℝ}

def tendstoDef_14 (γ : ℝ≥0 → X) (n : X) (t : ℝ≥0) : ℝ := (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

theorem core_arithmetic_eq_of_tendsto_lem_2 {n : X} {b : ℝ} (h : Tendsto (tendstoDef_14 γ n) atTop (𝓝 b)) : convexMeasureDef_398 γ n = b := h.limUnder_eq

theorem core_arithmetic_eq_lem_600 {Y : Type*} [MetricSpace Y] {g : X → Y} (hg : Isometry g) (γ : ℝ≥0 → X) (n : X) :
    convexMeasureDef_398 (fun t => g (γ t)) (g n) = convexMeasureDef_398 γ n := by
  simp only [convexMeasureDef_398, hg.dist_eq]

theorem tendsto_abs_eq_zero_lem (a : ℝ) : Tendsto (fun t : ℝ≥0 => a / (2 * (t : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id |>.const_mul_atTop two_pos)

theorem core_arithmetic_eq_zero_lem_830 (γ : ℝ≥0 → X) : convexMeasureDef_398 γ (γ 0) = 0 :=
  core_arithmetic_eq_of_tendsto_lem_2 (tendsto_const_nhds.congr fun t => by rw [tendstoDef_14, sub_self, zero_div])

theorem core_arithmetic_eq_zero_lem_640 (p : X) : CoreArithmeticNs1718 (fun _ => p) 0 := fun _ _ => by rw [dist_self, zero_mul]

theorem core_arithmetic_eq_zero_lem_78 (p n : X) : convexMeasureDef_398 (fun _ => p) n = 0 :=
  core_arithmetic_eq_of_tendsto_lem_2 ((tendsto_abs_eq_zero_lem (-dist n p ^ 2)).congr fun t => by simp [tendstoDef_14])

theorem CoreArithmeticNs1718.core_arithmetic_lt_lem_640 (h : CoreArithmeticNs1718 γ c) (t : ℝ≥0) : dist (γ 0) (γ t) = c * t := by
  rw [h, NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg t.coe_nonneg]

variable [CoreArithmeticNs176 X]

theorem CoreArithmeticNs1718.convex_measure_eq_lem_5074 (h : CoreArithmeticNs1718 γ c) {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) :
    γ s = polynomial_rings_eq_lem_2166 (γ 0) (γ t) (s / t) := by
  have ht' : (0 : ℝ) < t := ht
  have hst' : (s : ℝ) ≤ t := hst
  have cn := convex_measure_le_lem_3406 (γ 0) (γ t) (γ s) (t := s / t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [dist_comm (γ s) (γ 0), h.core_arithmetic_lt_lem_640, h.core_arithmetic_lt_lem_640, h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst')] at cn
  have zero : (1 - (s : ℝ) / t) * (c * s) ^ 2 + s / t * (c * (t - s)) ^ 2 - s / t * (1 - s / t) * (c * t) ^ 2 = 0 := by
    field_simp
    ring
  rw [zero] at cn
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm cn (sq_nonneg _)))

theorem CoreArithmeticNs1718.core_arithmetic_eq_lem_1560 (h : CoreArithmeticNs1718 γ c) (n : X) :
    AntitoneOn (fun t : ℝ≥0 => tendstoDef_14 γ n t + dist n (γ 0) ^ 2 / (2 * t)) (Ioi 0) := by
  intro s hs t ht hst
  have hs' : (0 : ℝ) < s := hs
  have ht' : (0 : ℝ) < t := ht
  have hst' : (s : ℝ) ≤ t := hst
  have cn := convex_measure_le_lem_3406 (γ 0) (γ t) n (t := s / t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [← h.convex_measure_eq_lem_5074 hst ht, h.core_arithmetic_lt_lem_640] at cn
  simp only [tendstoDef_14, h.core_arithmetic_lt_lem_640, ← add_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (t : ℝ) * dist n (γ s) ^ 2 ≤
      (t - s) * dist n (γ 0) ^ 2 + s * dist n (γ t) ^ 2 - s * (t - s) * t * c ^ 2 := by
    refine (mul_le_mul_of_nonneg_left cn ht'.le).trans_eq ?_
    field_simp
  nlinarith

omit [CoreArithmeticNs176 X] in
theorem CoreArithmeticNs1718.core_arithmetic_le_lem_4236 (h : CoreArithmeticNs1718 γ c) (n : X) {t : ℝ≥0} (ht : 0 < t) :
    -(c * dist n (γ 0)) ≤ tendstoDef_14 γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have ht' : (0 : ℝ) < t := ht
  have det_eq_lem_342 := dist_triangle n (γ 0) (γ t)
  rw [h.core_arithmetic_lt_lem_640] at det_eq_lem_342
  have sq := pow_le_pow_left₀ dist_nonneg det_eq_lem_342 2
  rw [tendstoDef_14, h.core_arithmetic_lt_lem_640, ← add_div, le_div_iff₀ (by positivity)]
  nlinarith

theorem CoreArithmeticNs1718.tendsto_le_lem_32 (h : CoreArithmeticNs1718 γ c) (n : X) : Tendsto (tendstoDef_14 γ n) atTop (𝓝 (convexMeasureDef_398 γ n)) ∧
    ∀ t, 0 < t → convexMeasureDef_398 γ n ≤ tendstoDef_14 γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  set g := fun t : ℝ≥0 => tendstoDef_14 γ n t + dist n (γ 0) ^ 2 / (2 * t) with hg
  have anti : Antitone fun t : ℝ≥0 => g (max t 1) := fun s t hst =>
    h.core_arithmetic_eq_lem_1560 n (lt_max_of_lt_right one_pos) (lt_max_of_lt_right one_pos) (max_le_max_right 1 hst)
  have bdd : BddBelow (range fun t : ℝ≥0 => g (max t 1)) :=
    ⟨_, by rintro _ ⟨t, rfl⟩; exact h.core_arithmetic_le_lem_4236 n (lt_max_of_lt_right one_pos)⟩
  have lim : Tendsto g atTop (𝓝 (⨅ t, g (max t 1))) := by
    refine (tendsto_atTop_ciInf anti bdd).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [max_eq_left ht]
  have lim' : Tendsto (tendstoDef_14 γ n) atTop (𝓝 (⨅ t, g (max t 1))) := by
    have := lim.sub (tendsto_abs_eq_zero_lem (dist n (γ 0) ^ 2))
    rw [sub_zero] at this
    exact this.congr fun t => add_sub_cancel_right _ _
  rw [core_arithmetic_eq_of_tendsto_lem_2 lim']
  refine ⟨lim', fun t ht => le_of_tendsto lim ?_⟩
  filter_upwards [eventually_ge_atTop t] with s hs
  exact h.core_arithmetic_eq_lem_1560 n ht (ht.trans_le hs) hs

theorem CoreArithmeticNs1718.tendsto_le_lem_4 (h : CoreArithmeticNs1718 γ c) (n : X) : Tendsto (tendstoDef_14 γ n) atTop (𝓝 (convexMeasureDef_398 γ n)) :=
  (h.tendsto_le_lem_32 n).1

theorem CoreArithmeticNs1718.core_arithmetic_le_lem_2872 (h : CoreArithmeticNs1718 γ c) (n : X) :
    dist n (γ 1) ^ 2 ≤ dist n (γ 0) ^ 2 + c ^ 2 - 2 * convexMeasureDef_398 γ n := by
  have := (h.tendsto_le_lem_32 n).2 1 one_pos
  rw [tendstoDef_14, h.core_arithmetic_lt_lem_640, NNReal.coe_one] at this
  linarith

theorem CoreArithmeticNs1718.core_arithmetic_le_lem_2568 (h : CoreArithmeticNs1718 γ c) (h' : CoreArithmeticNs1718 γ' c') {D : ℝ} (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t)
    (n n' : X) : (convexMeasureDef_398 γ n - convexMeasureDef_398 γ' n) - (convexMeasureDef_398 γ n' - convexMeasureDef_398 γ' n') ≤ D * dist n n' := by
  refine le_of_tendsto (((h.tendsto_le_lem_4 n).sub (h'.tendsto_le_lem_4 n)).sub
    ((h.tendsto_le_lem_4 n').sub (h'.tendsto_le_lem_4 n'))) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℝ) < t := ht
  have q := convexMeasureDef_116 n n' (γ t) (γ' t)
  have := mul_le_mul_of_nonneg_left (hD t) (dist_nonneg (x := n) (y := n'))
  simp only [tendstoDef_14, ← sub_div]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem CoreArithmeticNs1718.abs_le_lem_1880 (h : CoreArithmeticNs1718 γ c) (h' : CoreArithmeticNs1718 γ' c') {D : ℝ} (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t)
    (n n' : X) : |(convexMeasureDef_398 γ n - convexMeasureDef_398 γ' n) - (convexMeasureDef_398 γ n' - convexMeasureDef_398 γ' n')| ≤ D * dist n n' := by
  have h₁ := h.core_arithmetic_le_lem_2568 h' hD n n'
  have h₂ := h.core_arithmetic_le_lem_2568 h' hD n' n
  rw [dist_comm n' n] at h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem CoreArithmeticNs1718.cont_abs_le_lem_4 (h : CoreArithmeticNs1718 γ c) (n n' : X) : |convexMeasureDef_398 γ n - convexMeasureDef_398 γ n'| ≤ c * dist n n' := by
  simpa only [core_arithmetic_eq_zero_lem_78, sub_zero] using h.abs_le_lem_1880 (core_arithmetic_eq_zero_lem_640 (γ 0))
    (fun t => by rw [dist_comm, h.core_arithmetic_lt_lem_640]) n n'

theorem CoreArithmeticNs1718.convex_measure_eq_of_cont_lem_12 (h : CoreArithmeticNs1718 γ c) : Continuous (convexMeasureDef_398 γ) :=
  (LipschitzWith.of_dist_le' (K := c) fun n n' => h.cont_abs_le_lem_4 n n').continuous

theorem CoreArithmeticNs1718.abs_lt_lem_280 (h : CoreArithmeticNs1718 γ c) (ξ : ℝ≥0) (n : X) : convexMeasureDef_398 (fun t => γ (t * ξ)) n = ξ * convexMeasureDef_398 γ n := by
  rcases eq_zero_or_pos ξ with rfl | hξ
  · simp only [mul_zero, core_arithmetic_eq_zero_lem_78, NNReal.coe_zero, zero_mul]
  have h_step_hyp_30254 : (0 : ℝ) < ξ := hξ
  have lim : Tendsto (fun t : ℝ≥0 => t * ξ) atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    simpa using (NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const h_step_hyp_30254
  refine core_arithmetic_eq_of_tendsto_lem_2 ((((h.tendsto_le_lem_4 n).comp lim).const_mul (ξ : ℝ)).congr fun t => ?_)
  simp only [tendstoDef_14, Function.comp, zero_mul, NNReal.coe_mul]
  rcases eq_or_lt_of_le t.coe_nonneg with e | e
  · simp [← e]
  · field_simp

end CoreArithmeticNs176
end PlacedTensorLiouville
