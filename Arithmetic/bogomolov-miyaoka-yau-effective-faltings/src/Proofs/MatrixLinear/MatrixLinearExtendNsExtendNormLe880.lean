import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Proofs.SchemesCurves.AbelianVarietyPointsSchemesCurvesPoints

namespace ExplicitBounds.AbelianVariety.MatrixLinearExtendNs

open Filter Topology Metric Asymptotics
variable {V : Type} [NormedAddCommGroup V]
section Extend
variable [NormedSpace ℝ V]

theorem norm_le_lem_880 {δ : ℝ} (hδ : 0 < δ) (R : ℝ) : ∃ N : ℕ, N ≠ 0 ∧
    ∀ v : V, ‖v‖ ≤ R → ‖(N : ℝ)⁻¹ • v‖ < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (R / δ) 0)
  rw [max_lt_iff] at hN
  refine ⟨N, by exact_mod_cast hN.2.ne', fun v core_arithmetic_eq_lem_15176 => ?_⟩
  rw [norm_smul, norm_inv, Real.norm_natCast, inv_mul_lt_iff₀ hN.2]
  exact core_arithmetic_eq_lem_15176.trans_lt ((div_lt_iff₀ hδ).1 hN.1)

theorem matrix_linear_eventually_lem_56 {N : ℕ} (hN : N ≠ 0) (v : V) : N • (N : ℝ)⁻¹ • v = v := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by exact_mod_cast hN)]

theorem matrix_linear_eq_lem_6764 {A : Type} [AddCommGroup A] {E : V → A}
    (h : ∀ᶠ z : V × V in 𝓝 0, E (z.1 + z.2) = E z.1 + E z.2) : ∃ F : V →+ A, F =ᶠ[𝓝 0] E := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h
  replace h : ∀ v w, ‖v‖ < δ → ‖w‖ < δ → E (v + w) = E v + E w := fun v w core_arithmetic_eq_lem_15176 hw =>
    h (y := (v, w)) (by simpa [Prod.norm_def] using ⟨core_arithmetic_eq_lem_15176, hw⟩)
  have h0 : E 0 = 0 := by simpa using h 0 0 (by simpa) (by simpa)
  have h1 : ∀ (n : ℕ) (v : V), n * ‖v‖ < δ → E (n • v) = n • E v := by
    intro n v
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      intro hn
      have h2 := norm_nonneg v
      have h3 : (0 : ℝ) ≤ n * ‖v‖ := by positivity
      push_cast at hn
      rw [succ_nsmul, succ_nsmul, h _ _ (norm_nsmul_le.trans_lt (by linarith)) (by linarith),
        ih (by linarith)]
  have h2 : ∀ (N M : ℕ) (v : V), M ≠ 0 → ‖(N : ℝ)⁻¹ • v‖ < δ →
      N • E ((N : ℝ)⁻¹ • v) = (N * M) • E ((M : ℝ)⁻¹ • (N : ℝ)⁻¹ • v) := fun N M v hM core_arithmetic_eq_lem_15176 => by
    rw [mul_smul, ← h1 M, matrix_linear_eventually_lem_56 hM]
    rwa [norm_smul, norm_inv, Real.norm_natCast, mul_inv_cancel_left₀ (by exact_mod_cast hM)]
  have h3 : ∀ (N M : ℕ) (v : V), N ≠ 0 → M ≠ 0 → ‖(N : ℝ)⁻¹ • v‖ < δ → ‖(M : ℝ)⁻¹ • v‖ < δ →
      N • E ((N : ℝ)⁻¹ • v) = M • E ((M : ℝ)⁻¹ • v) := fun N M v hN hM core_arithmetic_eq_lem_15176 hv' => by
    rw [h2 N M v hM core_arithmetic_eq_lem_15176, h2 M N v hN hv', mul_comm, smul_comm (M : ℝ)⁻¹]
  choose N h4 h5 using fun R => norm_le_lem_880 (V := V) hδ R
  refine ⟨AddMonoidHom.mk' (fun v => N ‖v‖ • E ((N ‖v‖ : ℝ)⁻¹ • v)) fun v w => ?_, ?_⟩
  · have e1 := h5 (‖v‖ + ‖w‖) v (le_add_of_nonneg_right (norm_nonneg _))
    have e2 := h5 (‖v‖ + ‖w‖) w (le_add_of_nonneg_left (norm_nonneg _))
    rw [h3 _ _ _ (h4 _) (h4 _) (h5 _ _ le_rfl) (h5 _ _ (norm_add_le v w)),
      h3 _ _ _ (h4 _) (h4 _) (h5 _ _ le_rfl) e1, h3 _ _ _ (h4 _) (h4 _) (h5 _ _ le_rfl) e2,
      smul_add, h _ _ e1 e2, smul_add]
  · filter_upwards [ball_mem_nhds (0 : V) hδ] with v core_arithmetic_eq_lem_15176
    simpa using h3 _ 1 v (h4 _) one_ne_zero (h5 _ _ le_rfl) (by simpa using core_arithmetic_eq_lem_15176)

theorem matrix_linear_prop_of_norm_lem_6 {f : V → V} {φ : V →L[ℝ] V} {C r : ℝ} (hr : 0 < r) (hC : 0 < C)
    (h : ∀ ρ < r, ∀ p q, ‖p‖ ≤ ρ → ‖q‖ ≤ ρ → ‖f p - f q - φ (p - q)‖ ≤ C * ρ * ‖p - q‖) :
    HasStrictFDerivAt f φ 0 := by
  refine .of_isLittleO (isLittleO_iff.2 fun ε hε => ?_)
  filter_upwards [ball_mem_nhds (0 : V × V) (lt_min hr (div_pos hε hC))] with z hz
  rw [mem_ball_zero_iff, lt_min_iff] at hz
  refine (h _ hz.1 _ _ (norm_fst_le z) (norm_snd_le z)).trans ?_
  gcongr
  exact ((lt_div_iff₀' hC).1 hz.2).le

end Extend

variable [NormedSpace ℂ V] [CompleteSpace V] {m : V × V → V}

theorem norm_le_lem_618 (hm : AnalyticAt ℂ m 0) (h1 : ∀ᶠ x in 𝓝 0, m (x, 0) = x)
    (h2 : ∀ᶠ y in 𝓝 0, m (0, y) = y) : ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ C * r ≤ 1 / 2 ∧
      ∀ ρ < r, ∀ z z' : V × V, ‖z‖ ≤ ρ → ‖z'‖ ≤ ρ →
        ‖m z - m z' - (z.1 + z.2 - (z'.1 + z'.2))‖ ≤ C * ρ * ‖z - z'‖ := by
  have hd := hm.differentiableAt.hasFDerivAt
  have e1 : ∀ x, fderiv ℂ m 0 (x, 0) = x := fun x => DFunLike.congr_fun
    ((HasFDerivAt.comp (0 : V) (f := ContinuousLinearMap.inl ℂ V V) hd
      (ContinuousLinearMap.inl ℂ V V).hasFDerivAt).unique
      ((hasFDerivAt_id 0).congr_of_eventuallyEq h1)) x
  have e2 : ∀ x, fderiv ℂ m 0 (0, x) = x := fun x => DFunLike.congr_fun
    ((HasFDerivAt.comp (0 : V) (f := ContinuousLinearMap.inr ℂ V V) hd
      (ContinuousLinearMap.inr ℂ V V).hasFDerivAt).unique
      ((hasFDerivAt_id 0).congr_of_eventuallyEq h2)) x
  have matrix_linear_eq_lem_9940 : ∀ z : V × V, fderiv ℂ m 0 z = z.1 + z.2 := fun z => by
    rw [← e1 z.1, ← e2 z.2, ← map_add]
    simp
  obtain ⟨C, hC, h3⟩ := hm.fderiv.differentiableAt.isBigO_sub.exists_pos
  obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff.1 (h3.bound.and hm.eventually_analyticAt)
  refine ⟨C, min r (1 / 2 / C), hC, lt_min hr (by positivity),
    (le_div_iff₀' hC).1 (min_le_right _ _), fun ρ hρ z z' hz hz' => ?_⟩
  have h5 : ∀ x ∈ closedBall (0 : V × V) ρ, dist x 0 < r := fun x hx =>
    (mem_closedBall.1 hx).trans_lt (hρ.trans_le (min_le_left _ _))
  have := (convex_closedBall (0 : V × V) ρ).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℂ)
    (φ := fderiv ℂ m 0) (C := C * ρ) (fun x hx => (h4 (h5 x hx)).2.differentiableAt)
    (fun x hx => (h4 (h5 x hx)).1.trans (by
      gcongr
      simpa using hx)) (mem_closedBall_zero_iff.2 hz') (mem_closedBall_zero_iff.2 hz)
  rwa [map_sub, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_9940] at this

theorem matrix_linear_eq_of_cont_lem_8 (hm : AnalyticAt ℂ m 0) (h1 : ∀ᶠ x in 𝓝 0, m (x, 0) = x)
    (h2 : ∀ᶠ y in 𝓝 0, m (0, y) = y)
    (h3 : ∀ᶠ z : V × V in 𝓝 0, m (m z, m z) = m (m (z.1, z.1), m (z.2, z.2))) :
    ∃ l : V → V, l 0 = 0 ∧ HasStrictFDerivAt l (ContinuousLinearMap.id ℝ V) 0 ∧
      ∀ᶠ z : V × V in 𝓝 0, l (m z) = l z.1 + l z.2 := by
  obtain ⟨C, r, hC, hr, h_mem_hyp_258, hb⟩ := norm_le_lem_618 hm h1 h2
  have m0 : m 0 = 0 := h1.self_of_nhds
  have hs : ∀ ρ < r, ∀ p q, ‖p‖ ≤ ρ → ‖q‖ ≤ ρ →
      ‖m (p, p) - m (q, q) - (p - q + (p - q))‖ ≤ C * ρ * ‖p - q‖ := fun ρ hρ p q hp hq => by
    have := hb ρ hρ (p, p) (q, q) (by simpa) (by simpa)
    rw [add_sub_add_comm] at this
    simpa using this
  have hi : ∀ p q, ‖p‖ < r → ‖q‖ < r → ‖p - q‖ ≤ 2 / 3 * ‖m (p, p) - m (q, q)‖ :=
    fun p q hp hq => by
      have e1 := hs _ (max_lt hp hq) p q (le_max_left _ _) (le_max_right _ _)
      have e2 := norm_sub_norm_le (p - q + (p - q)) (m (p, p) - m (q, q))
      rw [norm_sub_rev (p - q + _), ← two_smul ℝ (p - q), norm_smul, Real.norm_two, two_smul] at e2
      have matrix_linear_eq_lem_9940 : C * max ‖p‖ ‖q‖ * ‖p - q‖ ≤ 1 / 2 * ‖p - q‖ := by
        gcongr
        exact (mul_le_mul_of_nonneg_left (max_lt hp hq).le hC.le).trans h_mem_hyp_258
      linarith
  have h4 := (matrix_linear_prop_of_norm_lem_6 (f := fun p => m (p, p))
    (φ := ContinuousLinearMap.id ℝ V + ContinuousLinearMap.id ℝ V) hr hC hs).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.2 fun y => ⟨(1 / 2 : ℝ) • y, by simp [← add_smul]; norm_num⟩)
  have h5 : ∀ᶠ y in 𝓝 (0 : V), ∃ p, ‖p‖ < r ∧ m (p, p) = y := by
    have := image_mem_map (m := fun p => m (p, p)) (ball_mem_nhds (0 : V) hr)
    rw [h4, show m (0, 0) = 0 from m0] at this
    filter_upwards [this] with y ⟨p, e1, e2⟩ using ⟨p, mem_ball_zero_iff.1 e1, e2⟩
  obtain ⟨r₁, hr₁, hr₂, core_arithmetic_eq_lem_23628, h3⟩ : ∃ r₁, 0 < r₁ ∧ r₁ ≤ r ∧
      (∀ y : V, ‖y‖ < r₁ → ∃ p, ‖p‖ < r ∧ m (p, p) = y) ∧
      ∀ z : V × V, ‖z‖ < r₁ → m (m z, m z) = m (m (z.1, z.1), m (z.2, z.2)) := by
    obtain ⟨a, a1, a2⟩ := Metric.eventually_nhds_iff.1 h5
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := Metric.eventually_nhds_iff.1 h3
    simp only [dist_zero_right] at a2 polynomial_rings_eq_lem_4406
    exact ⟨min (min a b) r, by positivity, min_le_right _ _,
      fun y hy => a2 (lt_min_iff.1 (lt_min_iff.1 hy).1).1,
      fun y hy => polynomial_rings_eq_lem_4406 (lt_min_iff.1 (lt_min_iff.1 hy).1).2⟩
  choose! h h7 h_dvd_hyp_98 using core_arithmetic_eq_lem_23628
  have h_eq_hyp_32 : ∀ x y, ‖x‖ < r₁ → ‖y‖ < r₁ → ‖h x - h y‖ ≤ 2 / 3 * ‖x - y‖ := fun x y hx hy => by
    simpa only [h_dvd_hyp_98 x hx, h_dvd_hyp_98 y hy] using hi _ _ (h7 x hx) (h7 y hy)
  have h_step_hyp_48100 : ∀ x, ‖x‖ < r₁ → ‖h x‖ ≤ 2 / 3 * ‖x‖ := fun x hx => by
    simpa [h_dvd_hyp_98 x hx, show m (0, 0) = 0 from m0] using hi _ 0 (h7 x hx) (by simpa)
  have witt_subspace_eq_lem_336 : ∀ k : ℕ, (2 / 3 : ℝ) ^ k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have h_step_hyp_13094 : ∀ k x, ‖x‖ < r₁ → ‖h^[k] x‖ ≤ (2 / 3) ^ k * ‖x‖ := fun k x hx => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (h_step_hyp_48100 _ (ih.trans_lt ((mul_le_of_le_one_left (norm_nonneg _) (witt_subspace_eq_lem_336 k)).trans_lt hx))).trans
        (by gcongr)
  have h12 : ∀ k x, ‖x‖ < r₁ → ‖h^[k] x‖ ≤ ‖x‖ := fun k x hx =>
    (h_step_hyp_13094 k x hx).trans (mul_le_of_le_one_left (norm_nonneg _) (witt_subspace_eq_lem_336 k))
  have h13 : ∀ k x y, ‖x‖ < r₁ → ‖y‖ < r₁ → ‖h^[k] x - h^[k] y‖ ≤ (2 / 3) ^ k * ‖x - y‖ :=
    fun k x y hx hy => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
        exact (h_eq_hyp_32 _ _ ((h12 k x hx).trans_lt hx) ((h12 k y hy).trans_lt hy)).trans (by gcongr)
  let a : ℕ → V → V := fun k x => (2 : ℝ) ^ k • h^[k] x
  have core_arithmetic_exists_lem_182 : ∀ (k : ℕ) (ρ t : ℝ), 2 ^ k * (C * ((2 / 3) ^ k * ρ) * ((2 / 3) ^ k * t)) =
      C * ρ * t * (8 / 9) ^ k := fun k ρ t => by
    rw [show (8 / 9 : ℝ) = 2 * (2 / 3) * (2 / 3) by norm_num, mul_pow, mul_pow]
    ring
  have h_step_hyp_27294 : ∀ ρ < r₁, ∀ k x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ →
      ‖a (k + 1) x - a k x - (a (k + 1) y - a k y)‖ ≤ C * ρ * ‖x - y‖ * (8 / 9) ^ k := by
    intro ρ hρ k x y hx hy
    have e0 : 0 ≤ ρ := (norm_nonneg _).trans hx
    have e1 : ∀ x, ‖x‖ ≤ ρ → ‖h^[k + 1] x‖ ≤ (2 / 3) ^ k * ρ := fun x hx =>
      (h_step_hyp_13094 _ x (hx.trans_lt hρ)).trans (mul_le_mul
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) k.le_succ) hx (norm_nonneg _)
        (by positivity))
    have e2 := hs _ ((mul_le_of_le_one_left e0 (witt_subspace_eq_lem_336 k)).trans_lt (hρ.trans_le hr₂)) _ _
      (e1 x hx) (e1 y hy)
    have matrix_linear_eq_lem_9940 : ∀ x, ‖x‖ ≤ ρ → m (h^[k + 1] x, h^[k + 1] x) = h^[k] x := fun x hx => by
      rw [Function.iterate_succ_apply']
      exact h_dvd_hyp_98 _ ((h12 k x (hx.trans_lt hρ)).trans_lt (hx.trans_lt hρ))
    have matrix_linear_eq_lem_662 : ‖h^[k + 1] x - h^[k + 1] y‖ ≤ (2 / 3) ^ k * ‖x - y‖ :=
      (h13 _ x y (hx.trans_lt hρ) (hy.trans_lt hρ)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) k.le_succ) (norm_nonneg _))
    rw [matrix_linear_eq_lem_9940 x hx, matrix_linear_eq_lem_9940 y hy, norm_sub_rev] at e2
    rw [← core_arithmetic_exists_lem_182, show a (k + 1) x - a k x - (a (k + 1) y - a k y) = (2 : ℝ) ^ k •
      (h^[k + 1] x - h^[k + 1] y + (h^[k + 1] x - h^[k + 1] y) - (h^[k] x - h^[k] y)) by
        simp only [a, pow_succ]
        module, norm_smul, norm_pow, Real.norm_two]
    gcongr
    exact e2.trans (by gcongr)
  have a0 : ∀ k, a k 0 = 0 := fun k => by
    have := h12 k 0 (by simpa)
    simpa [a] using this
  have polynomial_rings_eq_lem_2166 := hasSum_geometric_of_lt_one (r := 8 / 9) (by norm_num) (by norm_num)
  have h_norm_lt_hyp_10 : ∀ x, ‖x‖ < r₁ → Summable fun k => a (k + 1) x - a k x := fun x hx =>
    .of_norm_bounded (polynomial_rings_eq_lem_2166.summable.mul_left (C * ‖x‖ * ‖x - 0‖)) fun k => by
      simpa only [a0, sub_zero] using h_step_hyp_27294 _ hx k x 0 le_rfl (by simp)
  have h_norm_lt_hyp_22 : ∀ x, ‖x‖ < r₁ →
      Tendsto (a · x) atTop (𝓝 (x + ∑' k, (a (k + 1) x - a k x))) := fun x hx => by
    refine ((h_norm_lt_hyp_10 x hx).hasSum.tendsto_sum_nat.const_add x).congr fun n => ?_
    rw [Finset.sum_range_sub (a · x)]
    simp [a]
  refine ⟨fun x => x + ∑' k, (a (k + 1) x - a k x), by simp [a0],
    matrix_linear_prop_of_norm_lem_6 (C := 9 * C) hr₁ (by positivity) fun ρ hρ x y hx hy => ?_, ?_⟩
  · rw [add_sub_add_comm, ContinuousLinearMap.id_apply, add_sub_cancel_left,
      ← (h_norm_lt_hyp_10 x (hx.trans_lt hρ)).tsum_sub (h_norm_lt_hyp_10 y (hy.trans_lt hρ))]
    refine (tsum_of_norm_bounded (polynomial_rings_eq_lem_2166.mul_left (C * ρ * ‖x - y‖))
      fun k => h_step_hyp_27294 ρ hρ k x y hx hy).trans (le_of_eq (by ring))
  · filter_upwards [ball_mem_nhds (0 : V × V) (div_pos hr₁ three_pos)] with z hz
    rw [mem_ball_zero_iff] at hz
    have e0 := norm_nonneg z
    have e1 : ∀ w : V × V, ‖w‖ < r → ‖m w - (w.1 + w.2)‖ ≤ C * ‖w‖ * ‖w‖ := fun w hw => by
      simpa [m0] using hb _ hw w 0 le_rfl (by simp)
    have e2 : ∀ w : V × V, ‖w‖ ≤ ‖z‖ → ‖m w‖ < r₁ := fun w hw => by
      have mvpoly_poly_eq_lem_1986 := e1 w (by linarith)
      have polynomial_rings_eq_lem_4406 := norm_sub_norm_le (m w) (w.1 + w.2)
      have polynomial_rings_eq_lem_3516 := norm_add_le w.1 w.2
      have polynomial_rings_exists_lem_690 := norm_fst_le w
      have core_arithmetic_le_lem_4402 := norm_snd_le w
      have val_fld_2500 : C * ‖w‖ * ‖w‖ ≤ 1 / 2 * ‖w‖ := by
        gcongr
        exact (mul_le_mul_of_nonneg_left (by linarith) hC.le).trans h_mem_hyp_258
      linarith
    have matrix_linear_mem_lem_1776 : ‖z.1‖ < r₁ := (norm_fst_le z).trans_lt (by linarith)
    have matrix_linear_ne_zero_lem_38 : ‖z.2‖ < r₁ := (norm_snd_le z).trans_lt (by linarith)
    have matrix_linear_eq_lem_9940 : ∀ k, ‖(h^[k] z.1, h^[k] z.2)‖ ≤ (2 / 3) ^ k * ‖z‖ := fun k => max_le
      ((h_step_hyp_13094 k _ matrix_linear_mem_lem_1776).trans (by gcongr; exact norm_fst_le z))
      ((h_step_hyp_13094 k _ matrix_linear_ne_zero_lem_38).trans (by gcongr; exact norm_snd_le z))
    have matrix_linear_eq_lem_662 : ∀ k, ‖(h^[k] z.1, h^[k] z.2)‖ ≤ ‖z‖ := fun k =>
      (matrix_linear_eq_lem_9940 k).trans (mul_le_of_le_one_left e0 (witt_subspace_eq_lem_336 k))
    have matrix_linear_eq_lem_8308 : ∀ k, h^[k] (m z) = m (h^[k] z.1, h^[k] z.2) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        have mvpoly_poly_eq_lem_1986 := hi _ _ (h7 _ (e2 _ (matrix_linear_eq_lem_662 k))) ((e2 _ (matrix_linear_eq_lem_662 (k + 1))).trans_le hr₂)
        rw [h_dvd_hyp_98 _ (e2 _ (matrix_linear_eq_lem_662 k)), h3 _ ((matrix_linear_eq_lem_662 (k + 1)).trans_lt (by linarith))] at mvpoly_poly_eq_lem_1986
        simp only [Function.iterate_succ_apply', h_dvd_hyp_98 _ ((h12 k _ matrix_linear_mem_lem_1776).trans_lt matrix_linear_mem_lem_1776),
          h_dvd_hyp_98 _ ((h12 k _ matrix_linear_ne_zero_lem_38).trans_lt matrix_linear_ne_zero_lem_38), sub_self, norm_zero, mul_zero, norm_le_zero_iff,
          sub_eq_zero] at mvpoly_poly_eq_lem_1986 ⊢
        rw [ih, mvpoly_poly_eq_lem_1986]
    refine sub_eq_zero.1 (tendsto_nhds_unique ((h_norm_lt_hyp_22 _ (e2 z le_rfl)).sub
      ((h_norm_lt_hyp_22 _ matrix_linear_mem_lem_1776).add (h_norm_lt_hyp_22 _ matrix_linear_ne_zero_lem_38))) (squeeze_zero_norm (a := fun k => C * ‖z‖ * ‖z‖ * (8 / 9) ^ k)
        (fun k => ?_) (by simpa using polynomial_rings_eq_lem_2166.summable.tendsto_atTop_zero.const_mul (C * ‖z‖ * ‖z‖))))
    simp only [a]
    rw [← core_arithmetic_exists_lem_182, matrix_linear_eq_lem_8308, ← smul_add, ← smul_sub, norm_smul, norm_pow, Real.norm_two]
    gcongr
    have := matrix_linear_eq_lem_9940 k
    exact (e1 _ ((matrix_linear_eq_lem_662 k).trans_lt (by linarith))).trans (by gcongr)

end ExplicitBounds.AbelianVariety.MatrixLinearExtendNs

namespace ExplicitBounds.AbelianVariety.MatrixLinearExtendNs

open Filter Topology Metric
variable {V : Type} [NormedAddCommGroup V]

theorem matrix_linear_eq_lem_11404 [NormedSpace ℝ V] {A : Type} [AddCommGroup A]
    {F F' : V →+ A}
    (h : ∀ᶠ v in 𝓝 0, F v = F' v) (v : V) : F v = F' v := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h
  obtain ⟨N, h1, h2⟩ := norm_le_lem_880 (V := V) hδ ‖v‖
  rw [← matrix_linear_eventually_lem_56 h1 v, map_nsmul, map_nsmul, h (by simpa using h2 v le_rfl)]

theorem submodule_eq_of_norm_lem_2 [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S : Set V}
    {R : ℝ}
    (h : ∀ v, ∃ k ∈ S, ‖v - k‖ ≤ R) : Submodule.span ℝ S = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  rw [← SetLike.mem_coe, ← (Submodule.span ℝ S).closed_of_finiteDimensional.closure_eq,
    Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, h1, h2⟩ := norm_le_lem_880 (V := V) hε R
  obtain ⟨k, h3, h4⟩ := h ((N : ℝ) • v)
  refine ⟨(N : ℝ)⁻¹ • k, Submodule.smul_mem _ _ (Submodule.subset_span h3), ?_⟩
  have := h2 _ h4
  rwa [smul_sub, inv_smul_smul₀ (by exact_mod_cast h1), ← dist_eq_norm] at this

end ExplicitBounds.AbelianVariety.MatrixLinearExtendNs
