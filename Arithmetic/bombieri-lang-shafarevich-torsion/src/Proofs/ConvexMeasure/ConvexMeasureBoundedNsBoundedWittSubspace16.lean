import Mathlib

open MeasureTheory Metric Set MvPolynomial Filter Topology
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.TensorLiouvilleNs64.ConvexMeasureBoundedNs

variable {d : ℕ}

private def wittSubspaceDef_16 (i : Fin d) : C(EuclideanSpace ℝ (Fin d), ℝ) :=
  ⟨fun x => x i, by fun_prop⟩

private theorem convex_measure_eq_of_mvpoly_poly_lem_4 (P : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    aeval wittSubspaceDef_16 P x = eval (fun i => x i) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, wittSubspaceDef_16]

private theorem convex_measure_prop_lem_1614 :
    (aeval (R := ℝ) (wittSubspaceDef_16 (d := d))).range.SeparatesPoints := by
  intro x y hxy
  have : ∃ i, x i ≠ y i := by
    by_contra h
    push Not at h
    exact hxy (by ext i; exact h i)
  obtain ⟨i, hi⟩ := this
  exact ⟨_, ⟨wittSubspaceDef_16 i, ⟨X i, by simp⟩, rfl⟩, by simpa [wittSubspaceDef_16] using hi⟩

private theorem mvpoly_poly_euclid_lt_lem (f : C(EuclideanSpace ℝ (Fin d), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin d) ℝ, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      |eval (fun i => x i) P - f x| < ε := by
  obtain ⟨g, ⟨P, rfl⟩, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    convex_measure_prop_lem_1614 f (isCompact_closedBall 0 1) hε
  exact ⟨P, fun x hx => by simpa [convex_measure_eq_of_mvpoly_poly_lem_4, Real.norm_eq_abs] using hg x hx⟩

private noncomputable def euclidDef_6 (w : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⨆ y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, (w y - k * dist x y)

section Bounded

variable {w : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hM : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, w y ≤ M)
  {k : ℝ} (hk : 0 ≤ k)
include hM hk

private theorem euclid_eq_lem (x : EuclideanSpace ℝ (Fin d)) :
    BddAbove (range fun y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 => w y - k * dist x y) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨y, rfl⟩
  have := hM y y.2
  nlinarith [dist_nonneg (x := x) (y := (y : EuclideanSpace ℝ (Fin d)))]

private theorem convex_measure_le_of_euclid_lem_2 {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBall 0 1) :
    w x ≤ euclidDef_6 w k x := by
  have := le_ciSup (euclid_eq_lem hM hk x) ⟨x, hx⟩
  simpa [euclidDef_6] using this

private theorem convex_measure_le_of_euclid_lem (x : EuclideanSpace ℝ (Fin d)) : euclidDef_6 w k x ≤ M :=
  ciSup_le fun y => by
    have := hM y y.2
    nlinarith [dist_nonneg (x := x) (y := (y : EuclideanSpace ℝ (Fin d)))]

private theorem convex_measure_prop_lem_1402 :
    LipschitzWith k.toNNReal (euclidDef_6 w k) := by
  refine LipschitzWith.of_le_add_mul' k fun x x' => ?_
  unfold euclidDef_6
  refine ciSup_le fun y => ?_
  have h1 := le_ciSup (euclid_eq_lem hM hk x') y
  have h2 := mul_le_mul_of_nonneg_left (dist_triangle x' x (y : EuclideanSpace ℝ (Fin d))) hk
  rw [dist_comm x' x] at h2
  linarith

end Bounded

theorem euclid_integral_le_of_mvpoly_poly_lem (w : EuclideanSpace ℝ (Fin d) → ℝ) {b c : ℝ}
    (hw : UpperSemicontinuousOn w (closedBall 0 1)) (hb : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, b ≤ w y)
    (hP : ∀ P : MvPolynomial (Fin d) ℝ, (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, w y ≤ eval (fun i => y i) P) →
      c ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 1, eval (fun i => y i) P) :
    c ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 1, w y := by
  obtain ⟨M, hM⟩ := hw.bddAbove_of_isCompact (isCompact_closedBall 0 1)
  have hM' : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, w y ≤ M := fun y hy => hM ⟨y, hy, rfl⟩
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k => by positivity
  have hP' : ∀ k : ℕ, ∃ P : MvPolynomial (Fin d) ℝ, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      |eval (fun i => x i) P - (euclidDef_6 w k x + 1 / (k + 1))| < 1 / (k + 1) := fun k =>
    mvpoly_poly_euclid_lt_lem ⟨fun x => euclidDef_6 w k x + 1 / (k + 1),
      ((convex_measure_prop_lem_1402 hM' k.cast_nonneg).continuous.add continuous_const)⟩ (hpos k)
  choose P h_mem_hyp_1110 using hP'
  have h_step_hyp_28640 : ∀ k, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, w x ≤ eval (fun i => x i) (P k) := by
    intro k x hx
    have h1 := convex_measure_le_of_euclid_lem_2 hM' k.cast_nonneg hx
    have h2 := (abs_lt.1 (h_mem_hyp_1110 k x hx)).1
    linarith
  have hbelow : ∀ k, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      eval (fun i => x i) (P k) ≤ euclidDef_6 w k x + 2 / (k + 1) := by
    intro k x hx
    have h2 := (abs_lt.1 (h_mem_hyp_1110 k x hx)).2
    have : (2 : ℝ) / (k + 1) = 1 / (k + 1) + 1 / (k + 1) := by ring
    linarith
  have hlim : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      Tendsto (fun k => eval (fun i => x i) (P k)) atTop (𝓝 (w x)) := by
    intro x hx
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun k => lt_of_lt_of_le ha (h_step_hyp_28640 k x hx),
      fun a ha => ?_⟩
    set ε := (a - w x) / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    obtain ⟨δ, hδ, h_step_hyp_16040⟩ := Metric.mem_nhdsWithin_iff.1 (hw x hx (w x + ε) (by linarith))
    obtain ⟨N, hN⟩ := exists_nat_gt (max ((M - w x) / δ) (2 / ε))
    filter_upwards [eventually_ge_atTop N] with k hk
    have h_le_hyp_13218 : (N : ℝ) ≤ k := by exact_mod_cast hk
    have schemes_curves_mem_lem_272 : (M - w x) / δ < k := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN) h_le_hyp_13218
    have core_arithmetic_eq_lem_1694 : 2 / ε < k := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN) h_le_hyp_13218
    have hsup : euclidDef_6 w k x ≤ w x + ε := by
      refine ciSup_le fun y => ?_
      by_cases hy : dist (y : EuclideanSpace ℝ (Fin d)) x < δ
      · have : w y < w x + ε := h_step_hyp_16040 ⟨mem_ball.2 hy, y.2⟩
        have : 0 ≤ (k : ℝ) * dist x y := by positivity
        linarith
      · push Not at hy
        have h_step_hyp_61512 := hM' y y.2
        have h3 : M - w x < k * δ := by rwa [div_lt_iff₀ hδ] at schemes_curves_mem_lem_272
        rw [dist_comm] at hy
        have : (k : ℝ) * δ ≤ k * dist x y := mul_le_mul_of_nonneg_left hy k.cast_nonneg
        linarith
    have h2 : 2 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε0] at core_arithmetic_eq_lem_1694
      linarith
    have := hbelow k x hx
    linarith
  set C := |b| + |M| + 2 with hC
  have hbound : ∀ k, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, |eval (fun i => x i) (P k)| ≤ C := by
    intro k x hx
    have h1 := h_step_hyp_28640 k x hx
    have h2 := hbelow k x hx
    have h3 := convex_measure_le_of_euclid_lem hM' (k := (k : ℝ)) k.cast_nonneg x
    have h4 := hb x hx
    have h5 : 2 / ((k : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    rw [abs_le]; constructor <;> [nlinarith [neg_abs_le b, le_abs_self M, abs_nonneg M];
      nlinarith [le_abs_self M, abs_nonneg b]]
  have hcont : ∀ k, Continuous fun x : EuclideanSpace ℝ (Fin d) => eval (fun i => x i) (P k) := by
    intro k
    have : (fun x : EuclideanSpace ℝ (Fin d) => eval (fun i => x i) (P k)) = fun x => aeval wittSubspaceDef_16 (P k) x := by
      ext x; rw [convex_measure_eq_of_mvpoly_poly_lem_4]
    rw [this]; exact (aeval wittSubspaceDef_16 (P k)).continuous
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
    ⟨by simpa using measure_ball_lt_top⟩
  have hae : ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1)),
      Tendsto (fun k => eval (fun i => x i) (P k)) atTop (𝓝 (w x)) :=
    ae_restrict_of_forall_mem measurableSet_ball fun x hx => hlim x (ball_subset_closedBall hx)
  have hconv := tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun k => (hcont k).aestronglyMeasurable) (integrable_const C)
    (fun k => ae_restrict_of_forall_mem measurableSet_ball fun x hx => by
      simpa [Real.norm_eq_abs] using hbound k x (ball_subset_closedBall hx)) hae
  exact ge_of_tendsto' hconv fun k => hP (P k) (h_step_hyp_28640 k)

end Arithmetic2.Hyperbolic.TensorLiouvilleNs64.ConvexMeasureBoundedNs
