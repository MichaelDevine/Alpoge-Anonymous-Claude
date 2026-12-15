module

public import Proofs.CoreArithmetic.CoreArithmeticNs1982IntegrableIntegralEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ArtinDedekindLSeries.Local2.CoreArithmeticNs1982
open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs176

variable {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X] [Nonempty X] {ι : Type*}

omit [Nonempty X] in
theorem core_arithmetic_prop_lem_992 (x : X) {r : ℝ} (hr : 0 ≤ r) : ConvexMeasureNs650 (Metric.closedBall x r) where
  closed := Metric.isClosed_closedBall
  convex := by
    intro p hp q hq t ht
    have h := convex_measure_le_lem_3406 p q x ht
    rw [Metric.mem_closedBall, dist_comm] at hp hq ⊢
    have hp2 : dist x p ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hp 2
    have norm_le_lem_540 : dist x q ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hq 2
    have matrix_linear_exists_lem_1318 : 0 ≤ t := ht.1
    have core_arithmetic_eq_lem_1284 : 0 ≤ 1 - t := by linarith [ht.2]
    have hpq : 0 ≤ t * (1 - t) * dist p q ^ 2 := by positivity
    have h2 : dist x (polynomial_rings_eq_lem_2166 p q t) ^ 2 ≤ r ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hp2 core_arithmetic_eq_lem_1284, mul_le_mul_of_nonneg_left norm_le_lem_540 matrix_linear_exists_lem_1318]
    exact (pow_le_pow_iff_left₀ dist_nonneg hr (by norm_num)).1 h2
  ne := ⟨x, Metric.mem_closedBall_self hr⟩

theorem core_arithmetic_le_of_sqrt_card_lem {K : Set X} (hK : ConvexMeasureNs650 K) {s : Finset ι} (hs : s.Nonempty) {x : ι → X}
    (hx : ∀ k ∈ s, x k ∈ K) {β : ι → X → ℝ} {ρ δ ε A : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hlip : ∀ k ∈ s, ∀ p ∈ K, ∀ q ∈ K, |β k p - β k q| ≤ Real.sqrt (ρ + δ) * dist p q)
    (h_eq_hyp_8354 : ∑ k ∈ s, β k (integrable_integral_eq_of_tendsto_lem s x) ≤ (s.card : ℝ) * ε) (hβ : ∀ k ∈ s, A * ρ - ε ≤ β k (x k))
    {x' : X} (hx' : x' ∈ K) (hD : ∀ k ∈ s, dist x' (x k) ≤ A * Real.sqrt (ρ + δ)) :
    dist (integrable_integral_eq_of_tendsto_lem s x) x' ^ 2 ≤ 3 * A ^ 2 * δ + 4 * A * ε := by
  have hpos : 0 < ρ + δ := by linarith
  have hL : 0 < Real.sqrt (ρ + δ) := Real.sqrt_pos.2 hpos
  have h_le_hyp_5466 : Real.sqrt (ρ + δ) ^ 2 = ρ + δ := Real.sq_sqrt hpos.le
  rcases le_or_gt (2 * ε) (A * ρ) with ha | ha
  · have h := core_arithmetic_le_of_card_abs_lem hK hs hx hL hlip h_eq_hyp_8354 hβ ha hD
    refine h.trans ?_
    rw [mul_pow, h_le_hyp_5466, div_pow, h_le_hyp_5466]
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpos]
    nlinarith [mul_nonneg (mul_nonneg hA hA) (mul_nonneg hδ.le hρ), mul_nonneg (mul_nonneg hA hA) (mul_nonneg hδ.le hδ.le),
      mul_nonneg (mul_nonneg hA hε) hδ.le, mul_nonneg hε hε]
  · have hr : 0 ≤ A * Real.sqrt (ρ + δ) := mul_nonneg hA hL.le
    have hB := core_arithmetic_prop_lem_992 x' hr
    have h_step_hyp_46810 : ConvexMeasureNs650 (K ∩ Metric.closedBall x' (A * Real.sqrt (ρ + δ))) :=
      hK.convex_measure_eq_lem_2 hB ⟨x', hx', Metric.mem_closedBall_self hr⟩
    have hm := core_arithmetic_mem_lem_1178 h_step_hyp_46810 hs (fun k hk => ⟨hx k hk, by rw [Metric.mem_closedBall, dist_comm]; exact hD k hk⟩)
    have hd : dist (integrable_integral_eq_of_tendsto_lem s x) x' ≤ A * Real.sqrt (ρ + δ) := hm.2
    have has_deriv_eq_lem_62 : dist (integrable_integral_eq_of_tendsto_lem s x) x' ^ 2 ≤ (A * Real.sqrt (ρ + δ)) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
    rw [mul_pow, h_le_hyp_5466] at has_deriv_eq_lem_62
    have : A * (A * ρ) ≤ A * (2 * ε) := mul_le_mul_of_nonneg_left ha.le hA
    nlinarith [mul_nonneg (mul_nonneg hA hA) hδ.le]

theorem core_arithmetic_prop_of_sqrt_card_lem {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏) [Nonempty v.T.toConvexMeasureNs1682.X] {s : Finset ι}
    (hs : s.Nonempty) (c : ι → FilteredRingGrading 𝔏) (cm : FilteredRingGrading 𝔏) (x : ι → v.T.toConvexMeasureNs1682.X)
    (hx : ∀ k ∈ s, x k ∈ v.B ∧ v.convex_measure_eq_lem_7024 (x k) = 0) {ρ δ ε A : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hA : 0 ≤ A) (hc : ∀ k ∈ s, dist (c k) cm ≤ Real.sqrt (ρ + δ))
    (h_eq_hyp_8354 : ∑ k ∈ s, (v.b (c k) (integrable_integral_eq_of_tendsto_lem s x) - v.b cm (integrable_integral_eq_of_tendsto_lem s x)) ≤ (s.card : ℝ) * ε)
    (hβ : ∀ k ∈ s, A * ρ - ε ≤ v.b (c k) (x k) - v.b cm (x k))
    {x' : v.T.toConvexMeasureNs1682.X} (hx' : x' ∈ v.B ∧ v.convex_measure_eq_lem_7024 x' = 0)
    (hD : ∀ k ∈ s, dist x' (x k) ≤ A * Real.sqrt (ρ + δ)) :
    dist (integrable_integral_eq_of_tendsto_lem s x) x' ^ 2 ≤ 3 * A ^ 2 * δ + 4 * A * ε := by
  refine core_arithmetic_le_of_sqrt_card_lem (K := {n ∈ v.B | v.convex_measure_eq_lem_7024 n = 0}) (β := fun k n => v.b (c k) n - v.b cm n)
    v.abs_eq_zero_lem_220 hs hx hρ hδ hε hA ?_ h_eq_hyp_8354 hβ hx' hD
  intro k hk p hp q hq
  have h := (v.abs_eq_zero_lem_218 (c k) cm).2.2.2.2 p q hp.2 hq.2
  have h2 : dist (c k).matrix_linear_eq_lem_3254 cm.matrix_linear_eq_lem_3254 ≤ Real.sqrt (ρ + δ) := (FilteredRingGrading.abs_le_lem_1176 v.convex_measure_eq_lem_1214 _ _).trans (hc k hk)
  exact h.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)

end ArtinDedekindLSeries.Local2.CoreArithmeticNs1982

end
