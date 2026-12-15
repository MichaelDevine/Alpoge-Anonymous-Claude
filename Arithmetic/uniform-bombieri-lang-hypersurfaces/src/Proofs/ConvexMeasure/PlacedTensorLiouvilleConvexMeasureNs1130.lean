module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville

structure ConvexMeasureNs1130 {L : Type*} [CoreArithmeticExtendNs4 L] (𝒟 : Set L) : Prop where
  top : ⊤ ∈ 𝒟
  bot : ⊥ ∈ 𝒟
  sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟
  inf : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟
  lim : ∀ a, (∀ ε > 0, ∃ b ∈ 𝒟, ConvexMeasureNs2062.convexMeasureDef_34 a b < ε) → a ∈ 𝒟

namespace FilteredRingGrading
open CoreArithmeticNs3666 ConvexMeasureNs2062
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_eq_lem_3104 (x y : FilteredRingGrading L) (a b : ℝ) :
    (complex_analytic_eq_lem_698 x y).real (Ici a ×ˢ Iio b) = rel (x.step a) (y.step b) := by
  have h := measureReal_union (μ := complex_analytic_eq_lem_698 x y) (s₁ := Ici a ×ˢ Iio b) (s₂ := Ici a ×ˢ Ici b)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, convex_measure_eq_lem_1912, tendsto_eq_lem_66] at h
  rw [rel, h, add_sub_cancel_right]

theorem convex_measure_le_lem_842 (x y : FilteredRingGrading L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 := by
  have int : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (complex_analytic_eq_lem_698 x y) :=
    ((convex_measure_eq_lem_2558 x y).sub (convex_measure_eq_lem_464 x y)).integrable_sq
  rw [← convex_measure_eq_lem_3104, integral_eq_lem_174]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun p hp => ?_) (sq_nonneg r))
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun p => sq_nonneg _) int (r ^ 2))
  have h₁ : a ≤ p.1 := hp.1
  have h₂ : p.2 < a - r := hp.2
  exact pow_le_pow_left₀ hr.le (by linarith) 2

theorem convex_measure_exists_lem_518 (x : FilteredRingGrading L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b := fun b c =>
    ⟨max b c, x.anti (le_max_left b c), x.anti (le_max_right b c)⟩
  have cont_mem_lem_26 := CoreArithmeticExtendNs4.convex_measure_eq_lem_1810 dir
  rw [iInf_subtype'', ← x.left a] at cont_mem_lem_26
  obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := cont_mem_lem_26.exists_between (lt_add_of_pos_right _ hε)
  exact ⟨b, b.2, hb⟩
end FilteredRingGrading

namespace ConvexMeasureNs1130
open CoreArithmeticNs3666 ConvexMeasureNs2062 FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L] {𝒟 : Set L} (h : ConvexMeasureNs1130 𝒟)
include h

theorem convex_measure_mem_lem_18 {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨆ i, a i ∈ 𝒟 := h.lim _ fun ε hε => by
  obtain ⟨s, hs⟩ := CoreArithmeticExtendNs4.convex_measure_lt_lem_64 a hε
  refine ⟨s.sup a, Finset.sup_induction h.bot h.sup fun i _ => ha i, ?_⟩
  rw [convex_measure_le_lem_2826, convex_measure_eq_lem_1834 (Finset.sup_le fun i _ => le_iSup a i)]
  linarith

theorem convex_measure_mem_lem_20 {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨅ i, a i ∈ 𝒟 := h.lim _ fun ε hε => by
  obtain ⟨s, hs⟩ := CoreArithmeticExtendNs4.convex_measure_lt_lem_398 a hε
  refine ⟨s.inf a, Finset.inf_induction h.top h.inf fun i _ => ha i, ?_⟩
  rw [convex_measure_eq_lem_1834 (Finset.le_inf fun i _ => iInf_le a i)]
  linarith

theorem convex_measure_ne_zero_lem_168 (t : ℝ) : (0 : FilteredRingGrading L).step t ∈ 𝒟 := by
  rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
  split_ifs
  exacts [h.top, h.bot]

theorem convex_measure_eq_lem_7182 (c : ℝ≥0) {x : FilteredRingGrading L} (hx : ∀ t, x.step t ∈ 𝒟) (t : ℝ) : (c • x).step t ∈ 𝒟 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]; exact h.convex_measure_ne_zero_lem_168 t
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 hc]; exact hx _

theorem convex_measure_prop_lem_1492 {x y : FilteredRingGrading L} (hx : ∀ t, x.step t ∈ 𝒟) (hy : ∀ t, y.step t ∈ 𝒟) (t : ℝ) :
    (x ⊞₂ y).step t ∈ 𝒟 := by
  rw [FilteredRingGrading.convex_measure_prop_lem_1492, ← iInf_subtype'']
  exact h.convex_measure_mem_lem_20 fun c => h.convex_measure_mem_lem_18 fun a => h.inf _ (hx _) _ (hy _)

theorem closed_abs_mem_lem : IsClosed {y : FilteredRingGrading L | ∀ t, y.step t ∈ 𝒟} := by
  refine isClosed_of_closure_subset fun y hy t => h.lim _ fun ε hε => ?_
  obtain ⟨b, hb, core_arithmetic_eq_lem_15176⟩ := convex_measure_exists_lem_518 y t (half_pos hε)
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = t - r - r := ⟨(t - b) / 2, by linarith, by ring⟩
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hy (r * √(ε / 4)) (by positivity)
  have hsq : dist y z ^ 2 < r ^ 2 * (ε / 4) := by
    have := pow_lt_pow_left₀ hd dist_nonneg two_ne_zero
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at this
  have h₁ : rel (y.step t) (z.step (t - r)) < ε / 4 :=
    lt_of_mul_lt_mul_left ((convex_measure_le_lem_842 y z t hr).trans_lt hsq) (sq_nonneg r)
  have h₂ : rel (z.step (t - r)) (y.step (t - r - r)) < ε / 4 :=
    lt_of_mul_lt_mul_left ((convex_measure_le_lem_842 z y _ hr).trans_lt (dist_comm y z ▸ hsq)) (sq_nonneg r)
  have h₃ : rel (y.step (t - r - r)) (y.step t) < ε / 2 := by
    rw [rel, inf_eq_right.2 (y.anti hb.le)]
    linarith
  refine ⟨z.step (t - r), hz _, ?_⟩
  rw [convex_measure_le_lem_906]
  linarith [convex_measure_le_lem_2974 (z.step (t - r)) (y.step (t - r - r)) (y.step t)]
end ConvexMeasureNs1130

end PlacedTensorLiouville
