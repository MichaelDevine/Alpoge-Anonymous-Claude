module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart17
import Proofs.ConvexMeasure.ConvexMeasureNs1830IntegrableIntegralLe

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1830
open Chain2 ConvexMeasureNs1242 ConvexMeasureNs2062
variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L]

theorem abs_le_lem_2338 (s : ℝ) (a b : L) : convexMeasureDef_34 (ConvexMeasureNs1242.shift s a) (ConvexMeasureNs1242.shift s b) = convexMeasureDef_34 a b := by
  rw [convex_measure_le_lem_906, convex_measure_le_lem_906, convex_measure_le_lem_1800, convex_measure_le_lem_1800]

theorem abs_prop_of_prime_zmod_lem (a a' b b' : L) : |rel a b - rel a' b'| ≤ convexMeasureDef_34 a a' + convexMeasureDef_34 b b' := by
  have h₁ := convex_measure_le_lem_2974 a a' b
  have h₂ := convex_measure_le_lem_2974 a' b' b
  have h₃ := convex_measure_le_lem_2974 a' a b'
  have h₄ := convex_measure_le_lem_2974 a b b'
  rw [convex_measure_le_lem_906, convex_measure_le_lem_906, abs_le]
  constructor <;> linarith [convex_measure_le_lem_3808 a a', convex_measure_le_lem_3808 a' a, convex_measure_le_lem_3808 b b', convex_measure_le_lem_3808 b' b]

private theorem integrable_integral_le_of_tendsto_lem_2 {A : ℕ → Chain2 L} {a : L} (lim : Tendsto (fun n => convexMeasureDef_34 (A n).pt a) atTop (𝓝 0))
    (H : Chain2 L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) :
    IntegrableOn (fun r => rel H.pt (ConvexMeasureNs1242.shift r a) + rel a (ConvexMeasureNs1242.shift r H.pt)) (Ioi 0) ∧
      ∫ r in Ioi 0, (rel H.pt (ConvexMeasureNs1242.shift r a) + rel a (ConvexMeasureNs1242.shift r H.pt)) ≤ c / 2 := by
  refine integrable_integral_le_of_tendsto_lem (f := fun n r => coeffAbsSumDef H (A n) r + coeffAbsSumDef (A n) H r)
    (fun n => (integrable_eq_lem_38 ..).add (integrable_eq_lem_38 ..))
    (fun n r => add_nonneg (convex_measure_le_lem_4006 ..) (convex_measure_le_lem_4006 ..)) (fun r => Tendsto.add ?_ ?_)
    (hc.mono fun n hn => by rw [integral_eq_lem_174] at hn; linarith)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    simpa only [Real.dist_eq, coeffAbsSumDef, convex_measure_eq_zero_lem_548, zero_add, abs_le_lem_2338] using
      abs_prop_of_prime_zmod_lem H.pt H.pt (ConvexMeasureNs1242.shift r (A n).pt) (ConvexMeasureNs1242.shift r a)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    simpa only [Real.dist_eq, coeffAbsSumDef, convex_measure_eq_zero_lem_548, add_zero] using
      abs_prop_of_prime_zmod_lem (A n).pt a (ConvexMeasureNs1242.shift r H.pt) (ConvexMeasureNs1242.shift r H.pt)

theorem convex_measure_le_of_tendsto_lem_8 {A : ℕ → Chain2 L} {B : Chain2 L} (lim : Tendsto (fun n => convexMeasureDef_34 (A n).pt B.pt) atTop (𝓝 0))
    (H : Chain2 L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) : dist H B ^ 2 ≤ c := by
  have := (integrable_integral_le_of_tendsto_lem_2 lim H hc).2
  rw [integral_eq_lem_174]
  simp only [coeffAbsSumDef]
  linarith

theorem convex_measure_eq_of_tendsto_lem {A : ℕ → Chain2 L} {a : L} (lim : Tendsto (fun n => convexMeasureDef_34 (A n).pt a) atTop (𝓝 0))
    {c : ℝ} (hc : ∀ᶠ n in atTop, dist o (A n) ^ 2 ≤ c) : ∃ B : Chain2 L, B.pt = a := by
  have chain : ∀ s, 0 ≤ s → a ≤ ConvexMeasureNs1242.shift s a := fun s hs =>
    convex_measure_le_of_tendsto_lem_22 (b := fun n => ConvexMeasureNs1242.shift s (A n).pt) lim (by simpa only [abs_le_lem_2338] using lim)
      (Eventually.of_forall fun n => (A n).chain s hs)
  have int := (integrable_integral_le_of_tendsto_lem_2 lim o hc).1
  exact ⟨⟨a, chain, integrable_eq_lem_190 _ prop_fld_2278 int fun r => le_add_of_nonneg_left (convex_measure_le_lem_3808 ..),
    integrable_eq_lem_190 _ chain int fun r => le_add_of_nonneg_right (convex_measure_le_lem_3808 ..)⟩, rfl⟩

theorem convex_measure_eq_lem_5746 : CompleteSpace (Chain2 L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun A hA => ?_
  have matrix_linear_le_lem_666 := Metric.cauchySeq_iff.1 hA
  obtain ⟨a, lim⟩ := tendsto_eq_lem_416 (fun n => (A n).pt) fun ε hε => by
    have pos : 0 < √(rank L) + 1 := by positivity
    obtain ⟨k, hk⟩ := matrix_linear_le_lem_666 (ε / (√(rank L) + 1)) (div_pos hε pos)
    refine ⟨k, fun m hm n hn => (cont_le_lem_22 ..).trans_lt ?_⟩
    have := (lt_div_iff₀ pos).1 (hk m hm n hn)
    linarith [dist_nonneg (x := A m) (y := A n)]
  obtain ⟨R, -, hR⟩ := hA.isBounded_range.subset_closedBall_lt 0 o
  obtain ⟨B, rfl⟩ := convex_measure_eq_of_tendsto_lem lim (c := R ^ 2) (Eventually.of_forall fun n =>
    pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall'.1 (hR (mem_range_self n))) 2)
  refine ⟨B, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := matrix_linear_le_lem_666 (ε / 2) (half_pos hε)
  refine ⟨k, fun n hn => ?_⟩
  have := convex_measure_le_of_tendsto_lem_8 lim (A n) (c := (ε / 2) ^ 2) ((eventually_ge_atTop k).mono fun m hm =>
    pow_le_pow_left₀ dist_nonneg (hk n hn m hm).le 2)
  exact (le_of_sq_le_sq (by simpa using this) (half_pos hε).le).trans_lt (half_lt_self hε)

end PlacedTensorLiouville.ConvexMeasureNs1830
