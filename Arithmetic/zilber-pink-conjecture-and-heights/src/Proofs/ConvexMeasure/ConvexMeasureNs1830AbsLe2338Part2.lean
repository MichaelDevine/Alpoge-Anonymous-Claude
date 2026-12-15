module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart50
import Proofs.ConvexMeasure.ConvexMeasureNs1830IntegrableIntegralLePart2

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1830
open Chain2 ConvexMeasureNs1242 ConvexMeasureNs2062
variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L]

theorem abs_le_lem_2338 (s : ℝ) (a b : L) : convexMeasureDef_34 (ConvexMeasureNs1242.shift s a) (ConvexMeasureNs1242.shift s b) = convexMeasureDef_34 a b := by
  simp only [convex_measure_le_lem_906, convex_measure_le_lem_1800]

theorem abs_prop_of_prime_zmod_lem (a a' b b' : L) : |rel a b - rel a' b'| ≤ convexMeasureDef_34 a a' + convexMeasureDef_34 b b' := by
  rw [convex_measure_le_lem_906, convex_measure_le_lem_906, abs_le]
  constructor <;> linarith [convex_measure_le_lem_2974 a a' b, convex_measure_le_lem_2974 a' b' b, convex_measure_le_lem_2974 a' a b',
    convex_measure_le_lem_2974 a b b', convex_measure_le_lem_3808 a a', convex_measure_le_lem_3808 a' a, convex_measure_le_lem_3808 b b', convex_measure_le_lem_3808 b' b]

private theorem integrable_integral_le_of_tendsto_lem_2 {A : ℕ → Chain2 L} {a : L}
    (lim : Tendsto (fun n => convexMeasureDef_34 (A n).pt a) atTop (𝓝 0))
    (H : Chain2 L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) :
    IntegrableOn (fun r => rel H.pt (shift r a) + rel a (shift r H.pt)) (Ioi 0) ∧
      ∫ r in Ioi 0, (rel H.pt (shift r a) + rel a (shift r H.pt)) ≤ c / 2 := by
  have key : ∀ n r, ‖(Chain2.coeffAbsSumDef H (A n) r + Chain2.coeffAbsSumDef (A n) H r) -
      (rel H.pt (shift r a) + rel a (shift r H.pt))‖ ≤ 2 * convexMeasureDef_34 (A n).pt a := fun n r => by
    have h1 := abs_prop_of_prime_zmod_lem H.pt H.pt (shift r (A n).pt) (shift r a)
    have h2 := abs_prop_of_prime_zmod_lem (A n).pt a (shift r H.pt) (shift r H.pt)
    simp only [convex_measure_eq_zero_lem_548, abs_le_lem_2338, zero_add, add_zero] at h1 h2
    rw [Real.norm_eq_abs, Chain2.coeffAbsSumDef, Chain2.coeffAbsSumDef, add_sub_add_comm, two_mul]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  refine integrable_integral_le_of_tendsto_lem (μ := volume.restrict (Ioi 0))
    (f := fun n r => Chain2.coeffAbsSumDef H (A n) r + Chain2.coeffAbsSumDef (A n) H r)
    (fun n => (Chain2.integrable_eq_lem_38 _ _).add (Chain2.integrable_eq_lem_38 _ _))
    (fun n r => add_nonneg (Chain2.convex_measure_le_lem_4006 _ _ _) (Chain2.convex_measure_le_lem_4006 _ _ _))
    (fun r => tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun n => norm_nonneg _) (key · r) (by simpa using lim.const_mul 2)))
    (hc.mono fun n hn => ?_)
  rw [Chain2.integral_eq_lem_174] at hn
  linarith

theorem convex_measure_le_of_tendsto_lem_8 {A : ℕ → Chain2 L} {B : Chain2 L}
    (lim : Tendsto (fun n => convexMeasureDef_34 (A n).pt B.pt) atTop (𝓝 0))
    (H : Chain2 L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) : dist H B ^ 2 ≤ c := by
  simp only [Chain2.integral_eq_lem_174, Chain2.coeffAbsSumDef]
  linarith [(integrable_integral_le_of_tendsto_lem_2 lim H hc).2]

theorem convex_measure_eq_of_tendsto_lem {A : ℕ → Chain2 L} {a : L}
    (lim : Tendsto (fun n => convexMeasureDef_34 (A n).pt a) atTop (𝓝 0))
    {c : ℝ} (hc : ∀ᶠ n in atTop, dist o (A n) ^ 2 ≤ c) : ∃ B : Chain2 L, B.pt = a := by
  have ha : ∀ s, 0 ≤ s → a ≤ shift s a := fun s hs =>
    ConvexMeasureNs2062.convex_measure_le_of_tendsto_lem_22 (a := fun n => (A n).pt) (b := fun n => shift s (A n).pt)
      lim (by simpa only [abs_le_lem_2338] using lim) (Eventually.of_forall fun n => (A n).chain s hs)
  obtain ⟨hg, -⟩ := integrable_integral_le_of_tendsto_lem_2 lim o hc
  refine ⟨⟨a, ha, ?_, ?_⟩, rfl⟩
  · exact Chain2.integrable_eq_lem_190 a ConvexMeasureNs1242.prop_fld_2278 hg
      fun r => le_add_of_nonneg_left (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _)
  · exact Chain2.integrable_eq_lem_190 ConvexMeasureNs1242.base ha hg
      fun r => le_add_of_nonneg_right (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _)

theorem convex_measure_eq_lem_5746 : CompleteSpace (Chain2 L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨b, hb⟩ := ConvexMeasureNs2062.tendsto_eq_lem_416 (fun n => (u n).pt) fun ε hε => by
    obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.1 hu (ε / (√(rank L) + 1)) (by positivity)
    refine ⟨k, fun m hm n hn => (Chain2.cont_le_lem_22 _ _).trans_lt ?_⟩
    have := hk m hm n hn
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith [dist_nonneg (x := u m) (y := u n)]
  obtain ⟨R, -, hR⟩ := cauchySeq_bdd hu
  obtain ⟨B, hB⟩ := convex_measure_eq_of_tendsto_lem (c := (dist o (u 0) + R) ^ 2) hb
    (Eventually.of_forall fun n => by
      gcongr
      linarith [dist_triangle o (u 0) (u n), hR 0 n])
  subst hB
  refine ⟨B, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (by positivity)
  refine ⟨M, fun n hn => ?_⟩
  have h := convex_measure_le_of_tendsto_lem_8 hb (u n) (c := (ε / 2) ^ 2)
    (eventually_atTop.2 ⟨M, fun m hm => by gcongr; exact (hM n hn m hm).le⟩)
  nlinarith [dist_nonneg (x := u n) (y := B)]

end PlacedTensorLiouville.ConvexMeasureNs1830
