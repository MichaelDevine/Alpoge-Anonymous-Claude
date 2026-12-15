module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs2026.ConvexMeasureNs1500
open CoreArithmeticNs3666 FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L] {z z' : FilteredRingGrading L}

def ConvexMeasureNs1880 (z : FilteredRingGrading L) : Prop := ∀ a, z.step a = z.step (⌈a⌉ : ℤ)

private theorem convex_measure_lt_lem_176 (a : ℝ) {n : ℕ} (hn : 0 < n) : ⌈(⌈a⌉ : ℝ) / n⌉ = ⌈a / n⌉ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine le_antisymm (Int.ceil_le.2 ((div_le_iff₀ hn').2 ?_)) (Int.ceil_mono (by gcongr; exact Int.le_ceil a))
  have : a ≤ ((⌈a / n⌉ * n : ℤ) : ℝ) := by push_cast; exact (div_le_iff₀ hn').1 (Int.le_ceil _)
  exact_mod_cast Int.ceil_le.2 this

private theorem sum_integral_mem_of_integrable_lem {g : ℝ → ℝ} (hg : ∀ a, g a = g (⌈a⌉ : ℤ))
    (int : ∀ a b, IntervalIntegrable g volume a b) (m : ℤ) (n : ℕ) :
    ∫ a in (m - n : ℝ)..m, g a = ∑ i ∈ Finset.range n, g (m - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : ∫ a in (m - (n + 1 : ℕ) : ℝ)..(m - n), g a = g (m - n) := by
      rw [intervalIntegral.integral_of_le (by push_cast; linarith),
        setIntegral_congr_fun measurableSet_Ioc (g := fun _ => g (m - n)) fun a ha => ?_]
      · rw [setIntegral_const, Real.volume_real_Ioc_of_le (by push_cast; linarith), smul_eq_mul]
        push_cast; ring
      · obtain ⟨h1, h2⟩ := ha; push_cast at h1
        rw [hg a, Int.ceil_eq_iff.2 (⟨by push_cast; linarith, by push_cast; linarith⟩ :
          ((m - n : ℤ) : ℝ) - 1 < a ∧ a ≤ ((m - n : ℤ) : ℝ))]
        push_cast; rfl
    rw [Finset.sum_range_succ, ← ih, ← step]
    exact (intervalIntegral.integral_add_adjacent_intervals (int _ _) (int _ _)).symm.trans (add_comm _ _)

private theorem sum_mem_lem_722 (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, f (min i k) =
    ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∀ i ∈ Finset.range n, f (min i n) = f i := fun i hi => by rw [min_eq_left (Finset.mem_range.1 hi).le]
    have h2 : ∀ k ∈ Finset.range n, f (min n k) = f k := fun k hk => by rw [min_eq_right (Finset.mem_range.1 hk).le]
    have e : ∀ i ∈ Finset.range n,
        (2 * (((n + 1 : ℕ) : ℝ) - i) - 1) * f i = (2 * ((n : ℝ) - i) - 1) * f i + 2 * f i :=
      fun i _ => by push_cast; ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, min_self]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ih, Finset.sum_congr rfl e, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    push_cast; ring

theorem ConvexMeasureNs1880.computable_exists_lem_38 (h : ConvexMeasureNs1880 z) {R : ℕ} (low : z.step (-R) = ⊤) (high : z.step (R + 1) = ⊥) :
    ConvexMeasureNs78 z R where
  low a ha := by rw [← top_le_iff, ← low]; exact z.anti ha
  high a ha := by
    rw [h a, ← le_bot_iff, ← high]
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.add_one_le_of_lt (Int.lt_ceil.2 (by exact_mod_cast ha))
    exact z.anti (by exact_mod_cast this)

theorem ConvexMeasureNs1880.convex_measure_prop_lem_142 (h : ConvexMeasureNs1880 z) (h' : ConvexMeasureNs1880 z') (c : ℝ) :
    ⨆ a, z.step a ⊓ z'.step (c - a) = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  refine le_antisymm (iSup_le fun a => le_iSup_of_le ⌈a⌉ ?_) (iSup_le fun n => le_iSup_of_le (n - ⌈c⌉ + c) ?_)
  · rw [h a, h' (c - a)]
    refine inf_le_inf_left _ (z'.anti ?_)
    have : ⌈c⌉ ≤ ⌈c - a⌉ + ⌈a⌉ := by simpa using Int.ceil_add_le (c - a) a
    exact_mod_cast (by omega : ⌈c⌉ - ⌈a⌉ ≤ ⌈c - a⌉)
  · refine inf_le_inf (z.anti (by linarith [Int.le_ceil c])) (le_of_eq ?_)
    congr 1; push_cast; ring

theorem ConvexMeasureNs1880.convex_measure_prop_lem_1492 (h : ConvexMeasureNs1880 z) (h' : ConvexMeasureNs1880 z') (c : ℝ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  simp only [FilteredRingGrading.convex_measure_prop_lem_1492, h.convex_measure_prop_lem_142 h']
  have lt := Int.ceil_lt_add_one c
  have le := Int.le_ceil c
  refine le_antisymm (iInf₂_le_of_le ((⌈c⌉ - 1 + c) / 2) (by simp only [mem_Iio]; linarith) (le_of_eq ?_))
    (le_iInf₂ fun c' hc => iSup_mono fun a => inf_le_inf_left _ (z'.anti ?_))
  · rw [(Int.ceil_eq_iff (z := ⌈c⌉)).2 ⟨by linarith, by linarith⟩]
  · exact_mod_cast Int.sub_le_sub_right (Int.ceil_mono (mem_Iio.1 hc).le) a

theorem ConvexMeasureNs1880.box (h : ConvexMeasureNs1880 z) (h' : ConvexMeasureNs1880 z') : ConvexMeasureNs1880 (z ⊞₂ z') := fun c => by
  rw [h.convex_measure_prop_lem_1492 h', h.convex_measure_prop_lem_1492 h', Int.ceil_intCast]

theorem convex_measure_eq_lem_7386 {R R' : ℝ} (h : ConvexMeasureNs78 z R) (h' : ConvexMeasureNs78 z' R') : ConvexMeasureNs78 (z ⊞₂ z') (R + R') where
  low a ha := by
    have := convex_measure_le_lem_2472 z z' (-R) (a + R)
    rwa [h.low (-R) le_rfl, h'.low (a + R) (by linarith), top_inf_eq, show -R + (a + R) = a by ring,
      top_le_iff] at this
  high a ha := by
    obtain ⟨c, hc, hca⟩ := exists_between ha
    refine le_bot_iff.1 ((FilteredRingGrading.convex_measure_prop_lem_1492 z z' a).le.trans (iInf₂_le_of_le c hca (iSup_le fun b => ?_)))
    rcases le_or_gt b R with hb | hb
    · simp [h'.high (c - b) (by linarith)]
    · simp [h.high b hb]

theorem ConvexMeasureNs1880.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1880 (0 : FilteredRingGrading L) := fun a => by
  simp only [FilteredRingGrading.convex_measure_ne_zero_lem_168, Int.cast_nonpos, Int.ceil_le, Int.cast_zero]

theorem ConvexMeasureNs1880.smul (h : ConvexMeasureNs1880 z) (n : ℕ) : ConvexMeasureNs1880 ((n : ℝ≥0) • z) := fun a => by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using ConvexMeasureNs1880.mvpoly_poly_eq_lem_20 (L := L) a
  · have ht : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 ht, FilteredRingGrading.convex_measure_eq_lem_7182 ht, NNReal.coe_natCast, h (a / n), h ((⌈a⌉ : ℝ) / n), convex_measure_lt_lem_176 a hn]

theorem ConvexMeasureNs1880.convex_measure_eq_lem_126 (h : ConvexMeasureNs1880 z) (q : ℤ) : ConvexMeasureNs1880 (z.convex_measure_eq_lem_126 q) := fun a => by
  simp only [convex_measure_eq_zero_lem_412]
  rw [h (a - q), h (⌈a⌉ - q), Int.ceil_sub_intCast, Int.ceil_sub_intCast, Int.ceil_intCast]

theorem ConvexMeasureNs1880.sum_mem_lem_1716 (h : ConvexMeasureNs1880 z) {R : ℕ} (hR : ConvexMeasureNs78 z R) (y : FilteredRingGrading L) :
    tensorLiouvilleDef_126 z y = -R * y.integrable_integral_eq_of_tendsto_lem + ∑ i ∈ Finset.range (2 * R), tensorLiouvilleDef_126 (propIndicator (z.step (R - i))) y := by
  rw [integral_eq_lem_346 (Nat.cast_nonneg R) (hR.low _ le_rfl) hR.high y]
  have := sum_integral_mem_of_integrable_lem (g := fun a => tensorLiouvilleDef_126 (propIndicator (z.step a)) y) (fun a => congrArg (fun S => tensorLiouvilleDef_126 (propIndicator S) y) (h a))
    (integrable_eq_lem_222 z y) R (2 * R)
  push_cast at this
  rw [show (R : ℝ) - 2 * R = -R by ring] at this
  rw [this]

theorem ConvexMeasureNs1880.sum_mem_lem_1380 (h : ConvexMeasureNs1880 z) {R : ℕ} (hR : ConvexMeasureNs78 z R) (S : L) :
    tensorLiouvilleDef_126 (propIndicator S) z + R * val S = ∑ i ∈ Finset.range (2 * R), val (S ⊓ z.step (R - i)) := by
  have e : ∀ i : ℕ, tensorLiouvilleDef_126 (propIndicator (z.step (R - i))) (propIndicator S) = val (S ⊓ z.step (R - i)) := fun i => by
    rw [convex_measure_eq_lem_1918, inf_comm]
  rw [convex_measure_eq_lem_500, h.sum_mem_lem_1716 hR, convex_measure_eq_lem_3758]
  simp only [e]; ring

theorem ConvexMeasureNs1880.integral_eq_lem_234 (h : ConvexMeasureNs1880 z) {R : ℕ} (hR : ConvexMeasureNs78 z R) :
    z.integrable_integral_eq_of_tendsto_lem + R * mass_2 L = ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
  simpa [abs_eq_zero_lem_96, convex_measure_eq_lem_1096, mass_2] using h.sum_mem_lem_1380 hR ⊤

theorem ConvexMeasureNs1880.finrank_abs_zmod_eq_lem (h : ConvexMeasureNs1880 z) {R : ℕ} (hR : ConvexMeasureNs78 z R) :
    norm_integral_eq_of_measurable_lem z ^ 2 = R ^ 2 * mass_2 L + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) := by
  have e : ∀ i : ℕ, tensorLiouvilleDef_126 (propIndicator (z.step (R - i))) z =
      ∑ k ∈ Finset.range (2 * R), val (z.step (R - min i k)) - R * val (z.step (R - i)) := fun i => by
    rw [eq_sub_iff_add_eq, h.sum_mem_lem_1380 hR]
    refine Finset.sum_congr rfl fun k _ => congrArg val ?_
    rcases le_total i k with hik | hik
    · have : (i : ℝ) ≤ k := by exact_mod_cast hik
      rw [min_eq_left hik, inf_eq_left.2 (z.anti (by linarith))]
    · have : (k : ℝ) ≤ i := by exact_mod_cast hik
      rw [min_eq_right hik, inf_eq_right.2 (z.anti (by linarith))]
  have key : ∑ i ∈ Finset.range (2 * R), (2 * (((2 * R : ℕ) : ℝ) - i) - 1) * val (z.step (R - i)) =
      ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) +
        2 * R * ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [← convex_measure_eq_zero_lem_266, h.sum_mem_lem_1716 hR, Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib,
    sum_mem_lem_722 (fun i => val (z.step (R - i))), ← Finset.mul_sum]
  linear_combination key - (R : ℝ) * h.integral_eq_lem_234 hR

end PlacedTensorLiouville.ConvexMeasureNs2026.ConvexMeasureNs1500
