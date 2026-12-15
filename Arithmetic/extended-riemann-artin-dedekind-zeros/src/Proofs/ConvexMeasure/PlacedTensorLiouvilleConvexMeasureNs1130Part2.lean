module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2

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
  have hs : Ici a ×ˢ Iio b = Ici a ×ˢ (univ : Set ℝ) \ Ici a ×ˢ Ici b := by
    ext p
    simp only [mem_prod, mem_Ici, mem_Iio, mem_univ, Set.mem_sdiff, and_true, not_and, not_le]
    tauto
  rw [hs, measureReal_sdiff (prod_mono le_rfl (subset_univ _))
    (measurableSet_Ici.prod measurableSet_Ici), convex_measure_eq_lem_1912, tendsto_eq_lem_66, rel]

theorem convex_measure_le_lem_842 (x y : FilteredRingGrading L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 := by
  have hint : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (complex_analytic_eq_lem_698 x y) :=
    ((convex_measure_eq_lem_2558 x y).sub (convex_measure_eq_lem_464 x y)).integrable_sq
  have key := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun p : ℝ × ℝ => sq_nonneg (p.1 - p.2)) hint (r ^ 2)
  rw [integral_eq_lem_174, ← convex_measure_eq_lem_3104]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg r)) key
  rintro ⟨p, q⟩ ⟨hp, hq⟩
  simp only [mem_Ici, mem_Iio] at hp hq
  show r ^ 2 ≤ (p - q) ^ 2
  have h1 : r ≤ p - q := by linarith
  nlinarith

theorem convex_measure_exists_lem_518 (x : FilteredRingGrading L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
  have hanti : Antitone fun b : Iio a => x.step b := fun b c hbc => x.anti hbc
  have heq : (⨅ b : Iio a, x.step b) = x.step a := by rw [x.left a, iInf_subtype']
  have ht := CoreArithmeticExtendNs4.tendsto_eq_lem_404 hanti
  rw [heq] at ht
  obtain ⟨b, hb⟩ := (ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨b, b.2, hb⟩
end FilteredRingGrading

namespace ConvexMeasureNs1130
open CoreArithmeticNs3666 ConvexMeasureNs2062 FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L] {𝒟 : Set L} (h : ConvexMeasureNs1130 𝒟)
include h

theorem convex_measure_mem_lem_18 {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨆ i, a i ∈ 𝒟 := by
  refine h.lim _ fun ε hε => ?_
  obtain ⟨s, hs⟩ := CoreArithmeticExtendNs4.convex_measure_lt_lem_64 a hε
  refine ⟨s.sup a, Finset.sup_induction h.bot h.sup fun i _ => ha i, ?_⟩
  rw [convex_measure_le_lem_2826, convex_measure_eq_lem_1834 (Finset.sup_le fun i _ => le_iSup a i)]
  linarith

theorem convex_measure_mem_lem_20 {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨅ i, a i ∈ 𝒟 := by
  refine h.lim _ fun ε hε => ?_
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
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
    exact h.convex_measure_ne_zero_lem_168 t
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 hc]
    exact hx _

theorem convex_measure_prop_lem_1492 {x y : FilteredRingGrading L} (hx : ∀ t, x.step t ∈ 𝒟) (hy : ∀ t, y.step t ∈ 𝒟) (t : ℝ) :
    (x ⊞₂ y).step t ∈ 𝒟 := by
  rw [FilteredRingGrading.convex_measure_prop_lem_1492, iInf_subtype']
  exact h.convex_measure_mem_lem_20 fun _ => h.convex_measure_mem_lem_18 fun b => h.inf _ (hx b) _ (hy _)

theorem closed_abs_mem_lem : IsClosed {y : FilteredRingGrading L | ∀ t, y.step t ∈ 𝒟} :=
  FilteredRingGrading.closed_abs_mem_lem_2 fun a ha => h.lim a ha
end ConvexMeasureNs1130

end PlacedTensorLiouville
