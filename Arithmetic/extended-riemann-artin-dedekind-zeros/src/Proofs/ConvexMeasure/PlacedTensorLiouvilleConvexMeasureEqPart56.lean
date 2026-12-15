module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCompConvexMeasureLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart70

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading.ConvexMeasureNs2082
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_eq_lem_3378 : ConvexMeasureNs412 id :=
  ⟨monotone_id, 1, fun a => by simp⟩

theorem abs_eq_lem_162 (A : ℝ≥0) : LipschitzWith 1 fun a : ℝ => max (-(A : ℝ)) (min A a) :=
  (LipschitzWith.id.const_min (A : ℝ)).const_max (-(A : ℝ))

theorem convex_measure_le_lem_2480 (A : ℝ≥0) : ConvexMeasureNs412 fun a => max (-A) (min A a) := by
  refine ⟨fun a b h => by gcongr, 1, fun a => ?_⟩
  have := (abs_eq_lem_162 A).dist_le_mul a 0
  simp [A.coe_nonneg] at this
  linarith

theorem abs_le_lem_1056 (A : ℝ≥0) (a : ℝ) :
    (a - max (-(A : ℝ)) (min A a)) ^ 2 = max (|a| - A) 0 ^ 2 := by
  have := A.coe_nonneg
  grind [abs_of_nonneg, abs_of_nonpos]

theorem convex_measure_mem_lem_472 {δ : ℝ} (hδ : 0 < δ) (θ a : ℝ) : a - (θ + δ * ⌊(a - θ) / δ⌋) ∈ Icc 0 δ := by
  have h1 := (le_div_iff₀ hδ).1 (Int.floor_le ((a - θ) / δ))
  have h2 := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one ((a - θ) / δ))
  constructor <;> linarith

theorem convex_measure_le_lem_3236 {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : ConvexMeasureNs412 fun a => θ + δ * ⌊(a - θ) / δ⌋ := by
  refine ⟨fun a b h => ?_, 1 + δ, fun a => ?_⟩
  · have := Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right h θ) hδ.le)
    gcongr
  · have h := convex_measure_mem_lem_472 hδ θ a
    rw [abs_le]
    constructor <;> nlinarith [h.1, h.2, le_abs_self a, neg_abs_le a, abs_nonneg a]

theorem integral_eq_lem_262 (φ ψ : ℝ → ℝ) (hφ : ConvexMeasureNs412 φ) (hψ : ConvexMeasureNs412 ψ) (x : FilteredRingGrading L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.schemes_curves_eq_lem_2 := by
  have hm : Measurable fun p : ℝ × ℝ => (φ p.1, ψ p.2) :=
    (hφ.mono.measurable.comp measurable_fst).prodMk (hψ.mono.measurable.comp measurable_snd)
  have hd : Measurable fun a : ℝ => (a, a) := measurable_id.prodMk measurable_id
  rw [integral_eq_lem_174, convex_measure_eq_lem_5052, convex_measure_mem_lem_276, Measure.map_map hm hd,
    integral_map (hm.comp hd).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  rfl

theorem integral_eq_lem_414 {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) (x : FilteredRingGrading L) :
    dist x (comp φ h x) ^ 2 = ∫ a, (a - φ a) ^ 2 ∂x.schemes_curves_eq_lem_2 := by
  simpa [convex_measure_eq_lem_92] using integral_eq_lem_262 id φ convex_measure_eq_lem_3378 h x

theorem convex_measure_prop_lem_1816 {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : FilteredRingGrading L → FilteredRingGrading L) := by
  refine .of_dist_le_mul fun x y => le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hm : Measurable fun p : ℝ × ℝ => (φ p.1, φ p.2) :=
    (h.mono.measurable.comp measurable_fst).prodMk (h.mono.measurable.comp measurable_snd)
  rw [integral_eq_lem_174, convex_measure_eq_lem_5052, integral_map hm.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), mul_pow, integral_eq_lem_174, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _)
    (((convex_measure_eq_lem_2558 x y).sub (convex_measure_eq_lem_464 x y)).integrable_sq.const_mul _) (ae_of_all _ fun p => ?_)
  simpa [Real.dist_eq, mul_pow] using pow_le_pow_left₀ dist_nonneg (hK.dist_le_mul p.1 p.2) 2

theorem abs_integral_eq_lem_10 (A : ℝ≥0) : LipschitzWith 1 (convex_measure_le_lem_8 A : FilteredRingGrading L → FilteredRingGrading L) := by
  rw [show (convex_measure_le_lem_8 A : FilteredRingGrading L → FilteredRingGrading L) = comp _ (convex_measure_le_lem_2480 A) from funext (convex_measure_eq_lem_6086 A _)]
  exact convex_measure_prop_lem_1816 _ (abs_eq_lem_162 A)

theorem measurable_abs_integral_le_lem_2 (A : ℝ≥0) (x : FilteredRingGrading L) :
    dist x (x.convex_measure_le_lem_8 A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.schemes_curves_eq_lem_2 := by
  rw [convex_measure_eq_lem_6086 A (convex_measure_le_lem_2480 A) x, integral_eq_lem_414]
  exact integral_congr_ae (ae_of_all _ fun a => abs_le_lem_1056 A a)

theorem convex_measure_le_of_measurable_abs_lem {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} {d δ : ℝ} (hδ : 0 ≤ δ) (hd : d ^ 2 = ∫ p, f p ^ 2 ∂μ) (hf : ∀ᵐ p ∂μ, |f p| ≤ δ) :
    d ≤ δ * √(μ.real univ) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [hd, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) (integrable_const _)
    (hf.mono fun p hp => ?_)
  simpa using pow_le_pow_left₀ (abs_nonneg _) hp 2

theorem convex_measure_le_lem_3330 {δ θ : ℝ} (hδ : 0 < δ) (x : FilteredRingGrading L) :
    dist x (x.convex_measure_prop_lem δ θ hδ) ≤ δ * √(mass_2 L) := by
  rw [convex_measure_eq_lem_1216 hδ (convex_measure_le_lem_3236 hδ θ), ← convex_measure_eq_lem_3834 x]
  exact convex_measure_le_of_measurable_abs_lem hδ.le (integral_eq_lem_414 _ x) (ae_of_all _ fun a =>
    abs_le.2 ⟨by linarith [(convex_measure_mem_lem_472 hδ θ a).1], (convex_measure_mem_lem_472 hδ θ a).2⟩)

theorem convex_measure_le_lem_1622 {x y : FilteredRingGrading L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.convex_measure_eq_lem_126 δ)
    (h₂ : y ≤ x.convex_measure_eq_lem_126 δ) : dist x y ≤ δ * √(mass_2 L) := by
  have h : ∀ᵐ p ∂complex_analytic_eq_lem_698 x y, p.2 ≤ p.1 + δ :=
    ae_of_ae_map measurable_swap.aemeasurable (measurable_tendsto_mono_eq_lem x y ▸ convex_measure_le_lem_3840 h₂)
  rw [← measurable_eq_lem_174 x y]
  exact convex_measure_le_of_measurable_abs_lem hδ (integral_eq_lem_174 x y) (((convex_measure_le_lem_3840 h₁).and h).mono fun p hp =>
    abs_le.2 ⟨by linarith [hp.2], by linarith [hp.1]⟩)

theorem tendsto_abs_integral_eq_lem (x : FilteredRingGrading L) : Tendsto (fun A : ℝ≥0 => convex_measure_le_lem_8 A x) atTop (𝓝 x) := by
  have hsq : Tendsto (fun A : ℝ≥0 => ∫ a, max (|a| - A) 0 ^ 2 ∂x.schemes_curves_eq_lem_2) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := x.schemes_curves_eq_lem_2) (l := atTop)
      (F := fun (A : ℝ≥0) (a : ℝ) => max (|a| - A) 0 ^ 2) (f := fun _ => (0 : ℝ))
      (fun a : ℝ => a ^ 2) (.of_forall fun A => (by fun_prop : Continuous _).aestronglyMeasurable)
      (.of_forall fun A => ae_of_all _ fun a => ?_) (measurable_prod_mem_lem x).integrable_sq
      (ae_of_all _ fun a => ?_)
    · simpa only [integral_zero] using this
    · rw [Real.norm_of_nonneg (by positivity), ← sq_abs a]
      gcongr
      exact max_le (by linarith [A.coe_nonneg]) (abs_nonneg a)
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop |a|.toNNReal).mono fun A hA => ?_)
      simp [Real.toNNReal_le_iff_le_coe.1 hA]
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_comm x, ← measurable_abs_integral_le_lem_2, Function.comp_def] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end FilteredRingGrading.ConvexMeasureNs2082
end PlacedTensorLiouville
