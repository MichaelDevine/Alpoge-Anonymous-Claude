module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCompConvexMeasureLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart26

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading.ConvexMeasureNs2082
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_eq_lem_3378 : ConvexMeasureNs412 id := ⟨monotone_id, 1, fun a => by simp⟩

theorem convex_measure_le_lem_2480 (A : ℝ≥0) : ConvexMeasureNs412 fun a => max (-A) (min A a) := by
  refine ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => ?_⟩
  have hA : (0 : ℝ) ≤ A := A.2
  have bound : |max (-(A : ℝ)) (min A a)| ≤ A :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  nlinarith [abs_nonneg a]

theorem abs_eq_lem_162 (A : ℝ≥0) : LipschitzWith 1 fun a : ℝ => max (-(A : ℝ)) (min A a) :=
  (LipschitzWith.id.const_min _).const_max _

theorem abs_le_lem_1056 (A : ℝ≥0) (a : ℝ) : (a - max (-(A : ℝ)) (min A a)) ^ 2 = max (|a| - A) 0 ^ 2 := by
  have hA : (0 : ℝ) ≤ A := A.2
  rcases le_total a (-A) with h₁ | h₁
  · rw [min_eq_right (by linarith), max_eq_left h₁, abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring
  rcases le_total a A with h₂ | h₂
  · rw [min_eq_right h₂, max_eq_right h₁, max_eq_right (sub_nonpos.2 (abs_le.2 ⟨h₁, h₂⟩)), sub_self]
  · rw [min_eq_left h₂, max_eq_right (by linarith), abs_of_nonneg (by linarith), max_eq_left (by linarith)]

theorem convex_measure_mem_lem_472 {δ : ℝ} (hδ : 0 < δ) (θ a : ℝ) : a - (θ + δ * ⌊(a - θ) / δ⌋) ∈ Icc 0 δ := by
  have h₁ := (le_div_iff₀' hδ).1 (Int.floor_le ((a - θ) / δ))
  have h₂ := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one ((a - θ) / δ))
  constructor <;> linarith

theorem convex_measure_le_lem_3236 {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : ConvexMeasureNs412 fun a => θ + δ * ⌊(a - θ) / δ⌋ := by
  refine ⟨fun a b h => ?_, 1 + δ, fun a => ?_⟩
  · have : ⌊(a - θ) / δ⌋ ≤ ⌊(b - θ) / δ⌋ := Int.floor_mono (by gcongr)
    gcongr
  · obtain ⟨h₁, h₂⟩ := convex_measure_mem_lem_472 hδ θ a
    have h₃ := mul_nonneg hδ.le (abs_nonneg a)
    exact abs_le.2 ⟨by linarith [neg_abs_le a], by linarith [le_abs_self a]⟩

theorem integral_eq_lem_262 (φ ψ : ℝ → ℝ) (hφ : ConvexMeasureNs412 φ) (hψ : ConvexMeasureNs412 ψ) (x : FilteredRingGrading L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.schemes_curves_eq_lem_2 := by
  have m₁ := hφ.mono.measurable
  have m₂ := hψ.mono.measurable
  rw [integral_eq_lem_174, convex_measure_eq_lem_5052, convex_measure_mem_lem_276, Measure.map_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem integral_eq_lem_414 {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) (x : FilteredRingGrading L) :
    dist x (comp φ h x) ^ 2 = ∫ a, (a - φ a) ^ 2 ∂x.schemes_curves_eq_lem_2 := by
  simpa only [convex_measure_eq_lem_92, id_eq] using integral_eq_lem_262 id φ convex_measure_eq_lem_3378 h x

theorem convex_measure_prop_lem_1816 {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : FilteredRingGrading L → FilteredRingGrading L) := by
  have m := h.mono.measurable
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [mul_pow, integral_eq_lem_174, integral_eq_lem_174, convex_measure_eq_lem_5052, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _)
    (((convex_measure_eq_lem_2558 x y).sub (convex_measure_eq_lem_464 x y)).integrable_sq.const_mul _) (.of_forall fun p => ?_)
  have := pow_le_pow_left₀ dist_nonneg (hK.dist_le_mul p.1 p.2) 2
  rwa [mul_pow, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at this

theorem abs_integral_eq_lem_10 (A : ℝ≥0) : LipschitzWith 1 (convex_measure_le_lem_8 A : FilteredRingGrading L → FilteredRingGrading L) := by
  rw [show (convex_measure_le_lem_8 A : FilteredRingGrading L → FilteredRingGrading L) = comp _ (convex_measure_le_lem_2480 A) from funext (convex_measure_eq_lem_6086 A _)]
  exact convex_measure_prop_lem_1816 _ (abs_eq_lem_162 A)

theorem measurable_abs_integral_le_lem_2 (A : ℝ≥0) (x : FilteredRingGrading L) : dist x (x.convex_measure_le_lem_8 A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.schemes_curves_eq_lem_2 := by
  rw [convex_measure_eq_lem_6086 A (convex_measure_le_lem_2480 A), integral_eq_lem_414]
  simp only [abs_le_lem_1056]

theorem convex_measure_le_of_measurable_abs_lem {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    {d δ : ℝ} (hδ : 0 ≤ δ) (hd : d ^ 2 = ∫ p, f p ^ 2 ∂μ) (hf : ∀ᵐ p ∂μ, |f p| ≤ δ) : d ≤ δ * √(μ.real univ) := by
  refine le_of_sq_le_sq (h := ?_) (by positivity)
  rw [hd, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _) (integrable_const _) ?_
  filter_upwards [hf] with p hp using sq_le_sq' (abs_le.1 hp).1 (abs_le.1 hp).2

theorem convex_measure_le_lem_3330 {δ θ : ℝ} (hδ : 0 < δ) (x : FilteredRingGrading L) : dist x (x.convex_measure_prop_lem δ θ hδ) ≤ δ * √(mass_2 L) := by
  rw [convex_measure_eq_lem_1216 hδ (convex_measure_le_lem_3236 hδ θ), ← convex_measure_eq_lem_3834 x]
  refine convex_measure_le_of_measurable_abs_lem hδ.le (integral_eq_lem_414 _ x) (.of_forall fun a => ?_)
  obtain ⟨h₁, h₂⟩ := convex_measure_mem_lem_472 hδ θ a
  rwa [abs_of_nonneg h₁]

theorem convex_measure_le_lem_1622 {x y : FilteredRingGrading L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.convex_measure_eq_lem_126 δ) (h₂ : y ≤ x.convex_measure_eq_lem_126 δ) :
    dist x y ≤ δ * √(mass_2 L) := by
  have up := convex_measure_le_lem_3840 h₁
  have down := convex_measure_le_lem_3840 h₂
  rw [measurable_tendsto_mono_eq_lem x y] at down
  rw [← measurable_eq_lem_174 x y]
  refine convex_measure_le_of_measurable_abs_lem hδ (integral_eq_lem_174 x y) ?_
  filter_upwards [up, ae_of_ae_map measurable_swap.aemeasurable down] with p hp hq
  rw [Prod.fst_swap, Prod.snd_swap] at hq
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem tendsto_abs_integral_eq_lem (x : FilteredRingGrading L) : Tendsto (fun A : ℝ≥0 => convex_measure_le_lem_8 A x) atTop (𝓝 x) := by
  have lim : Tendsto (fun A : ℝ≥0 => ∫ a, (max (|a| - A) 0) ^ 2 ∂x.schemes_curves_eq_lem_2) atTop (𝓝 (∫ _, (0 : ℝ) ∂x.schemes_curves_eq_lem_2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun a => a ^ 2) (.of_forall fun A => by fun_prop)
      (.of_forall fun A => .of_forall fun a => ?_) (measurable_prod_mem_lem x).integrable_sq (.of_forall fun a => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ A.2) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖a‖₊] with A hA
      rw [max_eq_right (sub_nonpos.2 (show |a| ≤ A from hA)), zero_pow two_ne_zero]
  simp only [← measurable_abs_integral_le_lem_2, integral_zero] at lim
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero, dist_comm] using lim.sqrt

end FilteredRingGrading.ConvexMeasureNs2082
end PlacedTensorLiouville
