module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart27
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1630

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureOneNs
universe u
open CoreArithmeticNs3666 FilteredRingGrading

section One
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem integrable_norm_integral_eq_lem (x : FilteredRingGrading L) : Integrable (fun a : ℝ => ‖a‖ ^ 2) x.schemes_curves_eq_lem_2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using (measurable_prod_mem_lem x).integrable_sq

theorem integral_eq_lem_436 (A : ℝ≥0) (x : FilteredRingGrading L) : dist x (x.convex_measure_le_lem_8 A) ^ 2 = ∫ a, IsSumPrimeExistsPred2 A a ∂x.schemes_curves_eq_lem_2 := measurable_abs_integral_le_lem_2 A x

theorem convex_measure_eq_lem_582 {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) (x : FilteredRingGrading L) : (comp φ h x).schemes_curves_eq_lem_2 = x.schemes_curves_eq_lem_2.map φ := by
  have hm := h.mono.measurable
  rw [schemes_curves_eq_lem_2, convex_measure_eq_lem_5052, ← convex_measure_eq_lem_5260 x x, Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map hm measurable_fst]
  rfl

theorem convex_measure_le_of_abs_lem_34 {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) {K : ℝ≥0} (hK : ∀ a, |φ a| ≤ K * (1 + |a|)) (A : ℝ≥0)
    (x : FilteredRingGrading L) : dist (comp φ h x) ((comp φ h x).convex_measure_le_lem_8 (K * (1 + A))) ≤ K * dist x (x.convex_measure_le_lem_8 A) := by
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [mul_pow, integral_eq_lem_436, integral_eq_lem_436, convex_measure_eq_lem_582,
    integral_map h.mono.measurable.aemeasurable (cont_measurable_norm_le_lem _).aestronglyMeasurable, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun a => sq_nonneg _)
    ((integrable_prop_of_norm_lem_2 (integrable_norm_integral_eq_lem x) A).const_mul _) (ae_of_all _ fun a => ?_)
  simp only [IsSumPrimeExistsPred2, ← mul_pow, Real.norm_eq_abs]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
  have := mul_le_mul_of_nonneg_left (le_max_left (|a| - A) 0) K.coe_nonneg
  push_cast
  linarith [hK a]

theorem convex_measure_eq_lem_5804 {x : FilteredRingGrading L} {R : ℝ} (h₁ : const (-R) ≤ x) (h₂ : x ≤ const R) : ConvexMeasureNs78 x R :=
  convex_measure_iff_lem_36.2 ⟨h₁, h₂⟩

theorem convex_measure_eq_lem_7386 {x y : FilteredRingGrading L} {R R' : ℝ} (hx : ConvexMeasureNs78 x R) (hy : ConvexMeasureNs78 y R') : ConvexMeasureNs78 (x ⊞₂ y) (R + R') := by
  have sum : ∀ c d : ℝ, (const c : FilteredRingGrading L) ⊞₂ const d = const (c + d) := fun c d => by
    rw [convex_measure_eq_lem_4738, ← convex_measure_eq_lem_6068, convex_measure_eq_lem_364, convex_measure_eq_lem_6068]
  refine convex_measure_eq_lem_5804 ?_ ?_
  · rw [neg_add, ← sum]; exact matrix_linear_subset_lem_60 (convex_measure_iff_lem_36.1 hx).1 (convex_measure_iff_lem_36.1 hy).1
  · rw [← sum]; exact matrix_linear_subset_lem_60 (convex_measure_iff_lem_36.1 hx).2 (convex_measure_iff_lem_36.1 hy).2

end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CoreArithmeticExtendNs4 (L i)] {x y : ∀ i, FilteredRingGrading (L i)}

def TensorLiouvilleNs82 (𝒰 : Ultrafilter I) (x : ∀ i, FilteredRingGrading (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).convex_measure_le_lem_8 A) ≤ ε

namespace TensorLiouvilleNs82

theorem convex_measure_le_lem_4340 {R : ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), ConvexMeasureNs78 (x i) R) : TensorLiouvilleNs82 𝒰 x :=
  fun _ hε => ⟨R.toNNReal, h.mono fun _ hi => by
    rw [(hi.mono (Real.le_coe_toNNReal R)).convex_measure_le_lem_2782, dist_self]; exact hε.le⟩

theorem tensor_liouville_prop_lem_4 (h : ∀ ε > 0, ∃ y, TensorLiouvilleNs82 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) : TensorLiouvilleNs82 𝒰 x := by
  intro ε hε
  obtain ⟨y, hy, sum_ne_zero_of_abs_lem⟩ := h (ε / 4) (by positivity)
  obtain ⟨A, hA⟩ := hy (ε / 4) (by positivity)
  refine ⟨A, (sum_ne_zero_of_abs_lem.and hA).mono fun i hi => ?_⟩
  linarith [convex_measure_le_lem_3614 (x := x i) (convex_measure_prop_lem_1338 (y i) A), dist_triangle (x i) (y i) ((y i).convex_measure_le_lem_8 A),
    hi.1, hi.2]

theorem congr (hx : TensorLiouvilleNs82 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : TensorLiouvilleNs82 𝒰 y :=
  fun ε hε => (hx ε hε).imp fun _ hA => (hA.and h).mono fun _ hi => hi.2 ▸ hi.1

theorem convex_measure_ne_zero_lem_122 {L' : I → Type u} [∀ i, CoreArithmeticExtendNs4 (L' i)] {x' : ∀ i, FilteredRingGrading (L' i)} (hx : TensorLiouvilleNs82 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).schemes_curves_eq_lem_2 = (x i).schemes_curves_eq_lem_2) : TensorLiouvilleNs82 𝒰 x' := fun ε hε =>
  (hx ε hε).imp fun A hA => (hA.and h).mono fun i hi => le_trans (le_of_eq <|
    (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [measurable_abs_integral_le_lem_2, measurable_abs_integral_le_lem_2, hi.2])) hi.1

theorem tensor_liouville_prop_lem_118 {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).schemes_curves_eq_lem_2 = μ) : TensorLiouvilleNs82 𝒰 x := by
  obtain ⟨j, hj⟩ := h.exists
  intro ε hε
  obtain ⟨A, hA⟩ := (Metric.tendsto_nhds.1 (tendsto_abs_integral_eq_lem (x j)) ε hε).exists
  refine ⟨A, h.mono fun i hi => le_trans (le_of_eq ?_) (dist_comm (x j) _ ▸ hA).le⟩
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [measurable_abs_integral_le_lem_2, measurable_abs_integral_le_lem_2, hi, hj])

theorem CoreArithmeticStruct82 {ι : Type*} (s : Finset ι) {z : ι → ∀ i, FilteredRingGrading (L i)} (h : ∀ k ∈ s, TensorLiouvilleNs82 𝒰 (z k)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ s, dist (z k i) ((z k i).convex_measure_le_lem_8 A) ≤ ε := by
  choose! A hA using fun k hk => h k hk (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun k hk => (hA k hk).mono fun i hi => ?_⟩
  linarith [convex_measure_iff_lem_112 (z k i) (Finset.le_sup (f := A) hk)]

theorem mvpoly_poly_eq_lem_28 (hx : TensorLiouvilleNs82 𝒰 x) (hy : TensorLiouvilleNs82 𝒰 y) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I),
    dist (x i) ((x i).convex_measure_le_lem_8 A) ≤ ε ∧ dist (y i) ((y i).convex_measure_le_lem_8 A) ≤ ε := by
  obtain ⟨A, hA⟩ := CoreArithmeticStruct82 Finset.univ (z := fun b : Bool => if b then x else y)
    (fun b _ => by cases b; exacts [hy, hx]) hε
  exact ⟨A, hA.mono fun i hi => ⟨hi true (Finset.mem_univ _), hi false (Finset.mem_univ _)⟩⟩

theorem comp (hx : TensorLiouvilleNs82 𝒰 x) {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) : TensorLiouvilleNs82 𝒰 fun i => (x i).comp φ h := by
  obtain ⟨C, hC⟩ := h.abelian_heights_le_lem_190
  have hK : ∀ a, |φ a| ≤ C.toNNReal * (1 + |a|) := fun a =>
    (hC a).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (by positivity))
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (C.toNNReal + 1)) (by positivity)
  refine ⟨_, hA.mono fun i hi => (convex_measure_le_of_abs_lem_34 h hK A (x i)).trans ?_⟩
  rw [le_div_iff₀ (by positivity)] at hi
  nlinarith [dist_nonneg (x := x i) (y := (x i).convex_measure_le_lem_8 A)]

theorem box (hx : TensorLiouvilleNs82 𝒰 x) (hy : TensorLiouvilleNs82 𝒰 y) : TensorLiouvilleNs82 𝒰 fun i => x i ⊞₂ y i := by
  refine tensor_liouville_prop_lem_4 fun ε hε => ?_
  obtain ⟨A, hA⟩ := hx.mvpoly_poly_eq_lem_28 hy (half_pos hε)
  refine ⟨fun i => (x i).convex_measure_le_lem_8 A ⊞₂ (y i).convex_measure_le_lem_8 A, convex_measure_le_lem_4340 (.of_forall fun i =>
    convex_measure_eq_lem_7386 (convex_measure_prop_lem_1338 _ A) (convex_measure_prop_lem_1338 _ A)), hA.mono fun i hi => (convex_measure_eq_lem_7224 _ _ _ _).trans ?_⟩
  linarith [hi.1, hi.2]

end TensorLiouvilleNs82
end PlacedTensorLiouville.ConvexMeasureOneNs
