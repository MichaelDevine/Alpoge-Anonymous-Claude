module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart58
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1630Part2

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
  simpa [Real.norm_eq_abs, sq_abs] using (measurable_prod_mem_lem x).integrable_sq

theorem integral_eq_lem_436 (A : ℝ≥0) (x : FilteredRingGrading L) : dist x (x.convex_measure_le_lem_8 A) ^ 2 = ∫ a, IsSumPrimeExistsPred2 A a ∂x.schemes_curves_eq_lem_2 := by
  simpa [IsSumPrimeExistsPred2, Real.norm_eq_abs] using FilteredRingGrading.measurable_abs_integral_le_lem_2 A x

theorem convex_measure_eq_lem_582 {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) (x : FilteredRingGrading L) : (comp φ h x).schemes_curves_eq_lem_2 = x.schemes_curves_eq_lem_2.map φ := by
  have hφ : Measurable φ := h.mono.measurable
  simp only [FilteredRingGrading.schemes_curves_eq_lem_2]
  rw [convex_measure_eq_lem_5052 φ φ h h x x, Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map hφ measurable_fst]
  rfl

theorem convex_measure_le_of_abs_lem_34 {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) {K : ℝ≥0} (hK : ∀ a, |φ a| ≤ K * (1 + |a|))
    (A : ℝ≥0) (x : FilteredRingGrading L) :
    dist (comp φ h x) ((comp φ h x).convex_measure_le_lem_8 (K * (1 + A))) ≤ K * dist x (x.convex_measure_le_lem_8 A) := by
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, integral_eq_lem_436, integral_eq_lem_436, convex_measure_eq_lem_582, ← integral_const_mul,
    integral_map h.mono.measurable.aemeasurable (cont_measurable_norm_le_lem _).aestronglyMeasurable]
  refine integral_mono_of_nonneg (ae_of_all _ fun a => by simp only [IsSumPrimeExistsPred2]; positivity)
    ((integrable_prop_of_norm_lem_2 (integrable_norm_integral_eq_lem x) A).const_mul _) (ae_of_all _ fun a => ?_)
  simp only [IsSumPrimeExistsPred2, Real.norm_eq_abs, ← mul_pow]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
  push_cast
  nlinarith [hK a, mul_le_mul_of_nonneg_left (le_max_left (|a| - A) 0) K.coe_nonneg]

theorem convex_measure_eq_lem_5804 {x : FilteredRingGrading L} {R : ℝ} (h₁ : const (-R) ≤ x) (h₂ : x ≤ const R) : ConvexMeasureNs78 x R :=
  convex_measure_iff_lem_36.2 ⟨h₁, h₂⟩

theorem convex_measure_eq_lem_7386 {x y : FilteredRingGrading L} {R R' : ℝ} (hx : ConvexMeasureNs78 x R) (hy : ConvexMeasureNs78 y R') :
    ConvexMeasureNs78 (x ⊞₂ y) (R + R') := by
  obtain ⟨hx₁, hx₂⟩ := convex_measure_iff_lem_36.1 hx
  obtain ⟨hy₁, hy₂⟩ := convex_measure_iff_lem_36.1 hy
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · refine top_unique ((le_of_eq ?_).trans (matrix_linear_subset_lem_60 (L := L) hx₁ hy₁ a))
    rw [convex_measure_eq_lem_4738, convex_measure_eq_zero_lem_412, convex_measure_lt_lem_302 (by linarith)]
  · refine le_bot_iff.1 ((matrix_linear_subset_lem_60 (L := L) hx₂ hy₂ a).trans (le_of_eq ?_))
    rw [convex_measure_eq_lem_4738, convex_measure_eq_zero_lem_412, convex_measure_le_lem_886 (by linarith)]

end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CoreArithmeticExtendNs4 (L i)] {x y : ∀ i, FilteredRingGrading (L i)}

def TensorLiouvilleNs82 (𝒰 : Ultrafilter I) (x : ∀ i, FilteredRingGrading (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).convex_measure_le_lem_8 A) ≤ ε

namespace TensorLiouvilleNs82

theorem convex_measure_le_lem_4340 {R : ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), ConvexMeasureNs78 (x i) R) : TensorLiouvilleNs82 𝒰 x := by
  intro ε hε
  refine ⟨R.toNNReal, h.mono fun i hi => ?_⟩
  rw [(hi.mono (Real.le_coe_toNNReal R)).convex_measure_le_lem_2782, dist_self]
  exact hε.le

theorem tensor_liouville_prop_lem_4 (h : ∀ ε > 0, ∃ y, TensorLiouvilleNs82 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) :
    TensorLiouvilleNs82 𝒰 x := by
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := h (ε / 3) (by positivity)
  obtain ⟨A, hA⟩ := hy (ε / 3) (by positivity)
  refine ⟨A, (hxy.and hA).mono fun i ⟨h₁, h₂⟩ => ?_⟩
  have h₃ : dist ((y i).convex_measure_le_lem_8 A) ((x i).convex_measure_le_lem_8 A) ≤ dist (x i) (y i) := by
    simpa [dist_comm] using (abs_integral_eq_lem_10 (L := L i) A).dist_le_mul (y i) (x i)
  linarith [dist_triangle4 (x i) (y i) ((y i).convex_measure_le_lem_8 A) ((x i).convex_measure_le_lem_8 A)]

theorem congr (hx : TensorLiouvilleNs82 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : TensorLiouvilleNs82 𝒰 y := by
  intro ε hε
  obtain ⟨A, hA⟩ := hx ε hε
  exact ⟨A, (hA.and h).mono fun i ⟨h₁, h₂⟩ => h₂ ▸ h₁⟩

theorem convex_measure_ne_zero_lem_122 {L' : I → Type u} [∀ i, CoreArithmeticExtendNs4 (L' i)] {x' : ∀ i, FilteredRingGrading (L' i)} (hx : TensorLiouvilleNs82 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).schemes_curves_eq_lem_2 = (x i).schemes_curves_eq_lem_2) : TensorLiouvilleNs82 𝒰 x' := by
  intro ε hε
  obtain ⟨A, hA⟩ := hx ε hε
  refine ⟨A, (hA.and h).mono fun i ⟨h₁, h₂⟩ => Eq.trans_le ?_ h₁⟩
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, integral_eq_lem_436, integral_eq_lem_436, h₂]

theorem tensor_liouville_prop_lem_118 {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).schemes_curves_eq_lem_2 = μ) : TensorLiouvilleNs82 𝒰 x := by
  obtain ⟨i₀, hi₀⟩ := h.exists
  have hc : TensorLiouvilleNs82 𝒰 (L := fun _ => L i₀) fun _ => x i₀ := by
    intro ε hε
    obtain ⟨n, hn⟩ := ((tendsto_order.1 (tendsto_abs_integral_eq_lem_2 (x i₀))).2 ε hε).exists
    exact ⟨n, Eventually.of_forall fun _ => by simpa using hn.le⟩
  exact convex_measure_ne_zero_lem_122 hc (h.mono fun i hi => hi.trans hi₀.symm)

theorem CoreArithmeticStruct82 {ι : Type*} (s : Finset ι) {z : ι → ∀ i, FilteredRingGrading (L i)}
    (h : ∀ k ∈ s, TensorLiouvilleNs82 𝒰 (z k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ s, dist (z k i) ((z k i).convex_measure_le_lem_8 A) ≤ ε := by
  choose! A hA using fun k hk => h k hk (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun k hk => (hA k hk).mono fun i hi => ?_⟩
  linarith [convex_measure_iff_lem_112 (z k i) (Finset.le_sup (f := A) hk)]

theorem mvpoly_poly_eq_lem_28 (hx : TensorLiouvilleNs82 𝒰 x) (hy : TensorLiouvilleNs82 𝒰 y) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I),
    dist (x i) ((x i).convex_measure_le_lem_8 A) ≤ ε ∧ dist (y i) ((y i).convex_measure_le_lem_8 A) ≤ ε := by
  obtain ⟨A, hA⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨B, hB⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨max A B, (hA.and hB).mono fun i ⟨h₁, h₂⟩ => ⟨?_, ?_⟩⟩
  · linarith [convex_measure_iff_lem_112 (x i) (le_max_left A B)]
  · linarith [convex_measure_iff_lem_112 (y i) (le_max_right A B)]

theorem comp (hx : TensorLiouvilleNs82 𝒰 x) {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) : TensorLiouvilleNs82 𝒰 fun i => (x i).comp φ h := by
  obtain ⟨C, hC⟩ := h.abelian_heights_le_lem_190
  set K : ℝ≥0 := C.toNNReal
  have hK : ∀ a, |φ a| ≤ K * (1 + |a|) := fun a =>
    (hC a).trans (by gcongr; exact Real.le_coe_toNNReal C)
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (K + 1)) (by positivity)
  refine ⟨K * (1 + A), hA.mono fun i hi => (convex_measure_le_of_abs_lem_34 h hK A (x i)).trans ?_⟩
  have hq : ε / (K + 1) * (K + 1) = ε := div_mul_cancel₀ ε (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hi K.coe_nonneg,
    div_nonneg hε.le (by positivity : (0 : ℝ) ≤ K + 1)]

theorem box (hx : TensorLiouvilleNs82 𝒰 x) (hy : TensorLiouvilleNs82 𝒰 y) : TensorLiouvilleNs82 𝒰 fun i => x i ⊞₂ y i := by
  refine tensor_liouville_prop_lem_4 fun ε hε => ?_
  obtain ⟨A, hA⟩ := mvpoly_poly_eq_lem_28 hx hy (half_pos hε)
  refine ⟨fun i => (x i).convex_measure_le_lem_8 A ⊞₂ (y i).convex_measure_le_lem_8 A,
    convex_measure_le_lem_4340 (R := A + A) (Eventually.of_forall fun i =>
      convex_measure_eq_lem_7386 (convex_measure_prop_lem_1338 _ _) (convex_measure_prop_lem_1338 _ _)),
    hA.mono fun i ⟨h₁, h₂⟩ => (convex_measure_eq_lem_7224 _ _ _ _).trans (by linarith)⟩

end TensorLiouvilleNs82
end PlacedTensorLiouville.ConvexMeasureOneNs
