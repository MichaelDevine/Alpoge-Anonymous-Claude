module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
import Proofs.ConvexMeasure.ConvexMeasureOneNsOneMeasurableIntegralEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

open CoreArithmeticNs3666
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CoreArithmeticExtendNs4 (L i)] {N : Type u}
  [CoreArithmeticExtendNs4 N]
def FilteredRingGrading.TensorLiouvilleNs82 (𝒰 : Ultrafilter I) (x : ∀ i, FilteredRingGrading (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).convex_measure_le_lem_8 A) ≤ ε
namespace CoreArithmeticExtendNs4.TensorLiouvilleNs12
variable (U : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L N)
theorem tensor_liouville_mem_lem_34 {x : ∀ i, FilteredRingGrading (L i)} (h : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) :
    ConvexMeasureRingNs fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b :=
  ConvexMeasureOneNs.convex_measure_eq_lem_472 U h
open Classical in
def convexMeasureDef_2 (x : ∀ i, FilteredRingGrading (L i)) : FilteredRingGrading N :=
  if h : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x then
    FilteredRingGrading.convexMeasureDef_16 (fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b) (U.tensor_liouville_mem_lem_34 h)
  else 0
variable {x y : ∀ i, FilteredRingGrading (L i)}
theorem tensor_liouville_mem_lem_18 (h : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) (a : ℝ) :
    (U.convexMeasureDef_2 x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  rw [convexMeasureDef_2, dif_pos h]
private theorem tensor_liouville_eq_lem_832 (h : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) : ConvexMeasureOneNs.TensorLiouvilleNs88 U x (U.convexMeasureDef_2 x) :=
  ⟨h, U.tensor_liouville_mem_lem_18 h⟩
private theorem artin_galois_eventually_lem_6 {z : FilteredRingGrading N} (h : ConvexMeasureOneNs.TensorLiouvilleNs88 U x z) :
    FilteredRingGrading.TensorLiouvilleNs82 𝒰 x ∧ U.convexMeasureDef_2 x = z :=
  ⟨h.tensor_liouville_eq_lem_620, (U.tensor_liouville_eq_lem_832 h.tensor_liouville_eq_lem_620).convex_measure_mem_lem_14 h⟩
theorem artin_galois_eventually_lem_74 (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : U.convexMeasureDef_2 x = U.convexMeasureDef_2 y := by
  by_cases hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x
  · exact (U.artin_galois_eventually_lem_6 ((U.tensor_liouville_eq_lem_832 hx).congr h)).2.symm
  · have hy : ¬FilteredRingGrading.TensorLiouvilleNs82 𝒰 y := fun hy => hx (ConvexMeasureOneNs.TensorLiouvilleNs82.congr hy (h.mono fun _ => Eq.symm))
    rw [convexMeasureDef_2, convexMeasureDef_2, dif_neg hx, dif_neg hy]
theorem tendsto_eq_lem_540 (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) (hy : FilteredRingGrading.TensorLiouvilleNs82 𝒰 y) :
    Tendsto (fun i => tensorLiouvilleDef_126 (x i) (y i)) 𝒰 (𝓝 (tensorLiouvilleDef_126 (U.convexMeasureDef_2 x) (U.convexMeasureDef_2 y))) :=
  (U.tensor_liouville_eq_lem_832 hx).tendsto_eq_lem_540 (U.tensor_liouville_eq_lem_832 hy)
theorem tendsto_eq_lem_554 (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) (hy : FilteredRingGrading.TensorLiouvilleNs82 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.convexMeasureDef_2 x) (U.convexMeasureDef_2 y))) :=
  (U.tensor_liouville_eq_lem_832 hx).tendsto_eq_lem_554 (U.tensor_liouville_eq_lem_832 hy)
theorem tendsto_eq_lem_524 (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) :
    Tendsto (fun i => norm_integral_eq_of_measurable_lem (x i)) 𝒰 (𝓝 (norm_integral_eq_of_measurable_lem (U.convexMeasureDef_2 x))) :=
  (U.tensor_liouville_eq_lem_832 hx).tendsto_eq_lem_524
theorem tendsto_eventually_lem_26 (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) : Tendsto (fun i => (x i).integrable_integral_eq_of_tendsto_lem) 𝒰 (𝓝 (U.convexMeasureDef_2 x).integrable_integral_eq_of_tendsto_lem) :=
  (U.tensor_liouville_eq_lem_832 hx).tendsto_eventually_lem_26
theorem _root_.PlacedTensorLiouville.FilteredRingGrading.TensorLiouvilleNs82.convex_measure_prop_lem_4 (A : ℝ≥0)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x i).convex_measure_le_lem_8 A = x i) : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x :=
  fun ε hε => ⟨A, h.mono fun i hi => by rw [hi, dist_self]; exact hε.le⟩
theorem _root_.PlacedTensorLiouville.FilteredRingGrading.TensorLiouvilleNs82.tensor_liouville_prop_lem_4
    (h : ∀ ε > 0, ∃ y, FilteredRingGrading.TensorLiouvilleNs82 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) :
    FilteredRingGrading.TensorLiouvilleNs82 𝒰 x :=
  ConvexMeasureOneNs.TensorLiouvilleNs82.tensor_liouville_prop_lem_4 h
theorem _root_.PlacedTensorLiouville.FilteredRingGrading.TensorLiouvilleNs82.convex_measure_ne_zero_lem_122 {L' : I → Type u} [∀ i, CoreArithmeticExtendNs4 (L' i)] {x' : ∀ i, FilteredRingGrading (L' i)}
    (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).schemes_curves_eq_lem_2 = (x i).schemes_curves_eq_lem_2) : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x' :=
  ConvexMeasureOneNs.TensorLiouvilleNs82.convex_measure_ne_zero_lem_122 hx h
theorem _root_.PlacedTensorLiouville.FilteredRingGrading.TensorLiouvilleNs82.tensor_liouville_prop_lem_118 {μ : Measure ℝ}
    (h : ∀ᶠ i in (𝒰 : Filter I), (x i).schemes_curves_eq_lem_2 = μ) : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x :=
  ConvexMeasureOneNs.TensorLiouvilleNs82.tensor_liouville_prop_lem_118 h
theorem tensor_liouville_eq_lem_670 (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) (hy : FilteredRingGrading.TensorLiouvilleNs82 𝒰 y) :
    FilteredRingGrading.TensorLiouvilleNs82 𝒰 (fun i => x i ⊞₂ y i) ∧ U.convexMeasureDef_2 (fun i => x i ⊞₂ y i) = U.convexMeasureDef_2 x ⊞₂ U.convexMeasureDef_2 y :=
  U.artin_galois_eventually_lem_6 ((U.tensor_liouville_eq_lem_832 hx).box (U.tensor_liouville_eq_lem_832 hy))
theorem convex_measure_eq_of_tendsto_lem_12 (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    FilteredRingGrading.TensorLiouvilleNs82 𝒰 (fun i => t i • x i) ∧ U.convexMeasureDef_2 (fun i => t i • x i) = τ • U.convexMeasureDef_2 x :=
  U.artin_galois_eventually_lem_6 ((U.tensor_liouville_eq_lem_832 hx).smul ht)
theorem tensor_liouville_eq_of_tendsto_lem_18 (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    FilteredRingGrading.TensorLiouvilleNs82 𝒰 (fun i => (x i).convex_measure_eq_lem_126 (c i)) ∧
      U.convexMeasureDef_2 (fun i => (x i).convex_measure_eq_lem_126 (c i)) = (U.convexMeasureDef_2 x).convex_measure_eq_lem_126 γ :=
  U.artin_galois_eventually_lem_6 ((U.tensor_liouville_eq_lem_832 hx).convex_measure_eq_lem_126 hc)
theorem tensor_liouville_eq_lem_94 (S : ∀ i, L i) :
    FilteredRingGrading.TensorLiouvilleNs82 𝒰 (fun i => FilteredRingGrading.propIndicator (S i)) ∧ U.convexMeasureDef_2 (fun i => FilteredRingGrading.propIndicator (S i)) = FilteredRingGrading.propIndicator (U.cls S) :=
  U.artin_galois_eventually_lem_6 (ConvexMeasureOneNs.TensorLiouvilleNs88.propIndicator U S)
theorem tendsto_eq_lem_6 (c : ℝ) : FilteredRingGrading.TensorLiouvilleNs82 𝒰 (fun i => (FilteredRingGrading.const c : FilteredRingGrading (L i))) ∧
    U.convexMeasureDef_2 (fun _ => FilteredRingGrading.const c) = FilteredRingGrading.const c :=
  U.artin_galois_eventually_lem_6 (ConvexMeasureOneNs.TensorLiouvilleNs88.const U c)
theorem tensor_liouville_eq_lem_176 (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) (A : ℝ≥0) :
    U.convexMeasureDef_2 (fun i => (x i).convex_measure_le_lem_8 A) = (U.convexMeasureDef_2 x).convex_measure_le_lem_8 A :=
  (U.artin_galois_eventually_lem_6 ((U.tensor_liouville_eq_lem_832 hx).convex_measure_le_lem_8 A)).2
theorem tensor_liouville_eq_lem_328 {L' : I → Type u} [∀ i, CoreArithmeticExtendNs4 (L' i)] {N' : Type u} [CoreArithmeticExtendNs4 N']
    (U' : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L' N') (f : ∀ i, L i →o L' i) (core_arithmetic_eq_lem_15176 : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N') (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) :
    FilteredRingGrading.convex_measure_prop_lem_10 F hV hT (U.convexMeasureDef_2 x) = U'.convexMeasureDef_2 fun i => FilteredRingGrading.convex_measure_prop_lem_10 (f i) (core_arithmetic_eq_lem_15176 i) (ht i) (x i) :=
  (U'.artin_galois_eventually_lem_6 ((U.tensor_liouville_eq_lem_832 hx).convex_measure_prop_lem_10 U' f core_arithmetic_eq_lem_15176 ht F hV hT hF)).2.symm
theorem tensor_liouville_eq_lem_200 {L₀ : Type*} [CoreArithmeticExtendNs4 L₀] (f : ∀ i, L₀ →o L i) (core_arithmetic_eq_lem_15176 : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : FilteredRingGrading L₀) :
    FilteredRingGrading.convex_measure_prop_lem_10 F hV hT z = U.convexMeasureDef_2 fun i => FilteredRingGrading.convex_measure_prop_lem_10 (f i) (core_arithmetic_eq_lem_15176 i) (ht i) z :=
  (U.artin_galois_eventually_lem_6 (ConvexMeasureOneNs.TensorLiouvilleNs88.matrix_linear_prop_of_mvpoly_poly_lem f core_arithmetic_eq_lem_15176 ht F hV hT hF z)).2.symm
theorem core_arithmetic_eq_lem_13310 (C : ℝ) (_h : ∀ i, mass_2 (L i) ≤ C) : ∃ lim : (∀ i, FilteredRingGrading (L i)) → FilteredRingGrading N,
    ∀ x y, (∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I),
        dist (x i) ((x i).convex_measure_le_lem_8 A) ≤ ε ∧ dist (y i) ((y i).convex_measure_le_lem_8 A) ≤ ε) →
      tensorLiouvilleDef_126 (lim x) (lim y) = tendstoDef_26 𝒰 (fun i => tensorLiouvilleDef_126 (x i) (y i)) ∧
        lim (fun i => x i ⊞₂ y i) = lim x ⊞₂ lim y ∧
      ∀ a, (lim x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  refine ⟨U.convexMeasureDef_2, fun x y h => ?_⟩
  have hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x := fun ε hε => (h ε hε).imp fun _ hA => hA.mono fun _ hi => hi.1
  have hy : FilteredRingGrading.TensorLiouvilleNs82 𝒰 y := fun ε hε => (h ε hε).imp fun _ hA => hA.mono fun _ hi => hi.2
  exact ⟨(tensor_liouville_eq_lem_350 (U.tendsto_eq_lem_540 hx hy)).symm, (U.tensor_liouville_eq_lem_670 hx hy).2, U.tensor_liouville_mem_lem_18 hx⟩
end CoreArithmeticExtendNs4.TensorLiouvilleNs12

end PlacedTensorLiouville
