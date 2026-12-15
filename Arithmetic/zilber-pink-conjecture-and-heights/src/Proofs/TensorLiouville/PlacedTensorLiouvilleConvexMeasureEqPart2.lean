module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs184Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbelianHeightsMemPart2
import Proofs.TensorLiouville.TensorLiouvilleNs138TendstoEq128Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    [∀ i, CoreArithmeticNs176 (X i)] (o : ∀ i, X i) (s : I → ℝ) : CoreArithmeticNs176 (TensorLiouvilleNs162 𝒰 X o s) :=
  TensorLiouvilleNs138.tensor_liouville_prop_lem_148
namespace TensorLiouvilleNs162
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, MetricSpace (Y i)] {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
theorem convex_measure_eq_lem_2872 (f : ∀ i, X i → Y i) (K : ℝ≥0) (hf : ∀ i, LipschitzWith K (f i))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : TensorLiouvilleNs162 𝒰 X o s → TensorLiouvilleNs162 𝒰 Y o' s, LipschitzWith K F ∧
      ∀ (x : TensorLiouvilleNs184 𝒰 X o s) (y : TensorLiouvilleNs184 𝒰 Y o' s), (∀ i, y.val i = f i (x.val i)) →
        F (mk x) = mk y := by
  have hf' : ∀ᶠ i in (𝒰 : Filter I), ∀ a b,
      |s i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b) :=
    Eventually.of_forall fun i a b => by
      calc |s i| * dist (f i a) (f i b) ≤ |s i| * (K * dist a b) :=
            mul_le_mul_of_nonneg_left ((hf i).dist_le_mul a b) (abs_nonneg _)
        _ = K * (|s i| * dist a b) := by ring
  obtain ⟨F, hF, -, artin_galois_eq_lem_782⟩ := TensorLiouvilleNs138.tensor_liouville_eventually_of_abs_lem f K hf' ho
  exact ⟨F, hF, fun x y hxy => artin_galois_eq_lem_782 x y (Eventually.of_forall hxy)⟩
theorem tensor_liouville_eq_lem_432 [∀ i, CoreArithmeticNs176 (X i)] (x y z : TensorLiouvilleNs184 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = CoreArithmeticNs176.polynomial_rings_eq_lem_2166 (x.val i) (y.val i) t) :
    CoreArithmeticNs176.polynomial_rings_eq_lem_2166 (mk x) (mk y) t = mk z :=
  (TensorLiouvilleNs138.core_arithmetic_eq_lem_12316 ht fun p => TensorLiouvilleNs138.tensor_liouville_le_lem_30 x y z ht h p).symm
theorem tendsto_surj_abs_eq_lem : Function.Surjective (mk : TensorLiouvilleNs184 𝒰 X o s → TensorLiouvilleNs162 𝒰 X o s) :=
  SeparationQuotient.surjective_mk
theorem tendsto_eq_lem_554 (x y : TensorLiouvilleNs184 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (dist (mk x) (mk y))) :=
  TensorLiouvilleNs138.tendsto_eq_lem_554 x y
theorem tendsto_abs_iff_lem {x y : TensorLiouvilleNs184 𝒰 X o s} :
    mk x = mk y ↔ Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 0) :=
  TensorLiouvilleNs138.tendsto_abs_iff_lem
theorem abs_eventually_lem {x y : TensorLiouvilleNs184 𝒰 X o s} (h : ∀ᶠ i in (𝒰 : Filter I), x.val i = y.val i) :
    mk x = mk y :=
  TensorLiouvilleNs138.abs_eventually_lem h
theorem tensor_liouville_eventually_of_abs_lem {s' : I → ℝ} (f : ∀ i, X i → Y i) (K : ℝ≥0)
    (hf : ∀ᶠ i in (𝒰 : Filter I), ∀ a b, |s' i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s' i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : TensorLiouvilleNs162 𝒰 X o s → TensorLiouvilleNs162 𝒰 Y o' s', LipschitzWith K F ∧
      (∀ x : TensorLiouvilleNs184 𝒰 X o s, ∃ y : TensorLiouvilleNs184 𝒰 Y o' s', ∀ i, y.val i = f i (x.val i)) ∧
      ∀ (x : TensorLiouvilleNs184 𝒰 X o s) (y : TensorLiouvilleNs184 𝒰 Y o' s'),
        (∀ᶠ i in (𝒰 : Filter I), y.val i = f i (x.val i)) → F (mk x) = mk y :=
  TensorLiouvilleNs138.tensor_liouville_eventually_of_abs_lem f K hf ho
theorem convex_measure_le_lem_3732 [∀ i, CoreArithmeticNs176 (X i)] (x y : TensorLiouvilleNs184 𝒰 X o s) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : TensorLiouvilleNs184 𝒰 X o s, ∀ i, z.val i = CoreArithmeticNs176.polynomial_rings_eq_lem_2166 (x.val i) (y.val i) t :=
  TensorLiouvilleNs138.convex_measure_le_lem_3732 x y ht
end TensorLiouvilleNs162

end PlacedTensorLiouville
