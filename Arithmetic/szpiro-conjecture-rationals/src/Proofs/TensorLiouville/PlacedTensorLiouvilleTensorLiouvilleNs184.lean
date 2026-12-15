module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTendsto26
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

structure TensorLiouvilleNs184 {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) where
  val : ∀ i, X i
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (val i) (o i) ≤ C
namespace TensorLiouvilleNs184
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}
def tendstoAbsDef (x y : TensorLiouvilleNs184 𝒰 X o s) : ℝ := tendstoDef_26 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
private theorem tendsto_abs_eq_lem_2 (x y : TensorLiouvilleNs184 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (tendstoAbsDef x y)) := by
  obtain ⟨C, hC⟩ := x.bdd
  obtain ⟨D, hD⟩ := y.bdd
  refine tendsto_eq_lem_214 𝒰 (C := C + D) ((hC.and hD).mono fun i hi => ?_)
  rw [abs_of_nonneg (by positivity)]
  calc |s i| * dist (x.val i) (y.val i) ≤ |s i| * (dist (x.val i) (o i) + dist (y.val i) (o i)) := by
        gcongr; exact dist_triangle_right _ _ _
    _ ≤ C + D := by rw [mul_add]; exact add_le_add hi.1 hi.2
theorem tensor_liouville_eq_zero_lem_20 (x : TensorLiouvilleNs184 𝒰 X o s) : tendstoAbsDef x x = 0 := by simp [tendstoAbsDef]
theorem tensor_liouville_le_lem_230 (x y : TensorLiouvilleNs184 𝒰 X o s) : tendstoAbsDef x y = tendstoAbsDef y x := by simp only [tendstoAbsDef, dist_comm]
theorem tensor_liouville_le_lem_96 (x y z : TensorLiouvilleNs184 𝒰 X o s) : tendstoAbsDef x z ≤ tendstoAbsDef x y + tendstoAbsDef y z := by
  refine le_of_tendsto_of_tendsto' (tendsto_abs_eq_lem_2 x z) ((tendsto_abs_eq_lem_2 x y).add (tendsto_abs_eq_lem_2 y z)) fun i => ?_
  rw [← mul_add]
  gcongr
  exact dist_triangle _ _ _
end TensorLiouvilleNs184
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) : PseudoMetricSpace (TensorLiouvilleNs184 𝒰 X o s) where
  dist x y := tendstoDef_26 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
  dist_self := TensorLiouvilleNs184.tensor_liouville_eq_zero_lem_20
  dist_comm := TensorLiouvilleNs184.tensor_liouville_le_lem_230
  dist_triangle := TensorLiouvilleNs184.tensor_liouville_le_lem_96
abbrev TensorLiouvilleNs162 {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) := SeparationQuotient (TensorLiouvilleNs184 𝒰 X o s)
namespace TensorLiouvilleNs162
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
abbrev mk (x : TensorLiouvilleNs184 𝒰 X o s) : TensorLiouvilleNs162 𝒰 X o s := SeparationQuotient.mk x
theorem abs_eq_lem_18 (x y : TensorLiouvilleNs184 𝒰 X o s) :
    dist (mk x) (mk y) = tendstoDef_26 𝒰 fun i => |s i| * dist (x.val i) (y.val i) := SeparationQuotient.dist_mk x y
end TensorLiouvilleNs162

end PlacedTensorLiouville
