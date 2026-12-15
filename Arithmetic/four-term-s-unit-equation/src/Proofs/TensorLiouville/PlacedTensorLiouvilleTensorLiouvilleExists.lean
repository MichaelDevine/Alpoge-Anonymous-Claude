module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleConvexMeasure2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart14
import Proofs.TensorLiouville.PlacedTensorLiouvilleLatticeConvexMeasureLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R]
open CoreArithmeticNs3666
theorem tensor_liouville_exists_lem_80 (M : ConvexMeasureNs826.{u} R) (V : M.F) {G : Type} [Group G] (a : ConvexMeasureNs1594 G M)
    (hV : ∀ g, a.convexMeasureDef_370 g V = V) : ∃ (C : ℕ → M.ConvexMeasureClassesNs) (𝒰 : Ultrafilter ℕ) (N : ConvexMeasureNs826.{u} R)
      (U : TensorLiouvilleNs12 𝒰 (fun i => (C i).matrixLinearDef_1292) N) (V' : N.F) (b : ConvexMeasureNs1594 G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      TensorLiouvilleNs98 (U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2) V V' ∧ (U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2).IsConvexMeasureLePred124 a b ∧
      (∀ g, b.convexMeasureDef_370 g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_772 ι ((U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2).convexMeasureDef_370 V)) (convexMeasureDef_772 ι V')
        ((U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2).matrixLinearDef_1292 ι S) := tensor_liouville_exists_lem_100 M V a hV
theorem TensorLiouvilleNs12.convex_measure_prop_lem_106 {M N : ConvexMeasureNs826.{u} R} {I : Type} {𝒰 : Ultrafilter I} {P : I → ConvexMeasureNs826.{u} R}
    (U : TensorLiouvilleNs12 𝒰 P N) (d : ∀ i, ConvexMeasureNs2184 M (P i)) {n n' : M.F}
    (h : ∀ᶠ i in (𝒰 : Filter I), FilteredRingGrading.ConvexMeasureShiftNs ((d i).convexMeasureDef_370 n) ((d i).convexMeasureDef_370 n')) :
    FilteredRingGrading.ConvexMeasureShiftNs ((U.core_arithmetic_le_of_poly_lem_2 d).convexMeasureDef_370 n) ((U.core_arithmetic_le_of_poly_lem_2 d).convexMeasureDef_370 n') := by
  rw [FilteredRingGrading.ConvexMeasureShiftNs, U.tensor_liouville_eq_lem_750, U.tensor_liouville_eq_lem_750, ← ((U.tensorLiouvilleDef_124 Unit).tensor_liouville_eq_lem_670 (TensorLiouvilleNs12.tensor_liouville_eq_lem_962 d n) (TensorLiouvilleNs12.tensor_liouville_eq_lem_962 d n')).2,
    (U.tensorLiouvilleDef_124 Unit).artin_galois_eventually_lem_74 (y := fun _ => FilteredRingGrading.const 0) h, ((U.tensorLiouvilleDef_124 Unit).tendsto_eq_lem_6 0).2, FilteredRingGrading.convex_measure_eq_lem_136]
theorem tensor_liouville_exists_lem_10 (M : ConvexMeasureNs826.{u} R) (V : M.F) {G : Type} [Group G] (a : ConvexMeasureNs1594 G M)
    (hV : ∀ g, a.convexMeasureDef_370 g V = V) : ∃ (N : ConvexMeasureNs826.{u} R) (d : ConvexMeasureNs2184 M N) (V' : N.F) (b : ConvexMeasureNs1594 G N),
      TensorLiouvilleNs98 d V V' ∧ d.IsConvexMeasureLePred124 a b ∧ (∀ g, b.convexMeasureDef_370 g V' = V') ∧
      (∀ n n' : M.F, FilteredRingGrading.ConvexMeasureShiftNs n n' → FilteredRingGrading.WittSubspacePointsNs4 n n' V → FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 n) (d.convexMeasureDef_370 n')) ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_772 ι (d.convexMeasureDef_370 V)) (convexMeasureDef_772 ι V') (d.matrixLinearDef_1292 ι S) := by
  obtain ⟨C, 𝒰, N, U, V', b, hC, -, h₁, h₂, h₃, h₄⟩ := tensor_liouville_exists_lem_80 M V a hV
  refine ⟨N, _, V', b, h₁, h₂, h₃, fun n n' h hk => U.convex_measure_prop_lem_106 _ (.of_forall fun i => ?_), h₄⟩
  refine (C i).convex_measure_prop_lem_1028 h fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [h.abs_subset_lem_22.2.1, h.abs_subset_lem_22.1, hk t]
def ConvexMeasureNs1594.triv (G : Type) [Group G] (M : ConvexMeasureNs826.{u} R) : ConvexMeasureNs1594 G M :=
  ⟨⟨fun _ => CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 _, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩
theorem tensor_liouville_exists_lem_64 (M : ConvexMeasureNs826.{u} R) (V : M.F) :
    ∃ (N : ConvexMeasureNs826.{u} R) (d : ConvexMeasureNs2184 M N) (V' : N.F), TensorLiouvilleNs98 d V V' :=
  let ⟨N, d, V', _, h, _⟩ := tensor_liouville_exists_lem_10 M V (ConvexMeasureNs1594.triv Unit M) fun _ => rfl
  ⟨N, d, V', h⟩
namespace TensorLiouvilleNs98
variable {M N : ConvexMeasureNs826.{u} R} {d : ConvexMeasureNs2184 M N} {V : M.F} {V' : N.F} (h : TensorLiouvilleNs98 d V V')
include h
theorem tensor_liouville_eq_lem_366 (x : M.F) (t : ℝ≥0) : d.convexMeasureDef_370 (x ⊞₂ t • V) = d.convexMeasureDef_370 x ⊞₂ t • d.convexMeasureDef_370 V := by
  rw [d.core_arithmetic_eq_lem_24402, d.core_arithmetic_eq_lem_14476]
  rw [d.core_arithmetic_eq_lem_14476, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, h.integral_eq_lem_164]
theorem tensor_liouville_eq_lem_672 (x y : M.F) : dist (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y) = ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  tendsto_nhds_unique (h.dist_eq x y) (tendsto_eq_lem_160 V x y)
theorem convex_measure_eq_lem_4656 {x y : M.F} (e : tensorLiouvilleDef_126 V (x ⊞₂ y) = tensorLiouvilleDef_126 V x + tensorLiouvilleDef_126 V y) : dist (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y) = dist x y := by
  have flat : ∀ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := fun t =>
    core_arithmetic_mem_lem_1168 (by simp only [convex_measure_eq_lem_1146, e, mul_add])
  simp only [h.tensor_liouville_eq_lem_672, flat, ciInf_const]
end TensorLiouvilleNs98
theorem ConvexMeasureClassesNs.convex_measure_eq_lem_4656 {M : ConvexMeasureNs826.{u} R} (C : M.ConvexMeasureClassesNs) {V x y : M.F}
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) (e : tensorLiouvilleDef_126 V (x ⊞₂ y) = tensorLiouvilleDef_126 V x + tensorLiouvilleDef_126 V y) :
    tensorLiouvilleDef_126 (C.convex_measure_eq_lem_2172 x) (C.convex_measure_eq_lem_2172 y) = tensorLiouvilleDef_126 x y := by
  have flat : ∀ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := fun t =>
    core_arithmetic_mem_lem_1168 (by simp only [convex_measure_eq_lem_1146, e, mul_add])
  have ge := C.convex_measure_le_lem_832 hC x y
  simp only [flat, ciInf_const] at ge
  have eq : dist (C.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) (C.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y) = dist x y :=
    le_antisymm (by simpa using C.core_arithmetic_le_of_poly_lem_2.convex_measure_le_lem_844.dist_le_mul x y) ge
  rw [← C.tensor_liouville_eq_lem_750, ← C.tensor_liouville_eq_lem_750, tensorLiouvilleDef_126, tensorLiouvilleDef_126, eq, C.core_arithmetic_le_of_poly_lem_2.convex_measure_eq_lem_6048, C.core_arithmetic_le_of_poly_lem_2.convex_measure_eq_lem_6048]
theorem tensor_liouville_eq_lem_138 {M : ConvexMeasureNs826.{u} R} {V x y : M.F} (e : tensorLiouvilleDef_126 V (x ⊞₂ y) = tensorLiouvilleDef_126 V x + tensorLiouvilleDef_126 V y) (t : ℝ≥0) :
    dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y :=
  core_arithmetic_mem_lem_1168 (by simp only [convex_measure_eq_lem_1146, e, mul_add])
end ConvexMeasureNs826

end PlacedTensorLiouville
