module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleConvexMeasure2Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart27
import Proofs.TensorLiouville.PlacedTensorLiouvilleLatticeConvexMeasureLePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R]
open CoreArithmeticNs3666

theorem tensor_liouville_eq_lem_138 {M : ConvexMeasureNs826.{u} R} {V x y : M.F} (e : tensorLiouvilleDef_126 V (x ⊞₂ y) = tensorLiouvilleDef_126 V x + tensorLiouvilleDef_126 V y)
    (t : ℝ≥0) :
    dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := by
  exact core_arithmetic_mem_lem_1168 (by simp only [convex_measure_eq_lem_1146, e, mul_add])

private theorem tensor_liouville_prop_lem_58 {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CoreArithmeticExtendNs4 (L i)]
    {N : Type u} [CoreArithmeticExtendNs4 N] (U : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L N) {x x' : ∀ i, FilteredRingGrading (L i)} (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x)
    (hx' : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x') (h : ∀ᶠ i in (𝒰 : Filter I), FilteredRingGrading.ConvexMeasureShiftNs (x i) (x' i)) :
    FilteredRingGrading.ConvexMeasureShiftNs (U.convexMeasureDef_2 x) (U.convexMeasureDef_2 x') := by
  classical
  let y : ∀ i, FilteredRingGrading (L i) := fun i => if FilteredRingGrading.ConvexMeasureShiftNs (x i) (x' i) then x i else 0
  let y' : ∀ i, FilteredRingGrading (L i) := fun i => if FilteredRingGrading.ConvexMeasureShiftNs (x i) (x' i) then x' i else 0
  have t : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun i hi => by simp [y, hi])
  have t' : Tendsto (fun i => dist (x' i) (y' i)) 𝒰 (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun i hi => by simp [y', hi])
  rw [U.tensor_liouville_eq_of_tendsto_lem_2 hx t, U.tensor_liouville_eq_of_tendsto_lem_2 hx' t']
  refine U.tensor_liouville_eq_lem_958 (hx.tensor_liouville_prop_of_tendsto_lem_4 t) fun i => ?_
  dsimp only [y, y']
  split_ifs with hi
  exacts [hi, CoreArithmeticNs3666.convex_measure_eq_lem_2852 0]

theorem tensor_liouville_exists_lem_80 (M : ConvexMeasureNs826.{u} R) (V : M.F) {G : Type} [Group G] (a : ConvexMeasureNs1594 G M)
    (hV : ∀ g, a.convexMeasureDef_370 g V = V) : ∃ (C : ℕ → M.ConvexMeasureClassesNs) (𝒰 : Ultrafilter ℕ) (N : ConvexMeasureNs826.{u} R)
      (U : TensorLiouvilleNs12 𝒰 (fun i => (C i).matrixLinearDef_1292) N) (V' : N.F) (b : ConvexMeasureNs1594 G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      TensorLiouvilleNs98 (U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2) V V' ∧ (U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2).IsConvexMeasureLePred124 a b ∧
      (∀ g, b.convexMeasureDef_370 g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι),
        FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_772 ι ((U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2).convexMeasureDef_370 V)) (convexMeasureDef_772 ι V')
        ((U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2).matrixLinearDef_1292 ι S) :=
  tensor_liouville_exists_lem_100 M V a hV

theorem TensorLiouvilleNs12.convex_measure_prop_lem_106 {M N : ConvexMeasureNs826.{u} R} {I : Type} {𝒰 : Ultrafilter I} {P : I → ConvexMeasureNs826.{u} R}
    (U : TensorLiouvilleNs12 𝒰 P N) (d : ∀ i, ConvexMeasureNs2184 M (P i)) {n n' : M.F}
    (h : ∀ᶠ i in (𝒰 : Filter I), FilteredRingGrading.ConvexMeasureShiftNs ((d i).convexMeasureDef_370 n) ((d i).convexMeasureDef_370 n')) :
    FilteredRingGrading.ConvexMeasureShiftNs ((U.core_arithmetic_le_of_poly_lem_2 d).convexMeasureDef_370 n) ((U.core_arithmetic_le_of_poly_lem_2 d).convexMeasureDef_370 n') := by
  rw [U.tensor_liouville_eq_lem_750, U.tensor_liouville_eq_lem_750]
  exact tensor_liouville_prop_lem_58 (U.tensorLiouvilleDef_124 Unit) (TensorLiouvilleNs12.tensor_liouville_eq_lem_962 (𝒰 := 𝒰) d n)
    (TensorLiouvilleNs12.tensor_liouville_eq_lem_962 (𝒰 := 𝒰) d n') h

theorem tensor_liouville_exists_lem_10 (M : ConvexMeasureNs826.{u} R) (V : M.F) {G : Type} [Group G] (a : ConvexMeasureNs1594 G M)
    (hV : ∀ g, a.convexMeasureDef_370 g V = V) : ∃ (N : ConvexMeasureNs826.{u} R) (d : ConvexMeasureNs2184 M N) (V' : N.F) (b : ConvexMeasureNs1594 G N),
      TensorLiouvilleNs98 d V V' ∧ d.IsConvexMeasureLePred124 a b ∧ (∀ g, b.convexMeasureDef_370 g V' = V') ∧
      (∀ n n' : M.F, FilteredRingGrading.ConvexMeasureShiftNs n n' → FilteredRingGrading.WittSubspacePointsNs4 n n' V → FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 n) (d.convexMeasureDef_370 n')) ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_772 ι (d.convexMeasureDef_370 V)) (convexMeasureDef_772 ι V') (d.matrixLinearDef_1292 ι S) := by
  obtain ⟨C, 𝒰, N, U, V', b, hC, -, hg, he, hb, hk⟩ := tensor_liouville_exists_lem_80 M V a hV
  refine ⟨N, U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2, V', b, hg, he, hb, fun n n' hn hn' => ?_, hk⟩
  refine U.convex_measure_prop_lem_106 _ (Filter.Eventually.of_forall fun i => ?_)
  rw [ConvexMeasureClassesNs.tensor_liouville_eq_lem_750, ConvexMeasureClassesNs.tensor_liouville_eq_lem_750]
  refine (C i).convex_measure_prop_lem_1028 hn fun j => ?_
  rcases hC i j with h | h | ⟨t, h⟩ <;> rw [h]
  exacts [hn.abs_subset_lem_22.2.1, hn.abs_subset_lem_22.1, hn' t]

def ConvexMeasureNs1594.triv (G : Type) [Group G] (M : ConvexMeasureNs826.{u} R) : ConvexMeasureNs1594 G M :=
  ⟨⟨fun _ => CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 _, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩

theorem tensor_liouville_exists_lem_64 (M : ConvexMeasureNs826.{u} R) (V : M.F) :
    ∃ (N : ConvexMeasureNs826.{u} R) (d : ConvexMeasureNs2184 M N) (V' : N.F), TensorLiouvilleNs98 d V V' := by
  obtain ⟨N, d, V', -, h, -⟩ := tensor_liouville_exists_lem_10 M V (ConvexMeasureNs1594.triv Unit M) fun _ => rfl
  exact ⟨N, d, V', h⟩

namespace TensorLiouvilleNs98
variable {M N : ConvexMeasureNs826.{u} R} {d : ConvexMeasureNs2184 M N} {V : M.F} {V' : N.F} (h : TensorLiouvilleNs98 d V V')
include h

theorem tensor_liouville_eq_lem_366 (x : M.F) (t : ℝ≥0) : d.convexMeasureDef_370 (x ⊞₂ t • V) = d.convexMeasureDef_370 x ⊞₂ t • d.convexMeasureDef_370 V := by
  have hs : tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 (t • V)) = tensorLiouvilleDef_126 x (t • V) := by
    rw [d.core_arithmetic_eq_lem_14476, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, h.integral_eq_lem_164]
  rw [d.core_arithmetic_eq_lem_24402 hs, d.core_arithmetic_eq_lem_14476]

theorem tensor_liouville_eq_lem_672 (x y : M.F) :
    dist (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y) = ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  tendsto_nhds_unique (h.dist_eq x y) (tendsto_eq_lem_160 V x y)

theorem convex_measure_eq_lem_4656 {x y : M.F} (e : tensorLiouvilleDef_126 V (x ⊞₂ y) = tensorLiouvilleDef_126 V x + tensorLiouvilleDef_126 V y) :
    dist (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y) = dist x y := by
  rw [h.tensor_liouville_eq_lem_672]
  simp only [tensor_liouville_eq_lem_138 e, ciInf_const]
end TensorLiouvilleNs98

theorem ConvexMeasureClassesNs.convex_measure_eq_lem_4656 {M : ConvexMeasureNs826.{u} R} (C : M.ConvexMeasureClassesNs) {V x y : M.F}
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
    (e : tensorLiouvilleDef_126 V (x ⊞₂ y) = tensorLiouvilleDef_126 V x + tensorLiouvilleDef_126 V y) :
    tensorLiouvilleDef_126 (C.convex_measure_eq_lem_2172 x) (C.convex_measure_eq_lem_2172 y) = tensorLiouvilleDef_126 x y := by
  have h1 := C.convex_measure_le_lem_832 hC x y
  simp only [tensor_liouville_eq_lem_138 e, ciInf_const] at h1
  have h2 := C.core_arithmetic_le_of_poly_lem_2.convex_measure_le_lem_844.dist_le_mul x y
  have n1 := C.core_arithmetic_le_of_poly_lem_2.convex_measure_eq_lem_6048 x
  have polynomial_rings_not_lem_24 := C.core_arithmetic_le_of_poly_lem_2.convex_measure_eq_lem_6048 y
  simp only [ConvexMeasureClassesNs.tensor_liouville_eq_lem_750, NNReal.coe_one, one_mul] at h2 n1 polynomial_rings_not_lem_24
  simp only [tensorLiouvilleDef_126, n1, polynomial_rings_not_lem_24, le_antisymm h2 h1]
end ConvexMeasureNs826

end PlacedTensorLiouville
