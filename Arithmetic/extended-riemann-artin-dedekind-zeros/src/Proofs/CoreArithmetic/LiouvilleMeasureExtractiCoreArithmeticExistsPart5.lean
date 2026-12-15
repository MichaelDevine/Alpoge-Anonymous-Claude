module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiAuxMove
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiContextConvexMeasure1378Part2
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouvilleEq
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticMemPart2
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiConvexMeasureEqPart2
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticEqPart7

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

theorem core_arithmetic_exists_lem_1386 (C : MinimalFlatLiouvilleBundle) (Z : TensorLiouvilleNs128 C.F) :
    ∃ Δ, PolynomialRingsNs2322 ConvexMeasureNs406.Chain2 (convexMeasureDef_412 Z.F) Δ := by
  refine tensor_liouville_exists_of_prime_lem_2 _ fun I E P hP => core_arithmetic_mem_of_prime_lem_6 I E _ (Z.convex_measure_eq_lem_780 I E)
    (Z.tensor_liouville_prop_lem_28 I E) P hP (primeDef_42 C Z I E) (fun ℓ h => ?_) (core_arithmetic_prop_of_prime_lem C Z P hP)
  rw [prime_mem_lem_26 C (hP ℓ h)]
  let Φ := coreArithmeticDef_2292 C (hP ℓ h) Z I E
  exact ⟨⟨Φ.card_eq_lem_560, Φ.tensor_liouville_eq_lem_298, Φ.tensor_liouville_prop_lem_90 (hP ℓ h).ne_zero fun p hp _ _ T hT =>
    core_arithmetic_eq_lem_15820 C (hP ℓ h) p hp T hT, Φ.tensor_liouville_eq_lem_830, Φ.disjoint_exists_lem_8, Φ.core_arithmetic_eq_lem_4006, Φ.core_arithmetic_eq_lem_5852 Z⟩,
    Φ.tensor_liouville_eq_lem_36, Φ.abs_eq_lem_192⟩

theorem convexMeasureDef_26 (C : MinimalFlatLiouvilleBundle) : IsConvexMeasureExistsPred10 := by
  obtain ⟨Z⟩ := core_arithmetic_eq_lem_20460 C.F (C.IsMvpolyPolySuppLePred16 _ C.mem)
  obtain ⟨Δ, hΔ⟩ := core_arithmetic_exists_lem_1386 C Z
  exact ⟨⟨Z.M, Z.mass, Z.F, Z.move, Z.normal, Z.add, Z.prod, Δ, hΔ⟩⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction
