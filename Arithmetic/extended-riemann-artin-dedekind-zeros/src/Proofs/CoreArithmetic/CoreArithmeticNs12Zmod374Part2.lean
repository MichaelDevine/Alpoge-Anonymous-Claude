module

public import Proofs.CoreArithmetic.CoreArithmeticNs12MatrixLinearNs2168Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3

@[expose] public section

open Filter
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

namespace CoreArithmeticNs2334

def zmodDef_374 (p m i : ℕ) : IsSubmoduleIffPred42 p m ≃ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m :=
  Finsupp.domLCongr (Equiv.swap 0 i)

theorem core_arithmetic_mem_lem_734 (p m i l : ℕ) : zmodDef_374 p m i (convexMeasureDef_40 l) = convexMeasureDef_40 (Equiv.swap 0 i l) := by
  simp [zmodDef_374, convexMeasureDef_40]

theorem core_arithmetic_eventually_lem_42 (p m i : ℕ) : zmodDef_374 p m i ∈ MatrixLinearNs806 p m := by
  show ∀ᶠ n in atTop, zmodDef_374 p m i (Finsupp.single n 1) = Finsupp.single n 1
  filter_upwards [eventually_gt_atTop (max 0 i)] with n hn
  have h0 : n ≠ 0 := by omega
  have hi : n ≠ i := by omega
  have := core_arithmetic_mem_lem_734 p m i n
  simpa [convexMeasureDef_40, Equiv.swap_apply_of_ne_of_ne h0 hi] using this

end CoreArithmeticNs2334

open CoreArithmeticNs2334 in
theorem core_arithmetic_eq_lem_6296 : CoreArithmeticNs2334 := fun p _ m i =>
  ⟨⟨zmodDef_374 p m i, core_arithmetic_eventually_lem_42 p m i⟩, fun l => core_arithmetic_mem_lem_734 p m i l⟩

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
