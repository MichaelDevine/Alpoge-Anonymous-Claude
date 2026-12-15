module
public import Proofs.WittSubspace.Subspace2WittSubspace416

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2

theorem log_height_eq_lem_18 : IsWittSubspaceEqPred324 := by
  intro hB K _ _ a i
  rw [hB.1 K (a ^ i), hB.1 K a, Height.logHeight₁_zpow, Nat.cast_natAbs,
     Int.cast_abs, mul_div_assoc]

end Arithmetic2.Roth.Subspace2
