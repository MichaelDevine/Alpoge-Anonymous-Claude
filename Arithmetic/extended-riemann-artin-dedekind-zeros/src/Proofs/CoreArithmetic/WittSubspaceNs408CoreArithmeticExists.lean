module

public import Proofs.CoreArithmetic.WittSubspaceNs408WittSubspaceLe
public import Proofs.WittSubspace.WittSubspaceNs408WittMatrixMatrixNe
public import Proofs.WittSubspace.WittSubspaceNs408LinIndepCoeff
public import Proofs.WittSubspace.WittSubspaceNs702SwapWittSubspace1050
public import Proofs.ArtinGalois.WittSubspaceNs702PeriodicArtinGaloisEqPart2
public import Proofs.WittSubspace.WittSubspaceNs408ActionSubmodulePrimeEq
public import Proofs.CoreArithmetic.WittSubspaceNs408CoreArithmeticEqPart4
public import Proofs.CoreArithmetic.WittSubspaceNs408CoreArithmeticEqPart2
public import Proofs.CoreArithmetic.WittSubspaceNs702CoreArithmeticEqPart17
public import Proofs.CoreArithmetic.WittSubspaceNs408CoreArithmeticEq
public import Proofs.CoreArithmetic.WittSubspaceNs408CoreArithmeticEqPart3

@[expose] public section

namespace ArtinDedekindLSeries.WittSubspaceNs408
open ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702

theorem core_arithmetic_exists_lem_342 : IsPrimePropPred6 fun S U lam m => ∃ ξ, IsWittSubspaceEqPred172 S U lam m ξ := by
  intro p _ _ W _ D S U lam m hU hI ok
  have odd : p ≠ 2 := by have := S.val_fld_5902; omega
  have lines : IsPrimePrimeNePred2 fun X => Nonempty (WittSubspaceStruct68 X) := fun p _ m Ω κ X h =>
    core_arithmetic_eq_lem_9626 core_arithmetic_lt_lem_322 matrix_ne_lem_2 witt_subspace_eq_lem_2222 p m Ω κ X h
      (witt_subspace_eq_lem_1866 core_arithmetic_lt_lem_322 p m Ω κ X h (witt_subspace_eq_lem_1500 p m Ω κ X h) (artin_galois_eq_lem_2780 p m Ω κ X h))
  obtain ⟨ξ, hξ⟩ := core_arithmetic_eq_lem_350 core_arithmetic_lt_lem_322 core_arithmetic_eq_lem_8310 lines p W D S U lam m hU hI ok
  have ex := S.exact hU hI ok (m + 1)
  exact ⟨ξ, hξ, core_arithmetic_eq_lem_13276 core_arithmetic_lt_lem_322 p _ _ _ ξ _ m.succ_pos odd ex hξ.1
    (core_arithmetic_eq_lem_5098 matrix_ne_lem_2 witt_subspace_eq_lem_2222 p _ _ _ ξ _ m.succ_pos odd ex hξ.1)⟩

end ArtinDedekindLSeries.WittSubspaceNs408
