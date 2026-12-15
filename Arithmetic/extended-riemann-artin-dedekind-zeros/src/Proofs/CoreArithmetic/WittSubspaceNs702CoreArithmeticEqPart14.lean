module

public import Proofs.CoreArithmetic.WittSubspaceNs702CoreArithmeticEqPart15
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open ArtinDedekindLSeries.WittSubspaceNs408 PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650

theorem core_arithmetic_eq_lem_12724 : IsCoreArithmeticEqPred1486 := by
  intro hL p _ _ W _ D S U lam m hU hI ok
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.matrix_linear_prop_lem_788 hU hI ok m (Function.Embedding.refl ℕ)
  have hp : p ≠ 2 := by have := S.val_fld_5902; omega
  obtain ⟨Λ⟩ := hL p m Ω _ X hp
  exact ⟨{ Ω := Ω, X := X, φ := φ, hφ := hφ, val := hX, Λ := Λ }⟩

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
