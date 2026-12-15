import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.ArtinGaloisNs2408LogHeightFinrankPart2
import Proofs.MatrixLinear.ArtinGaloisNs1898ComplexAnalyticMem
set_option autoImplicit false
open Polynomial Filter IntermediateField
noncomputable section
namespace ArtinGaloisNs2408
open ArtinGaloisNs1898
theorem ArtinGaloisNs1898.log_height_finrank_lt_lem_6 (K : ArtinGaloisNs3042.WittSubspaceNs70) (a : K.F) : log_height_finrank_eq_lem a = Height.logHeight₁ a / Module.finrank ℚ K.F := by
  rw [Height.logHeight₁_eq_logHeight, Height.logHeight_swap, ← ArtinGaloisNs3042.matrix_linear_exists_lem_724]
  exact congrArg ArtinGaloisNs3042.affineHeight (funext fun i => by fin_cases i <;> rfl)
theorem ArtinGaloisNs1898.artin_galois_le_lem_814 (a b : AlgebraicNumbers) : log_height_finrank_eq_lem (a * b) ≤ log_height_finrank_eq_lem a + log_height_finrank_eq_lem b := by
  have k (K : ArtinGaloisNs3042.WittSubspaceNs70) (a b : K.F) : log_height_finrank_eq_lem (a * b : K.F) ≤ log_height_finrank_eq_lem a + log_height_finrank_eq_lem b := by
    rw [ArtinGaloisNs1898.log_height_finrank_lt_lem_6, ArtinGaloisNs1898.log_height_finrank_lt_lem_6, ArtinGaloisNs1898.log_height_finrank_lt_lem_6, ← add_div]
    exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le a b) (Nat.cast_nonneg _)
  exact k (.gen ![a, b]) ⟨a, ArtinGaloisNs3042.WittSubspaceNs70.witt_subspace_mem_lem_370 ![a, b] 0⟩ ⟨b, ArtinGaloisNs3042.WittSubspaceNs70.witt_subspace_mem_lem_370 ![a, b] 1⟩
theorem ArtinGaloisNs1898.artin_galois_eq_lem_2660 (a : AlgebraicNumbers) (m : ℤ) : log_height_finrank_eq_lem (a ^ m) = m.natAbs * log_height_finrank_eq_lem a := by
  have p := ArtinGaloisNs1898.log_height_finrank_lt_lem_6 (.gen ![a])
  exact (p (⟨a, ArtinGaloisNs3042.WittSubspaceNs70.witt_subspace_mem_lem_370 ![a] 0⟩ ^ m)).trans (by rw [Height.logHeight₁_zpow, mul_div_assoc, ← p])
end ArtinGaloisNs2408
