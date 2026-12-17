import Proofs.Convex.ConvexMatrixDet2

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.LT.AuxNs4376
open Matrix Complex aux_sym_9078

variable {g₁ r₁ g r : ℕ}

@[simp] theorem aux_eq_lem_6045 (i : Fin g₁) : aux_sym_6586 g₁ r₁ g r (.inl (Fin.castAdd r₁ i)) = Fin.castAdd (r₁ + r) (Fin.castAdd g i) := by
  simp [aux_sym_6586, Equiv.sumSumSumComm]
@[simp] theorem aux_eq_lem_12046 (j : Fin r₁) : aux_sym_6586 g₁ r₁ g r (.inl (Fin.natAdd g₁ j)) = Fin.natAdd (g₁ + g) (Fin.castAdd r j) := by
  simp [aux_sym_6586, Equiv.sumSumSumComm]
@[simp] theorem aux_eq_lem_16402 (i : Fin g) : aux_sym_6586 g₁ r₁ g r (.inr (Fin.castAdd r i)) = Fin.castAdd (r₁ + r) (Fin.natAdd g₁ i) := by
  simp [aux_sym_6586, Equiv.sumSumSumComm]
@[simp] theorem aux_eq_lem_8353 (j : Fin r) : aux_sym_6586 g₁ r₁ g r (.inr (Fin.natAdd g j)) = Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j) := by
  simp [aux_sym_6586, Equiv.sumSumSumComm]

theorem aux_eq_lem_1319 (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r)) (a b) :
    aux_sym_2836 s T (aux_sym_6586 g₁ r₁ g r a) (aux_sym_6586 g₁ r₁ g r b) = fromBlocks s 0 0 T a b := by
  simp [aux_sym_2836, reindex_apply]

end aux_sym_2832.LT.AuxNs4376
