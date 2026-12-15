import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearNs2262

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.LT.CoreArithmeticNs2556
open Matrix Complex MatrixLinearNs2372

variable {g₁ r₁ g r : ℕ}

@[simp] theorem core_arithmetic_eq_lem_9416 (i : Fin g₁) : convex_measure_eq_lem_4402 g₁ r₁ g r (.inl (Fin.castAdd r₁ i)) = Fin.castAdd (r₁ + r) (Fin.castAdd g i) := by
  simp [convex_measure_eq_lem_4402, Equiv.sumSumSumComm]
@[simp] theorem core_arithmetic_eq_lem_18648 (j : Fin r₁) : convex_measure_eq_lem_4402 g₁ r₁ g r (.inl (Fin.natAdd g₁ j)) = Fin.natAdd (g₁ + g) (Fin.castAdd r j) := by
  simp [convex_measure_eq_lem_4402, Equiv.sumSumSumComm]
@[simp] theorem core_arithmetic_eq_lem_25412 (i : Fin g) : convex_measure_eq_lem_4402 g₁ r₁ g r (.inr (Fin.castAdd r i)) = Fin.castAdd (r₁ + r) (Fin.natAdd g₁ i) := by
  simp [convex_measure_eq_lem_4402, Equiv.sumSumSumComm]
@[simp] theorem core_arithmetic_eq_lem_12984 (j : Fin r) : convex_measure_eq_lem_4402 g₁ r₁ g r (.inr (Fin.natAdd g j)) = Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j) := by
  simp [convex_measure_eq_lem_4402, Equiv.sumSumSumComm]

theorem core_arithmetic_eq_lem_1844 (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r)) (a b) :
    zmodDef_96 s T (convex_measure_eq_lem_4402 g₁ r₁ g r a) (convex_measure_eq_lem_4402 g₁ r₁ g r b) = fromBlocks s 0 0 T a b := by
  simp [zmodDef_96, reindex_apply]

end OptimalSubvarieties.LT.CoreArithmeticNs2556
