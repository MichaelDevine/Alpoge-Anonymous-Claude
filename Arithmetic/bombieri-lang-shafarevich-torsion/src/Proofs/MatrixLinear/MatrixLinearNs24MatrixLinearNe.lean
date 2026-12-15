module
public import Proofs.MatrixLinear.MatrixLinearNs24PrimeEqPred8

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

theorem matrix_linear_ne_lem_92 : IsSumExistsPred22 := by
  classical
  intro k Λ D _ _ _ _ S _ _ v core_arithmetic_eq_lem_15176
  have coeff_ne_zero_of_val_lem : ∀ j, LinearMap.ker (Fintype.linearCombination k (v j)) ≠ ⊤ := by
    intro j htop
    obtain ⟨l, hl⟩ := Function.ne_iff.mp (core_arithmetic_eq_lem_15176 j)
    have hmem : Pi.single l (1 : k) ∈ LinearMap.ker (Fintype.linearCombination k (v j)) :=
      htop ▸ Submodule.mem_top
    exact hl (by simpa [Fintype.linearCombination_apply_single] using hmem)
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ coeff_ne_zero_of_val_lem
  exact ⟨c, fun j => by simpa [Fintype.linearCombination_apply] using hc j⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs24
