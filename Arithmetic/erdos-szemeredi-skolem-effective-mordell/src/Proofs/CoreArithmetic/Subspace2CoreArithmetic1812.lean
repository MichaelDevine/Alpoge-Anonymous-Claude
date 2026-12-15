module
public import Proofs.CoreArithmetic.Subspace2DiscrFinrankLog
public import Proofs.WittSubspace.Subspace2FinPlaceEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

variable {K : Type} [Field K]

private theorem core_arithmetic_prop_lem_1812 (f : K → ℝ) {n : ℕ} (α : Fin n → K) (l : Fin n) :
    ⨆ k : Fin (1 + 1), f ((Fin.cons 1 ![α l] : Fin (1 + 1) → K) k) ≤
      ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → K) k) := by
  have hb := (Set.finite_range fun k : Fin (n + 1) => f ((Fin.cons 1 α : Fin (n + 1) → K) k)).bddAbove
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun k' => ?_) k
  · exact le_ciSup_of_le hb 0 (by simp)
  · refine Fin.cases ?_ (fun j => j.elim0) k'
    exact le_ciSup_of_le hb l.succ (by simp)

theorem core_arithmetic_eq_lem_11962 : CoreArithmeticStruct22 := by
  intro K _ _ n α l
  exact witt_subspace_le_of_inf_place_fin_place_lem_6 _ _ (fun w => core_arithmetic_prop_lem_1812 (fun y => w y) α l)
    (fun v => core_arithmetic_prop_lem_1812 (fun y => v y) α l)

end Arithmetic2.Roth.Subspace2
