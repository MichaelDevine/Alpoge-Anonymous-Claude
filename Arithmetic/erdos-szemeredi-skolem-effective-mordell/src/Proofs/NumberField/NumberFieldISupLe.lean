module
public import Proofs.NumberField.NumberFieldPolyFinrank12
public import Proofs.NumberField.NumberFieldPlaceLinIndep

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

variable {K : Type} [Field K]

private theorem i_sup_le_lem_14 (f : K → ℝ) {n : ℕ} (α : Fin n → K) (l : Fin n) :
    ⨆ k : Fin (1 + 1), f ((Fin.cons 1 ![α l] : Fin (1 + 1) → K) k) ≤
      ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → K) k) := by
  have hb := (Set.finite_range fun k : Fin (n + 1) => f ((Fin.cons 1 α : Fin (n + 1) → K) k)).bddAbove
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun k' => ?_) k
  · exact le_ciSup_of_le hb 0 (by simp)
  · refine Fin.cases ?_ (fun j => j.elim0) k'
    exact le_ciSup_of_le hb l.succ (by simp)

theorem aux_lem_15498 : numberFieldDef_11 := by
  intro K _ _ n α l
  exact le_of_place_lem_42 _ _ (fun w => i_sup_le_lem_14 (fun y => w y) α l)
    (fun v => i_sup_le_lem_14 (fun y => v y) α l)

end aux_sym_5167.AuxNs191.AuxNs380
