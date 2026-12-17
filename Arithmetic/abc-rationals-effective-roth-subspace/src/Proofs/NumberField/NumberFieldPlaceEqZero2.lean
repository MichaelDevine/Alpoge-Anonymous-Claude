import Proofs.NumberField.NumberFieldPlaceFinrank61
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem aux_eq_zero_lem_255 (n : ℕ) (r : Fin (n + 1)) (j : Fin n) :
    auxDef_12414 (K := K) n r j = 0 ∨ auxDef_12414 (K := K) n r j = 1 := by
  unfold auxDef_12414
  split_ifs <;> simp

omit [NumberField K] in
private theorem eq_of_place_lem_71 (w : InfinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : placeISupDef_2 w (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold placeISupDef_2
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => w ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]

private theorem eq_of_place_lem_70 (v : FinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : placeISupDef v (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold placeISupDef
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]

private theorem aux_eq_zero_lem_1330 (n : ℕ) (r : Fin (n + 1)) : aux_sym_9179 (auxDef_12414 (K := K) n r) = 0 := by
  unfold aux_sym_9179 aux_decl_372 auxDef_2074
  simp [eq_of_place_lem_71 _ _ (aux_eq_zero_lem_255 (K := K) n r),
    eq_of_place_lem_70 _ _ (aux_eq_zero_lem_255 (K := K) n r)]

theorem aux_lem_22149 : numberFieldLogDef_21 := by
  intro K _ _ n
  have h : aux_sym_2782 (auxDef_12414 (K := K) n) = 0 := by
    unfold aux_sym_2782
    simp [aux_eq_zero_lem_1330]
  unfold aux_sym_8602
  rw [h, add_zero]

end aux_sym_4781.AuxNs4098
