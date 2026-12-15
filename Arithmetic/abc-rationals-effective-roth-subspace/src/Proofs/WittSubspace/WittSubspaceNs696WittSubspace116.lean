import Proofs.WittSubspace.Subspace2InfPlaceFinPart8
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem witt_subspace_prop_lem_116 (n : ℕ) (r : Fin (n + 1)) (j : Fin n) :
    wittSubspaceDef_928 (K := K) n r j = 0 ∨ wittSubspaceDef_928 (K := K) n r j = 1 := by
  unfold wittSubspaceDef_928
  split_ifs <;> simp

omit [NumberField K] in
private theorem witt_subspace_eq_of_inf_place_lem_38 (w : InfinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : infiniteNorm w (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold infiniteNorm
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => w ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]

private theorem witt_subspace_eq_of_fin_place_lem_60 (v : FinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : finiteNorm v (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold finiteNorm
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]

private theorem witt_subspace_eq_zero_lem_184 (n : ℕ) (r : Fin (n + 1)) : formHeight (wittSubspaceDef_928 (K := K) n r) = 0 := by
  unfold formHeight affineHeight relativeLogHeight
  simp [witt_subspace_eq_of_inf_place_lem_38 _ _ (witt_subspace_prop_lem_116 (K := K) n r),
    witt_subspace_eq_of_fin_place_lem_60 _ _ (witt_subspace_prop_lem_116 (K := K) n r)]

theorem witt_subspace_eq_lem_2378 : WittSubspaceStruct206 := by
  intro K _ _ n
  have h : listHeight (wittSubspaceDef_928 (K := K) n) = 0 := by
    unfold listHeight
    simp [witt_subspace_eq_zero_lem_184]
  unfold infPlaceFinPlaceDiscrDef
  rw [h, add_zero]

end ExplicitBounds.WittSubspaceNs696
