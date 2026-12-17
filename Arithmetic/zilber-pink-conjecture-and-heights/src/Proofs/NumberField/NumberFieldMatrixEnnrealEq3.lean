import Proofs.NumberField.NumberFieldMatrixLog5

open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs4526

theorem eq_of_matrix_lem_694 (R : Type) [CommRing R] {ι κ : Type} (t t' : Matrix κ ι ℤ) :
    aux_sym_9362 R (t - t') = aux_sym_9362 R t - aux_sym_9362 R t' :=
  Matrix.map_sub _ Int.cast_sub _ _

theorem le_of_matrix_lem_57 (aux_sym_2528 : AuxNs5940) (A : AuxStruct6) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    {t t' : Matrix κ ι ℤ} {S : A.M.Sub ι}
    (h : S ≤ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t - aux_sym_9362 A.F t') (⊥ : A.M.Sub κ)) :
    A.B.aux_sym_2528 ℓ S ≤ AuxStruct26.Sub.aux_sym_254 (t - t') ⊥ := by
  rw [← eq_of_matrix_lem_694] at h
  have aux_sym_5181 := (aux_sym_2528 A ℓ (t - t') S).2.2.1
  rw [inf_eq_left.2 h] at aux_sym_5181
  rw [aux_sym_5181]
  exact inf_le_right

end AuxNs4526

theorem aux_lem_15444 (aux_sym_2528 : AuxNs5940) : AuxNs4526 := by
  intro A ℓ ι κ _ _ t t' S h
  rw [AuxNs4244.matrixEnnrealNnrealDef_2, AuxNs4244.matrixEnnrealNnrealDef_2, AuxNs5324.aux_eq_lem_31 h,
    AuxNs5324.aux_eq_lem_31 (AuxNs4526.le_of_matrix_lem_57 aux_sym_2528 A ℓ h)]

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
