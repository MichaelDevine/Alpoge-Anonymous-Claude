import Proofs.NumberField.NumberFieldMatrixLog5

open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs6275
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem aux_sym_1172 (R : Type) [CommRing R] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    aux_sym_9362 R (s * t) = aux_sym_9362 R s * aux_sym_9362 R t :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem aux_lem_903 (A : AuxStruct6) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (s * t)) (⊥ : A.M.Sub μ)).map (aux_sym_9362 A.F t) =
      S.map (aux_sym_9362 A.F t) ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F s) ⊥ := by
  rw [aux_sym_1172, ← AuxStruct26.Sub.aux_eq_lem_255, AuxStruct26.Sub.eq_of_matrix_lem_378]

end AuxNs6275

open AuxNs6275 in
theorem aux_lem_23717 (aux_sym_2528 : AuxNs5940) : AuxNs6275 := by
  intro A ℓ ι κ μ _ _ _ s t S
  have hXY := (aux_sym_2528 A ℓ t S).2.2.2
  have hK : A.B.aux_sym_2528 ℓ (S.map (aux_sym_9362 A.F t)) ⊓ AuxStruct26.Sub.aux_sym_254 s ⊥ ⊓ (A.B.aux_sym_2528 ℓ S).map t =
      (A.B.aux_sym_2528 ℓ S ⊓ AuxStruct26.Sub.aux_sym_254 (s * t) ⊥).map t := by
    rw [← AuxStruct26.Sub.aux_eq_lem_255, AuxStruct26.Sub.eq_of_matrix_lem_378, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.B.matrixEnnrealNnrealDef_2 ℓ (s * t) S = A.B.matrixEnnrealNnrealDef_2 ℓ s (S.map (aux_sym_9362 A.F t)) +
      (A.B.pl ℓ).T.rel ((A.B.aux_sym_2528 ℓ (S.map (aux_sym_9362 A.F t))).map s) (((A.B.aux_sym_2528 ℓ S).map t).map s) := by
    rw [AuxNs4244.matrixEnnrealNnrealDef_2, aux_sym_1172, ← AuxStruct26.Sub.aux_eq_lem_195, ← AuxStruct26.Sub.aux_eq_lem_195]
    exact (A.B.pl ℓ).T.rel_add (AuxStruct26.Sub.aux_lem_91 s hXY) (aux_sym_2528 A ℓ s (S.map (aux_sym_9362 A.F t))).2.2.2
  have h₂ := (A.B.pl ℓ).T.eq_of_matrix_lem_835 s hXY
  rw [← (A.B.pl ℓ).T.fld_2898 (_ ⊓ _), hK] at h₂
  have h₃ : A.B.matrixEnnrealNnrealDef_2 ℓ t (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (s * t)) (⊥ : A.M.Sub μ)) =
      (A.B.pl ℓ).T.rel (A.B.aux_sym_2528 ℓ (S.map (aux_sym_9362 A.F t)) ⊓ AuxStruct26.Sub.aux_sym_254 s ⊥)
        ((A.B.aux_sym_2528 ℓ S ⊓ AuxStruct26.Sub.aux_sym_254 (s * t) ⊥).map t) := by
    rw [AuxNs4244.matrixEnnrealNnrealDef_2, aux_lem_903, (aux_sym_2528 A ℓ s (S.map (aux_sym_9362 A.F t))).2.2.1, (aux_sym_2528 A ℓ (s * t) S).2.2.1]
  rw [h₁, h₃, add_assoc, ← h₂]
  rfl

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
