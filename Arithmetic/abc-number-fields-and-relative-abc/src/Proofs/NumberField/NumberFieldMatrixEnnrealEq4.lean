import Proofs.NumberField.NumberFieldMatrixLog9

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs5940

variable (A : AuxStruct6) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_eq_lem_9487 : A.B.aux_sym_2528 ℓ (⊤ : A.M.Sub ι) = (A.aux_sym_68 ℓ).T.o.pow ι :=
  AuxNs2181.aux_eq_lem_7948 (A.B.fld_288 ℓ ⊤).1 AuxNs2181.aux_lem_29874 (A.B.fld_288 ℓ ⊤).1.2.1 (by
    rw [(A.B.fld_288 ℓ ⊤).2, AuxNs2181.card_eq_lem_178, aux_sym_3844.aux_eq_lem_930, A.aux_sym_127, mul_one])

theorem aux_eq_lem_7196 : A.B.aux_sym_2528 ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (AuxNs2181.aux_eq_lem_7948 AuxNs2181.aux_lem_25738 (A.B.fld_288 ℓ ⊥).1 bot_le
    (by rw [(A.B.fld_288 ℓ ⊥).2, AuxNs2181.aux_eq_zero_lem_1615, aux_sym_3844.aux_eq_zero_lem_1398])).symm

theorem of_matrix_lem_71 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.B.aux_sym_2528 ℓ (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t) (⊥ : A.M.Sub κ)) =
        A.B.aux_sym_2528 ℓ S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ := by
  rw [A.B.aux_sym_4424, aux_eq_lem_7196]

omit [Fintype ι] [Fintype κ] in
theorem eq_of_matrix_lem_939 (t : Matrix κ ι ℤ) : aux_sym_137 (aux_sym_9362 (𝓞 A.F) t) = aux_sym_9362 A.F t := by
  ext k i
  simp [aux_sym_137, aux_sym_9362]

theorem le_of_matrix_lem_75 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.aux_sym_2528 ℓ S).map t ≤ A.B.aux_sym_2528 ℓ (S.map (aux_sym_9362 A.F t)) :=
  calc (A.B.aux_sym_2528 ℓ S).map t = A.B.op ℓ (aux_sym_9362 (𝓞 A.F) t) (A.B.aux_sym_2528 ℓ S) := (A.B.matrix_fld_17 ℓ t _).symm
    _ ≤ A.B.aux_sym_2528 ℓ (S.map (aux_sym_137 (aux_sym_9362 (𝓞 A.F) t))) := A.B.matrix_fld_13 ℓ _ S
    _ = A.B.aux_sym_2528 ℓ (S.map (aux_sym_9362 A.F t)) := by rw [eq_of_matrix_lem_939]

end AuxNs5940

theorem aux_lem_10123 : AuxNs5940 := fun A ℓ _ _ _ _ t S =>
  ⟨AuxNs5940.aux_eq_lem_9487 A ℓ, AuxNs5940.aux_eq_lem_7196 A ℓ, AuxNs5940.of_matrix_lem_71 A ℓ t S,
      AuxNs5940.le_of_matrix_lem_75 A ℓ t S⟩

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
