module
public import Proofs.Matrix.MatrixIdealRingHomDefs

@[expose] public section

noncomputable section
open scoped ENNReal
namespace aux_sym_9833.Field.AuxNs281
open aux_sym_4249
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem aux_eq_lem_9487 : B.aux_sym_2528 (⊤ : M.Sub κ) = B.T.o.pow κ := by
  have h := B.fld_288 (⊤ : M.Sub κ)
  exact aux_sym_223.AuxNs94.aux_eq_lem_154 h.1 aux_sym_223.aux_lem_29874.1 h.1.2.1
    (le_of_eq (by rw [aux_sym_223.aux_lem_29874.2, h.2, aux_sym_3844.aux_eq_lem_930, B.aux_sym_1852, mul_one]))

theorem aux_eq_lem_7196 : B.aux_sym_2528 (⊥ : M.Sub κ) = ⊥ := by
  have h := B.fld_288 (⊥ : M.Sub κ)
  exact (aux_sym_223.AuxNs94.aux_eq_lem_154 aux_sym_223.aux_lem_25738.1 h.1 bot_le
    (le_of_eq (by rw [h.2, aux_sym_3844.aux_eq_zero_lem_1398, aux_sym_223.aux_lem_25738.2]))).symm

theorem aux_eq_lem_9675 (S S' : M.Sub κ) : B.aux_sym_2528 (S ⊓ S') = B.aux_sym_2528 S ⊓ B.aux_sym_2528 S' := by
  classical
  have h := B.aux_sym_4424 (1 : Matrix κ κ O) S S'
  simpa [toF, Matrix.map_one, AuxStruct26.Sub.aux_lem_27450] using h

end aux_sym_9833.Field.AuxNs281
