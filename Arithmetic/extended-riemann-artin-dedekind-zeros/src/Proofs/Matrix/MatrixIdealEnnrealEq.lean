module
public import Proofs.Matrix.MatrixIdealRingHomDefs

@[expose] public section

noncomputable section
open scoped ENNReal
namespace aux_sym_9833.Field.AuxNs281
open aux_sym_4249
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem eq_of_matrix_lem_361 (t : Matrix κ ι ℤ) (S : B.T.Sub ι) : B.aux_decl_385 (toAuxStruct4 t) S = S.map t := by
  rw [aux_decl_385, B.iso_map, OrderIso.apply_symm_apply]

theorem eq_of_matrix_lem_715 (t : Matrix κ ι O) (A : B.T.Sub ι) (C : B.T.Sub κ) :
    B.T.rel (B.aux_decl_385 t A ⊔ C) C = B.T.rel A (B.aux_sym_1175 t C) := by
  have h1 : B.aux_decl_385 t A ⊔ C = B.iso κ (((B.iso ι).symm A).map t ⊔ (B.iso κ).symm C) := by
    rw [OrderIso.map_sup, OrderIso.apply_symm_apply]; rfl
  calc B.T.rel (B.aux_decl_385 t A ⊔ C) C
      = B.T.rel (B.iso κ (((B.iso ι).symm A).map t ⊔ (B.iso κ).symm C)) (B.iso κ ((B.iso κ).symm C)) := by
        rw [h1, OrderIso.apply_symm_apply]
    _ = B.aux_sym_9743.rel (((B.iso ι).symm A).map t ⊔ (B.iso κ).symm C) ((B.iso κ).symm C) := B.fld_122 _ _
    _ = B.aux_sym_9743.rel ((B.iso ι).symm A) (((B.iso κ).symm C).aux_sym_254 t) := B.aux_sym_9743.rel_map _ _ _
    _ = B.T.rel A (B.aux_sym_1175 t C) := by
        rw [← B.fld_122, OrderIso.apply_symm_apply]; rfl

end aux_sym_9833.Field.AuxNs281
