module
public import Proofs.Matrix.MatrixIdealRingHomDefs

@[expose] public section

noncomputable section
open scoped ENNReal
namespace aux_sym_9833.Field.AuxNs281
open aux_sym_4249
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem eq_of_matrix_lem_531 (s : Matrix μ κ O) (t : Matrix κ ι O) (S : B.T.Sub ι) : B.aux_decl_385 s (B.aux_decl_385 t S) = B.aux_decl_385 (s * t) S := by
  simp only [aux_decl_385, OrderIso.symm_apply_apply, AuxStruct26.Sub.aux_eq_lem_195]

theorem matrix_eq_lem_4 [DecidableEq ι] (S : B.T.Sub ι) : B.aux_decl_385 (1 : Matrix ι ι O) S = S := by
  simp only [aux_decl_385, AuxStruct26.Sub.aux_lem_78, OrderIso.apply_symm_apply]

theorem of_matrix_lem_375 (t : Matrix κ ι O) : GaloisConnection (B.aux_decl_385 t) (B.aux_sym_1175 t) := by
  intro S S'
  simp only [aux_decl_385, aux_sym_1175]
  rw [← OrderIso.le_symm_apply]
  exact (AuxStruct26.Sub.of_matrix_lem t _ _).trans (OrderIso.symm_apply_le (B.iso ι))

theorem le_of_matrix_lem_13 (t t' : Matrix κ ι O) (S : B.T.Sub ι) : B.aux_decl_385 (t + t') S ≤ B.aux_decl_385 t S ⊔ B.aux_decl_385 t' S := by
  simp only [aux_decl_385]
  rw [← map_sup (B.iso κ)]
  refine (B.iso κ).monotone ?_
  rw [AuxStruct26.Sub.aux_iff_lem_16, AuxStruct26.Sub.aux_eq_lem_241, AuxStruct26.Sub.eq_of_matrix_lem_4, AuxStruct26.Sub.eq_of_matrix_lem_4, AuxStruct26.Sub.eq_of_matrix_lem_4, eq_of_matrix_lem_489]
  exact Submodule.map_add_le _ _ _

end aux_sym_9833.Field.AuxNs281
