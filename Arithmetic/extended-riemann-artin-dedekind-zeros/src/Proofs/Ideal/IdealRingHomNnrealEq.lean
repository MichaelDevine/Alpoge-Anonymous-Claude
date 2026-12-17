module
public import Proofs.Matrix.MatrixIdealRingHomDefs
public import Proofs.Ideal.IdealRingHomDistEq

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field.aux_sym_5890
open aux_sym_4249 aux_sym_10020
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

theorem eq_of_nnreal_lem_417 (A : ℝ≥0) (y : M.F) : Z.auxDef_6224 (y.aux_decl_133 A) = (Z.auxDef_6224 y).aux_decl_133 A :=
  aux_sym_6440.eq_of_nnreal_lem_240 _ _ _ A y

theorem eq_of_nnreal_lem_449 (t : ℝ≥0) (y : M.F) : Z.auxDef_6224 (t • y) = t • Z.auxDef_6224 y :=
  aux_sym_6440.eq_of_nnreal_lem_495 _ _ _ t y

theorem aux_eq_lem_12875 (y : M.F) : Z.auxDef_6224 y.aux_sym_2728 = (Z.auxDef_6224 y).aux_sym_2728 := by
  unfold aux_sym_6440.aux_sym_2728
  rw [(Z.aux_eq_lem_3563 y).1]
  exact aux_sym_6440.aux_eq_lem_550 dense_univ fun a _ => by simp only [auxDef_6224, aux_sym_6440.aux_sym_824, aux_sym_6440.aux_sym_3903]

end aux_sym_9833.Field.aux_sym_5890
