module
public import Proofs.Ideal.IdealRingHom3
public import Proofs.Measure.MeasurePolyMatrixEq22
public import Proofs.Matrix.MatrixSubmoduleEnnrealLe3
public import Proofs.Matrix.MatrixSubmoduleRingHom6

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

theorem aux_lem_15767 (𝔟 : AuxNs4727 M) : (Z.auxDef_9907 𝔟).AuxNs387 := by
  intro α β e
  have key : ∀ a b : O,
      (Z.red (𝔟.b e)).map (auxDef_4167 (ι a) (ι b) e) ≤ Z.red (𝔟.b (e + 1)) := by
    intro a b
    have h1 := Z.aux_sym_8319 (auxDef_4167 a b e) (𝔟.b e)
    rw [eq_of_ring_hom_lem_163] at h1
    refine h1.trans (Z.red.monotone ?_)
    simp only [toF]
    rw [eq_of_ring_hom_lem_163]
    exact 𝔟.sat.mul _ _ e
  have hsplit : auxDef_4167 α β e = α • auxDef_4167 (1 : aux_sym_7243 P) 0 e + β • auxDef_4167 (0 : aux_sym_7243 P) 1 e := by
    ext i j
    simp only [auxDef_4167, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  show (Z.red (𝔟.b e)).map (auxDef_4167 α β e) ≤ Z.red (𝔟.b (e + 1))
  rw [hsplit]
  refine (AuxNs4651.le_of_matrix_lem _ _ _).trans (sup_le ?_ ?_)
  · refine (AuxStruct26.Sub.aux_le_lem_6595 _ _ _).trans ?_
    simpa using key 1 0
  · refine (AuxStruct26.Sub.aux_le_lem_6595 _ _ _).trans ?_
    simpa using key 0 1

end aux_sym_5890

end aux_sym_9833.Field
