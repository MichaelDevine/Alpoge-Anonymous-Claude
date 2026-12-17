module
public import Proofs.Matrix.MatrixIdealRingHomDefs
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Matrix.MatrixIdealRingHomEq2

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.aux_sym_5890
open aux_sym_4249 aux_sym_10020
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

theorem aux_lem_19919 {z : M.F} {R' : ℕ} (h : aux_sym_10033.AuxNs2652 z R') : aux_sym_10033.AuxNs2652 (Z.auxDef_6224 z) R' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [aux_sym_4084, aux_sym_4084, h1 a]
  · rw [aux_sym_4084, h2]
    exact aux_eq_lem_6236 Z
  · rw [aux_sym_4084, h3]
    exact aux_eq_lem_6033 Z

theorem aux_eq_lem_6673 (z : M.F) (R' : ℕ) : aux_sym_10033.aux_sym_640 (Z.auxDef_6224 z) R' = Z.red (aux_sym_10033.aux_sym_640 z R') := by
  unfold aux_sym_10033.aux_sym_640
  rw [aux_eq_lem_7621]
  simp only [aux_sym_4084]

end aux_sym_9833.Field.aux_sym_5890
