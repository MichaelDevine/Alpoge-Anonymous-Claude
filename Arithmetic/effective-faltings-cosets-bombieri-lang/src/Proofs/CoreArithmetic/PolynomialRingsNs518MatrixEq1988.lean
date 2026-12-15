module
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsStruct416

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

theorem matrix_eq_lem_1988 : PolynomialRingsStruct416 := by
  intro F _ δ f g h M N hfg hgh x
  have hmul : ((N * M : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      (N : Matrix (Fin 2) (Fin 2) F) * (M : Matrix (Fin 2) (Fin 2) F) := Units.val_mul N M
  rw [hmul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hgh, hfg]

end Arithmetic2.PolynomialRingsNs518
