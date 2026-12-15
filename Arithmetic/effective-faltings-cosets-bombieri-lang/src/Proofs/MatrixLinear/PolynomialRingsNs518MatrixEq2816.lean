module
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsStruct416

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

namespace MatrixLinearNs802

variable {F : Type} [Field F] {δ : ℕ}

theorem matrix_eq_lem_2816 {f g : AbelianHeightsNs180 F δ} {M : GL (Fin 2) F} (h : f.ArtinGaloisNs4 g M) (x : Fin 2 → F) (n : ℕ) :
    g.lift^[n] ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) = (M : Matrix (Fin 2) (Fin 2) F).mulVec (f.lift^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h]

theorem det_eq_of_matrix_lem_108 (A : Matrix (Fin 2) (Fin 2) F) (u v : Fin 2 → F) :
    abelianHeightsDef_2 (A.mulVec u) (A.mulVec v) = A.det * abelianHeightsDef_2 u v := by
  simp only [abelianHeightsDef_2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

theorem matrix_iff_lem_88 (M : GL (Fin 2) F) (x : Fin 2 → F) :
    (M : Matrix (Fin 2) (Fin 2) F).mulVec x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have := congrArg (((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec) hx
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  · rintro rfl
    exact Matrix.mulVec_zero _

theorem det_ne_zero_of_fin_place_matrix_lem (M : GL (Fin 2) F) : (M : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
  (Matrix.isUnit_det_of_invertible _).ne_zero

end MatrixLinearNs802

open MatrixLinearNs802 in
theorem matrix_linear_eq_lem_4476 : MatrixLinearNs802 := by
  intro F _ δ f g M h x
  unfold AbelianHeightsNs180.IsAbelianHeightsExistsPred148
  simp only [matrix_eq_lem_2816 h, det_eq_of_matrix_lem_108, mul_eq_zero, det_ne_zero_of_fin_place_matrix_lem M, false_or, ne_eq,
    matrix_iff_lem_88]

end Arithmetic2.PolynomialRingsNs518
