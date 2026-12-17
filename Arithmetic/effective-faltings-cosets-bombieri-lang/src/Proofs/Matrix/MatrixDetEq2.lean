module
public import Proofs.NumberField.NumberFieldMvpolyMatrix4

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

namespace AuxNs2029

variable {F : Type} [Field F] {δ : ℕ}

theorem matrix_eq_lem_320 {f g : AuxNs2124 F δ} {M : GL (Fin 2) F} (h : f.AuxNs39 g M) (x : Fin 2 → F) (n : ℕ) :
    g.lift^[n] ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) = (M : Matrix (Fin 2) (Fin 2) F).mulVec (f.lift^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h]

theorem matrix_det_eq_lem_47 (A : Matrix (Fin 2) (Fin 2) F) (u v : Fin 2 → F) :
    aux_decl_39 (A.mulVec u) (A.mulVec v) = A.det * aux_decl_39 u v := by
  simp only [aux_decl_39, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

theorem matrix_iff_lem_10 (M : GL (Fin 2) F) (x : Fin 2 → F) :
    (M : Matrix (Fin 2) (Fin 2) F).mulVec x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have := congrArg (((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec) hx
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  · rintro rfl
    exact Matrix.mulVec_zero _

theorem det_ne_zero_lem (M : GL (Fin 2) F) : (M : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
  (Matrix.isUnit_det_of_invertible _).ne_zero

end AuxNs2029

open AuxNs2029 in
theorem aux_lem_10688 : AuxNs2029 := by
  intro F _ δ f g M h x
  unfold AuxNs2124.auxDef_7416
  simp only [matrix_eq_lem_320 h, matrix_det_eq_lem_47, mul_eq_zero, det_ne_zero_lem M, false_or, ne_eq,
    matrix_iff_lem_10]

end aux_sym_5167.AuxNs1607
