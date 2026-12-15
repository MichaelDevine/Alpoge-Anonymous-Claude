import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart8

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical NNReal

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (X : Frame k F) {P : Place k F} {z : F}

noncomputable def coreArithmeticDef_1578 (co : IsMatrixLinearIffPred34) (hz : P.nat_deg_exists_lem z = 1) (n i : ℤ) : F →ₗ[k] k where
  toFun := coeff_eq_lem_6 X n z P i
  map_add' f g := by simp only [coeff_eq_lem_6, add_div, (co k F X P z hz).1]
  map_smul' c f := by simp only [coeff_eq_lem_6, smul_div_assoc, (co k F X P z hz).2.1, RingHom.id_apply, smul_eq_mul]

theorem core_arithmetic_iff_lem_474 (co : IsMatrixLinearIffPred34) (hz : P.nat_deg_exists_lem z = 1) (n i : ℤ) (q : F) : coreArithmeticDef_1578 X co hz n i q = coeff_eq_lem_6 X n z P i q := rfl

theorem core_arithmetic_iff_lem_658 (co : IsMatrixLinearIffPred34) (hz : P.nat_deg_exists_lem z = 1) (n i : ℤ) (q : F) :
    P.suppSumProdDef (i - n * X.K P) q ↔ ∀ l < i, coeff_eq_lem_6 X n z P l q = 0 :=
  ((co k F X P z hz).2.2.2.2.2.2.2.2.1 n i q).trans ((co k F X P z hz).2.2.2.2.1 _ _)

theorem core_arithmetic_le_lem_4722 (cl : LinearRecurrenceNs64) (n : ℤ) {E E' : SchemesCurvesNs8 k F} (h : E ≤ E') : X.R n E ≤ X.R n E' :=
  artin_galois_le_lem_3462 cl.val_fld_2362 (add_le_add_right h _)

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
