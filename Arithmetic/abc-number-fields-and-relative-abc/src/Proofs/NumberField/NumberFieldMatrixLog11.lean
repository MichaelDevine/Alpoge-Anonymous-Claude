import Proofs.Measure.MeasureIntegralNumberField10

open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3510
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs3717

theorem matrix_lem_36 (A : AuxStruct6) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.matrixEnnrealNnrealDef_2 ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (S.aux_sym_6126 S') =
      (A.B.pl ℓ).T.rel (A.B.aux_sym_2528 ℓ (S ⊔ S')) (A.B.aux_sym_2528 ℓ S ⊔ A.B.aux_sym_2528 ℓ S') := by
  have cast : aux_sym_9362 A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols (1 : Matrix Unit Unit A.F) (1 : Matrix Unit Unit A.F) := by
    ext k (i | i) <;> simp
  rw [AuxNs4244.matrixEnnrealNnrealDef_2, cast, A.B.fld_2377, AuxStruct26.Sub.matrix_eq_lem_72, AuxStruct26.Sub.matrix_eq_lem_72,
      AuxStruct26.Sub.aux_lem_78,
    AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_78]

theorem matrix_log_lem (A : AuxStruct6) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    Real.log ℓ * A.B.auxDef_9267 ℓ S S' =
      (ENNReal.ofReal (Real.log ℓ) *
        A.B.matrixEnnrealNnrealDef_2 ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
            (S.aux_sym_6126 S')).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), matrix_lem_36]
  rfl

end AuxNs3717

theorem aux_lem_949 : AuxNs3717 := by
  intro A S S' h h'
  have fin := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (S.aux_sym_6126 S')
    (AuxStruct26.AuxNs457.aux_sym_6126 h h')
  simpa only [AuxNs3717.matrix_log_lem] using ENNReal.summable_toReal fin

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3510
