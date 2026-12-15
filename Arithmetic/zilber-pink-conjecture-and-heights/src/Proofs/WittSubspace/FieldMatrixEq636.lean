module
public import Proofs.CoreArithmetic.FieldMatrixMatrix244

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] [Fintype κ] in
theorem matrix_eq_lem_636 [DecidableEq D] (q : ℤ) :
    matrixDef_8 ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixDef_8, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases hki : k = i
  · subst hki
    have h : (q : O) * ω c = q • ω c := (zsmul_eq_mul (ω c) q).symm
    simp only [ite_true, mul_one, h, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, true_and, smul_eq_mul]
    by_cases hca : c = a
    · subst hca; simp
    · simp [hca, Ne.symm hca]
  · simp [hki]

theorem padic_val_eq_of_prime_lem_14 {P : Nat.Primes} (hT : T.MatrixLinearNs P) (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (q : ℤ)
    (hq : q ≠ 0) : matrixDef_708 T ω (q : O) S = T.tensorPower (padicValInt P q) S := by
  classical
  unfold matrixDef_708 matrixMatrixDef_244
  rw [matrix_eq_lem_636 ω q]
  exact hT S hS q hq

theorem witt_subspace_eq_lem_1168 (S : T.Sub (κ × D)) : matrixDef_708 T ω (1 : O) S = S := by
  classical
  unfold matrixDef_708 matrixMatrixDef_244
  have h := matrix_eq_lem_636 (κ := κ) ω 1
  rw [Int.cast_one, one_smul] at h
  rw [one_smul, h, one_smul]
  exact CoreArithmeticNs170.Sub.matrix_eq_lem S

end AnalyticZeroFree.Field
