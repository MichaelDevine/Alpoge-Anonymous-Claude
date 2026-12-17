module
public import Proofs.Matrix.MatrixIdealEnnreal2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] [Fintype κ] in
theorem matrix_eq_lem_73 [DecidableEq D] (q : ℤ) :
    aux_decl_305 ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [aux_decl_305, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases hki : k = i
  · subst hki
    have h : (q : O) * ω c = q • ω c := (zsmul_eq_mul (ω c) q).symm
    simp only [ite_true, mul_one, h, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, true_and, smul_eq_mul]
    by_cases hca : c = a
    · subst hca; simp
    · simp [hca, Ne.symm hca]
  · simp [hki]

theorem aux_eq_lem_11426 {P : Nat.Primes} (hT : T.AuxNs4 P) (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (q : ℤ)
    (hq : q ≠ 0) : matrixDef_268 T ω (q : O) S = T.aux_sym_9569 (padicValInt P q) S := by
  classical
  unfold matrixDef_268 matrixDef_296
  rw [matrix_eq_lem_73 ω q]
  exact hT S hS q hq

theorem aux_eq_lem_5596 (S : T.Sub (κ × D)) : matrixDef_268 T ω (1 : O) S = S := by
  classical
  unfold matrixDef_268 matrixDef_296
  have h := matrix_eq_lem_73 (κ := κ) ω 1
  rw [Int.cast_one, one_smul] at h
  rw [one_smul, h, one_smul]
  exact AuxStruct26.Sub.aux_lem_78 S

end aux_sym_9833.Field
