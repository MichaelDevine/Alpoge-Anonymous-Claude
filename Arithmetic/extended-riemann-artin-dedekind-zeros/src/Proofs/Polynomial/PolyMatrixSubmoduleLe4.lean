module

public import Proofs.Polynomial.PolyMatrixLinearMap7
public import Proofs.Matrix.MatrixFinsetSum12
public import Proofs.Polynomial.PolyMatrixZmod
public import Proofs.Polynomial.PolyMatrixDetIff6
public import Proofs.Polynomial.PolyMatrixSubmodule9

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs5681

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

theorem aux_le_lem_866 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * F.aux_sym_7579)
    {B : ℕ → AuxNs4727 A.M} (hB : Antitone B) (hfin : ∀ i, (B i).AuxNs586) {t : ℕ} (ht : t < 2 * F.aux_sym_7579 / b) :
    (aux_decl_49 (A.pl ℓ).T ((A.aux_sym_2528 ℓ (F.auxDef_3948 b B)).map F.AuxNs51) (fun s => polyMatrixCoeffDef_9 F b (s * b)) t).map
        (polyMatrixCoeffDef_9 F b (t * b)) ≤
      F.polyDef_141 ℓ (B (2 * F.aux_sym_7579 - t * b)) b (2 * F.aux_sym_7579 - t * b) := by
  have hm : t * b + b ≤ 2 * F.aux_sym_7579 := by
    have h1 : t + 1 ≤ 2 * F.aux_sym_7579 / b := ht
    calc t * b + b = (t + 1) * b := by ring
      _ ≤ 2 * F.aux_sym_7579 / b * b := Nat.mul_le_mul_right _ h1
      _ ≤ 2 * F.aux_sym_7579 := Nat.div_mul_le_self _ _
  have h_step_53483 : AuxNs4461.matrixDef_72 F (t * b) = 1 - AuxNs4461.matrixDef_225 F (t * b) := by
    unfold AuxNs4461.matrixDef_72 AuxNs4461.matrixDef_225
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext q
    split_ifs <;> omega
  have h_step_30432 : (A.aux_sym_2528 ℓ (F.auxDef_3948 b B) ⊓ AuxStruct26.Sub.aux_sym_254 (AuxNs4461.matrixDef_225 F (t * b)) ⊥).map
      (AuxNs4461.matrixDef_72 F (t * b)) =
      A.aux_sym_2528 ℓ (F.auxDef_3948 b B) ⊓ AuxStruct26.Sub.aux_sym_254 (AuxNs4461.matrixDef_225 F (t * b)) ⊥ := by
    letI : Module ℤ (A.pl ℓ).T.W := (A.pl ℓ).T.mod
    have key : ∀ y ∈ (A.aux_sym_2528 ℓ (F.auxDef_3948 b B) ⊓ AuxStruct26.Sub.aux_sym_254 (AuxNs4461.matrixDef_225 F (t * b)) ⊥).1,
        aux_sym_47 (A.pl ℓ).T.W (AuxNs4461.matrixDef_72 F (t * b)) y = y := by
      intro y hy
      have h0 := AuxStruct26.Sub.iff_of_matrix_lem.1 (AuxStruct26.Sub.aux_iff_lem_16.1 inf_le_right hy)
      simp only [AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot] at h0
      rw [h_step_53483, eq_of_matrix_lem_242, aux_sym_324, h0, sub_zero]
    ext x
    rw [AuxStruct26.Sub.aux_sym_206]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [key y hy]; exact hy
    · intro hx
      exact ⟨x, hx, key x hx⟩
  calc _ ≤ ((A.aux_sym_2528 ℓ (F.auxDef_3948 b B) ⊓ AuxStruct26.Sub.aux_sym_254 (AuxNs4461.matrixDef_225 F (t * b)) ⊥).map F.AuxNs51).map
          (polyMatrixCoeffDef_9 F b (t * b)) :=
        AuxStruct26.Sub.aux_lem_91 _ (AuxNs4461.aux_le_lem_9804 F ℓ hb h_step_25814 hB hfin ht)
    _ = (A.aux_sym_2528 ℓ (F.auxDef_3948 b B) ⊓ AuxStruct26.Sub.aux_sym_254 (AuxNs4461.matrixDef_225 F (t * b)) ⊥).map
          (AuxNs4461.polyMatrixCoeffDef_6 F b (t * b)) := by
        conv_lhs => rw [← h_step_30432]
        rw [AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.aux_eq_lem_195,
          AuxNs4461.aux_eq_lem_681 F hm]
    _ ≤ _ := AuxNs4461.aux_le_lem_5507 F ℓ hb h_step_25814 hB hfin ht

end aux_sym_10207.aux_sym_4778.AuxNs5681
