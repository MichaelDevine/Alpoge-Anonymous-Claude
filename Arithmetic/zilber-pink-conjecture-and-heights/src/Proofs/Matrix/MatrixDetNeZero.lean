import Proofs.Matrix.MatrixDetTrace51
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.MvPolynomial.MvpolyMatrixDet206
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs5441
open Matrix aux_sym_9078
open aux_sym_10278 (aux_decl_777 aux_sym_9049 auxDef_3028 AuxNs6013)
variable {κ ι ν μ R R' : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [CommRing R] [CommRing R'] {g g' m N N' : ℕ}
section
variable {Ψ M M' A A' E E' : Matrix κ κ R} {S T : Matrix (aux_sym_6975 g) κ R} {S' T' : Matrix κ (aux_sym_6975 g) R} {φ φ' : AuxNs196 g R}
variable (F : AuxStruct153 Ψ E S S') (F' : AuxStruct153 Ψ E' T T')
include F
include F'
end
theorem det_ne_zero_lem_29 (h : AuxNs6013) (m : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 m) (aux_sym_4729.aux_sym_10314.aux_sym_326 9) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => ∀ (ψ e : aux_sym_5046 m ℚ) g g' B, ψᵀ = -ψ → ψ.det ≠ 0 → aux_sym_9049 B ψ → aux_sym_9049 B ψ⁻¹ → aux_sym_9049 B e → e * e = e →
    aux_sym_3866 ψ e e → e.rank = 2 * g → ∃ S S', AuxStruct153 (g := g + g') (fromBlocks ψ 0 0 (-J (Fin g') ℚ)) (fromBlocks e 0 0 1) S S' ∧
      aux_sym_9049 ((B + 2) ^ c) S ∧ aux_sym_9049 ((B + 2) ^ c) S' := (h m).aux_lem_508 fun c h ψ e g g' B s d b b' b'' i j r => by
  obtain ⟨σ, σ', a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := h (-ψ) e g B (by rw [transpose_neg, s]) (s ▸ (det_transpose ψ).trans_ne d)
    (b.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 i j⟩)
    (by rw [← s, ← transpose_nonsing_inv]; exact b'.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩) b'' i
    (by rw [mul_neg, neg_mul, j]) r
  have aux_sym_5336 : σ'ᵀ * ψ = -(J (Fin g) ℚ * σ) := by
    rw [← a3, Matrix.mul_assoc, a2, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, ← j, ← Matrix.mul_assoc, ← transpose_mul,
      ← a2, Matrix.mul_assoc, a1, Matrix.mul_one]
  have aux_sym_5555 : σᵀ * J (Fin g) ℚ = -(ψ * σ') := by simpa [s] using (congrArg transpose aux_sym_5336).symm
  let P : aux_sym_6975 (g + g') ≃ aux_sym_6975 g ⊕ aux_sym_6975 g' := (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
  have h_step_9913 : J (Fin (g + g')) ℚ = (fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ)).submatrix P P := Matrix.ext (by
    rintro (a | a) (b | b) <;> obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;> obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b <;>
      simp [P, J, one_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right])
  have l1 : (fromBlocks σ' 0 0 (1 : AuxNs196 g' ℚ))ᵀ * fromBlocks ψ 0 0 (-J (Fin g') ℚ) =
      -(fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) * fromBlocks σ 0 0 (1 : AuxNs196 g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, aux_sym_5336]
  have aux_sym_1247 : (fromBlocks σ 0 0 (1 : AuxNs196 g' ℚ))ᵀ * fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) =
      -(fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks σ' 0 0 (1 : AuxNs196 g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, aux_sym_5555]
  refine ⟨(fromBlocks σ 0 0 1).submatrix P id, (fromBlocks σ' 0 0 1).submatrix id P, ⟨?_, ?_, ?_, ?_⟩,
    (of_matrix_lem_24 aux_sym_6438 aux_sym_7014).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩, (of_matrix_lem_24 aux_sym_6135 aux_sym_7014).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩⟩
  · exact (submatrix_mul_equiv _ _ _ (.refl _) _).trans (by simp [fromBlocks_multiply, a1])
  · simp [fromBlocks_multiply, a2]
  · rw [h_step_9913, submatrix_mul_equiv]
    exact congrArg (submatrix · P id) l1
  · rw [h_step_9913, transpose_submatrix, submatrix_mul_equiv]
    exact congrArg (submatrix · id P) aux_sym_1247
end aux_sym_6671.aux_sym_6529.AuxNs5441
