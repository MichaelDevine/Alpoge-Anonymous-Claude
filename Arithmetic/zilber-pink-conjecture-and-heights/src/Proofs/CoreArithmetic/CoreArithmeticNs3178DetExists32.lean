import Proofs.MatrixLinear.CoreArithmeticNs3178MatrixLinearNs1012
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740DetAbsLe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs3178
open Matrix MatrixLinearNs2372
open CoreArithmeticNs3740 (matrixDef_582 AbelianHeightsNs490 IsMvpolyPolyAbsExistsPred12 MatrixLinearNs2558)
variable {κ ι ν μ R R' : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [CommRing R] [CommRing R'] {g g' m N N' : ℕ}
section
variable {Ψ M M' A A' E E' : Matrix κ κ R} {S T : Matrix (artinGaloisDef_1040 g) κ R} {S' T' : Matrix κ (artinGaloisDef_1040 g) R} {φ φ' : AbelianHeightsNs14 g R}
variable (F : ArtinGaloisNs1316 Ψ E S S') (F' : ArtinGaloisNs1316 Ψ E' T T')
include F
include F'
end
theorem det_exists_lem_32 (h : MatrixLinearNs2558) (m : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 m) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 9) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (ψ e : CoreArithmeticNs1920 m ℚ) g g' B, ψᵀ = -ψ → ψ.det ≠ 0 → AbelianHeightsNs490 B ψ → AbelianHeightsNs490 B ψ⁻¹ → AbelianHeightsNs490 B e → e * e = e →
    MatrixLinearNs1012 ψ e e → e.rank = 2 * g → ∃ S S', ArtinGaloisNs1316 (g := g + g') (fromBlocks ψ 0 0 (-J (Fin g') ℚ)) (fromBlocks e 0 0 1) S S' ∧
      AbelianHeightsNs490 ((B + 2) ^ c) S ∧ AbelianHeightsNs490 ((B + 2) ^ c) S' := (h m).core_arithmetic_eq_lem_240 fun c h ψ e g g' B s d b b' b'' i j r => by
  obtain ⟨σ, σ', a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := h (-ψ) e g B (by rw [transpose_neg, s]) (s ▸ (det_transpose ψ).trans_ne d)
    (b.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 i j⟩)
    (by rw [← s, ← transpose_nonsing_inv]; exact b'.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩) b'' i
    (by rw [mul_neg, neg_mul, j]) r
  have linear_recurrence_eq_lem_486 : σ'ᵀ * ψ = -(J (Fin g) ℚ * σ) := by
    rw [← a3, Matrix.mul_assoc, a2, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, ← j, ← Matrix.mul_assoc, ← transpose_mul,
      ← a2, Matrix.mul_assoc, a1, Matrix.mul_one]
  have linear_recurrence_eq_lem_500 : σᵀ * J (Fin g) ℚ = -(ψ * σ') := by simpa [s] using (congrArg transpose linear_recurrence_eq_lem_486).symm
  let P : artinGaloisDef_1040 (g + g') ≃ artinGaloisDef_1040 g ⊕ artinGaloisDef_1040 g' := (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
  have h_step_hyp_11276 : J (Fin (g + g')) ℚ = (fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ)).submatrix P P := Matrix.ext (by
    rintro (a | a) (b | b) <;> obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;> obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b <;>
      simp [P, J, one_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right])
  have l1 : (fromBlocks σ' 0 0 (1 : AbelianHeightsNs14 g' ℚ))ᵀ * fromBlocks ψ 0 0 (-J (Fin g') ℚ) =
      -(fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) * fromBlocks σ 0 0 (1 : AbelianHeightsNs14 g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, linear_recurrence_eq_lem_486]
  have sqrtNormIntegralDef : (fromBlocks σ 0 0 (1 : AbelianHeightsNs14 g' ℚ))ᵀ * fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) =
      -(fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks σ' 0 0 (1 : AbelianHeightsNs14 g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, linear_recurrence_eq_lem_500]
  refine ⟨(fromBlocks σ 0 0 1).submatrix P id, (fromBlocks σ' 0 0 1).submatrix id P, ⟨?_, ?_, ?_, ?_⟩,
    (matrix_linear_eq_of_matrix_lem_100 polynomial_rings_le_lem_1128 matrix_linear_mem_lem_1776).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩, (matrix_linear_eq_of_matrix_lem_100 polynomial_rings_le_lem_1056 matrix_linear_mem_lem_1776).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩⟩
  · exact (submatrix_mul_equiv _ _ _ (.refl _) _).trans (by simp [fromBlocks_multiply, a1])
  · simp [fromBlocks_multiply, a2]
  · rw [h_step_hyp_11276, submatrix_mul_equiv]
    exact congrArg (submatrix · P id) l1
  · rw [h_step_hyp_11276, transpose_submatrix, submatrix_mul_equiv]
    exact congrArg (submatrix · id P) sqrtNormIntegralDef
end PureShimura.MatrixLinearNs1676.CoreArithmeticNs3178
